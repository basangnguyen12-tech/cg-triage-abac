import sys; sys.dont_write_bytecode = True
"""Runtime adapter for K-LOG (Karimi et al., IEEE TDSC 2022, per-operation design 2.0.1 shipped in
`incremental-abac-qsc/research/karimi-baseline/klog.py`).

Certificates cover P_0 + D + schema contract only, without epoch re-certification (RC) or a whole-schema footprint,
because K-LOG rules use negative predicates and relations outside the positive certificate language.
"""
import importlib.util
import json
import time
from collections import Counter, defaultdict
from dataclasses import asdict
from itertools import combinations
from pathlib import Path

SRC = Path(__file__).resolve().parent
sys.path.insert(0, str(SRC))
import common as K  # noqa: E402
HANDLE = '__klog_native__'
EXCLUDED = {'id', 'uid', 'rid'}
ARMS = {
    'B': dict(),
    'CG-full': dict(triage='cert', cert_parts=['E', 'D', 'I'], guard=['D', 'E'], memory='persist_unlock', abstain=True),
}


def values(value):
    if value is None:
        return ()
    if isinstance(value, (list, set, frozenset, tuple)):
        return tuple(sorted(str(x) for x in value))
    return (str(value),)


class Encoder:
    """K-LOG feature encoding with a schema fixed on the pinned catalogue and per-catalogue columns
    (the repository's Encoder encodes one static catalogue; epoch catalogues need the same feature ids)."""

    def __init__(self, np, klog, users, objects):
        self.np, self.klog = np, klog
        schema, multi = defaultdict(set), set()
        for side, entities in (('s', users), ('o', objects)):
            for attrs in entities.values():
                for name, value in attrs.items():
                    if name.lower() in EXCLUDED:
                        continue
                    if isinstance(value, (list, set, frozenset, tuple)):
                        multi.add((side, name))
                    schema[side, name].update(values(value))
        self.domains = {k: tuple(sorted(v)) for k, v in sorted(schema.items())}
        self.codes = {v: i for i, v in enumerate(sorted(set().union(*schema.values())), 3)}
        self.features, self.offsets = [], {}
        for side in ('s', 'o'):
            self.offsets[side] = len(self.features)
            for (s, name), domain in self.domains.items():
                if s != side:
                    continue
                if (side, name) in multi:
                    self.features += [(side, name, domain, v) for v in domain]
                else:
                    self.features.append((side, name, domain, None))
        self.width = {side: sum(1 for f in self.features if f[0] == side) for side in ('s', 'o')}
        compatible = defaultdict(list)
        for i, f in enumerate(self.features):
            if f[2]:
                compatible[f[2], f[3]].append(i)
        self.relations = tuple(sorted(pair for group in compatible.values() for pair in combinations(group, 2)))
        self._cat = {}

    def row(self, side, attrs):
        np = self.np
        out = np.zeros(self.width[side], dtype=np.int32)
        j = 0
        for f in self.features:
            if f[0] != side:
                continue
            actual = attrs.get(f[1])
            if f[3] is None:
                vs = values(actual)
                out[j] = self.codes.get(vs[0], 0) if len(vs) == 1 else 0
            else:
                out[j] = 0 if actual is None else 1 + (f[3] in set(values(actual)))
            j += 1
        return out

    def catalogue(self, users, objects):
        key = (id(users), id(objects))
        got = self._cat.get(key)
        if got is None:
            np = self.np
            cols = {'s': np.stack([self.row('s', a) for a in users.values()]) if users else None,
                    'o': np.stack([self.row('o', a) for a in objects.values()]) if objects else None}
            got = self._cat[key] = dict(cols=cols, ids={'s': {u: i for i, u in enumerate(users)},
                                                       'o': {o: i for i, o in enumerate(objects)}},
                                        keep=(users, objects))
        return got

    def rows(self, permissions, users, objects):
        cat = self.catalogue(users, objects)
        us = [cat['ids']['s'][u] for u, _, _ in permissions]
        os_ = [cat['ids']['o'][o] for _, o, _ in permissions]
        if not permissions:
            return self.np.empty((0, len(self.features)), dtype=self.np.int32)
        return self.np.concatenate((cat['cols']['s'][us], cat['cols']['o'][os_]), axis=1)

    def native_cover(self, rule, users, objects):
        """As Encoder.native_cover of the repository worker, on the given catalogue."""
        np, klog = self.np, self.klog
        cat = self.catalogue(users, objects)

        def col(i):
            side = self.features[i][0]
            return cat['cols'][side][:, i - self.offsets[side]]
        rows, cross = {}, [p for p in rule.relations if self.features[p[0]][0] != self.features[p[1]][0]]
        for side in ('s', 'o'):
            filters = [p for p in rule.filters if self.features[p[0]][0] == side]
            relations = [p for p in rule.relations if self.features[p[0]][0] == self.features[p[1]][0] == side]
            rows[side] = np.flatnonzero(klog.match_predicates(filters, relations, col,
                                                              np.ones(len(cat['ids'][side]), dtype=bool)))

        def column(i):
            side = self.features[i][0]
            v = col(i)[rows[side]]
            return v[:, None] if side == 's' else v[None, :]
        subjects, objects_ = tuple(cat['ids']['s']), tuple(cat['ids']['o'])
        if not cross:
            return {(subjects[u], objects_[o], rule.action) for u in rows['s'] for o in rows['o']}
        hit = klog.match_predicates((), cross, column, np.ones((len(rows['s']), len(rows['o'])), dtype=bool))
        us, os_ = np.nonzero(hit)
        return {(subjects[rows['s'][u]], objects_[rows['o'][o]], rule.action) for u, o in zip(us, os_)}

    def matches(self, rule, s_attrs, o_attrs):
        np, klog = self.np, self.klog
        rs, ro = self.row('s', s_attrs), self.row('o', o_attrs)

        def column(i):
            side = self.features[i][0]
            return np.array([(rs if side == 's' else ro)[i - self.offsets[side]]])
        return bool(klog.match_predicates(rule.filters, rule.relations, column, np.ones(1, dtype=bool))[0])


def install_klog(U, spec, cap):
    import numpy as np
    A, S = U.A, U.S
    E = A.engine()
    pm = E.pipeline_module
    PM = sys.modules['src.incremental.policy']
    SPOOL = sys.modules['src.incremental.scope_pool']
    mod = importlib.util.spec_from_file_location('klog_baseline', U.C.MIRROR / 'research' / 'karimi-baseline' / 'klog.py')
    klog = importlib.util.module_from_spec(mod)
    mod.loader.exec_module(klog)
    dom = A.Domain(spec['domain'])
    enc = Encoder(np, klog, dom.users, dom.objects)
    params = klog.Parameters()                           # the repository design.json values are the defaults
    cap.update(log=[], denied={}, native={}, decoded={}, mine_seconds=0.0)

    def is_native(rule):
        return bool(rule.subject_conditions and rule.subject_conditions[0][0] == HANDLE)

    def decode(rule):
        key = rule.canonical_key
        got = cap['decoded'].get(key)
        if got is None:
            syntax, = rule.subject_conditions[0][1]
            action, filters, relations = json.loads(syntax)
            got = cap['decoded'][key] = klog.Rule(action, frozenset(map(tuple, filters)), frozenset(map(tuple, relations)))
        return got

    def handle(rule):
        import hashlib
        syntax = json.dumps(rule.key, separators=(',', ':'))
        identity = 'klog:' + hashlib.sha256(syntax.encode()).hexdigest()
        return E.PolicyRule(identity, ((HANDLE, frozenset({syntax})),), (), frozenset({rule.action}),
                            source='external-klog')

    # native semantics on any catalogue (class-level: every SemanticCache of the engine and of the evaluation)
    o_rule = PM.SemanticCache.rule

    def cache_rule(self, rule, users, objects, entity_version=0):
        if is_native(rule):
            key = (rule.canonical_key, id(users), id(objects))
            got = cap['native'].get(key)
            if got is None:
                got = cap['native'][key] = (frozenset(enc.native_cover(decode(rule), users, objects)), users, objects)
            return got[0]
        return o_rule(self, rule, users, objects, entity_version)
    PM.SemanticCache.rule = cache_rule
    o_match = PM.rule_matches

    def rule_matches(rule, subject_attributes, object_attributes, action):
        if is_native(rule):
            return action in rule.actions and enc.matches(decode(rule), subject_attributes, object_attributes)
        return o_match(rule, subject_attributes, object_attributes, action)
    PM.rule_matches = rule_matches

    # certificates cover P_0 + D + contract only (no signed predicates in the store's rule language)
    o_cert, o_pub, o_route = S.SignedStore.certify, S.SignedStore.publish, S.SignedStore.route

    def plain(rules):
        return [r for r in rules if not is_native(r)]

    def certify(self, perm, t, permit_rules, deny_rules, schema, pub=None):
        return o_cert(self, perm, t, plain(permit_rules), deny_rules, schema, pub=pub)

    def publish(self, t, permit_rules, schema):
        return o_pub(self, t, plain(permit_rules), schema)

    def route(self, perm, t, permit_rules, deny_rules, schema):
        return o_route(self, perm, t, plain(permit_rules), deny_rules, schema)
    S.SignedStore.certify, S.SignedStore.publish, S.SignedStore.route = certify, publish, route

    o_split = pm.split_decisions

    def split(records):
        permitted, denied = o_split(records)
        for r in denied:
            cap['denied'][r.request.request_id] = r.request.permission
        return permitted, denied
    pm.split_decisions = split

    def pool(biclique_index, graph_store, users, objects, current_rules, active_demand_records, current_batch,
             config, semantic_cache=None, diagnostics=None, *, promoted_records=(), mode='m0', risk_limit=1.,
             trace=False, costs=None, allow_single_subject_multi_object=False):
        cache = semantic_cache
        before = cache.policy(current_rules, users, objects)
        promoted, active = list(promoted_records), list(active_demand_records)
        pos = {r.request.permission for r in promoted}
        active_permissions = {r.request.permission for r in active}
        neg = set(cap['denied'].values()) - pos - before
        positive, negative = sorted(pos), sorted(neg)
        t1 = time.perf_counter()
        ranked, mining = klog.mine(enc.rows(positive, users, objects), enc.rows(negative, users, objects),
                                   tuple(a for _, _, a in positive), tuple(a for _, _, a in negative),
                                   enc.relations, params)
        cap['mine_seconds'] += time.perf_counter() - t1
        counters = Counter(raw=len(ranked))
        candidates = []
        for quality, mined in ranked:
            rule = handle(mined)
            cover = cache.rule(rule, users, objects)
            new = cover - before
            if not new:
                counters['empty_new_allow'] += 1
                continue
            if not (new & active_permissions):
                counters['demand_rejected'] += 1
                continue
            evidence = pos & cover
            subjects = {u for u, _, _ in evidence}
            resources = {o for _, o, _ in evidence}
            if not (len(subjects) >= 2 or (allow_single_subject_multi_object and len(subjects) == 1
                                           and len(resources) >= 2)):
                counters['cardinality_rejected'] += 1
                continue
            exported = dict(rule=asdict(rule), evidence_permissions=sorted(evidence), new_allow_count=len(new),
                            expansion_risk=len(new - active_permissions) / len(new))
            try:
                candidate, _, _, _ = SPOOL.adapt(exported, graph_store, users, objects, current_rules, promoted, active,
                                                 current_batch, cache, before,
                                                 allow_single_subject_multi_object=allow_single_subject_multi_object)
            except AssertionError:
                counters['graph_rejected'] += 1
                continue
            if len(candidates) == 128:
                counters['cap_dropped'] += 1
                continue
            candidate.wsc = float(mined.wsc)
            candidate.complexity = min(1., mined.wsc / 10.)
            candidates.append(candidate)
        counters['pool'] = len(candidates)
        cap['log'].append(dict(batch=current_batch, positives=len(pos), negatives=len(neg), **counters))
        if diagnostics is not None:
            diagnostics.update(external_generator='Karimi et al. K-LOG', external_counters=dict(counters))
        return candidates
    pm.generate_pool = pool
    if spec['method'] == 'S0':
        pm.rank_candidates = lambda pool_, *a, **kw: list(pool_)      # KLOG-S: keep the miner's quality order


