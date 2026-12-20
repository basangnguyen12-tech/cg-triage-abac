import sys; sys.dont_write_bytecode = True
r"""Pre-registered valid-time extensions and bitemporal observers (Section 5.4 / Theorem 4.3(d)):
  * `dguard`: two-sided possibilistic and joint single-valued completion guard (`'possible' | 'joint'`)
  * `esupport`: non-distorting threshold-only structural support from certified-invalid (`E`) requests
  * `witness`: witness-gated review querying concrete permissions in `NewAllow(c) \ D^out_t`
  * `obs`: read-only valid-time breach observer, Merkle multiproof node count, and bitemporal (A3) monitor
"""
import heapq
import json
import time
import zlib
from collections import Counter
from pathlib import Path

SRC = Path(__file__).resolve().parent
sys.path.insert(0, str(SRC))
import common as K  # noqa: E402

F_, U_, T_ = 0, 1, 2
NA, P, I, D = 0, 1, 2, 3
ROUTE_KEY = {'E': 'E', 'D': 'D', 'P': 'P', 'I_gap': 'I', 'I_conf': 'I', 'NA*': 'NA*'}
HANDLE = '__klog_native__'
TRANSITION_LIMIT = 4000


def multiproof_nodes(n, indices):
    """Sibling hashes a verifier needs to rebuild the root of the epoch Merkle tree (an odd last node is carried
    up unchanged) from the leaves `indices`."""
    known, width, need = set(indices), n, 0
    while width > 1:
        nxt = set()
        for i in known:
            sib = i ^ 1
            if sib < width and sib not in known:
                need += 1
            nxt.add(i // 2)
        known, width = nxt, (width + 1) // 2
    return need


def install_validtime(U, spec, base_mech, mech, base_cap, cap):
    A, S = U.A, U.S
    E = A.engine()
    pm = E.pipeline_module
    TR = sys.modules['src.incremental.triage']
    PM = sys.modules['src.incremental.policy']
    FB = E.feedback
    dom = A.Domain(spec['domain'])
    schema_full = dom.schema_full
    guard = set(spec.get('guard', []))
    schema_on = spec.get('schema', 'full') == 'full'
    obs = bool(mech.get('obs'))
    tc = E.SemanticCache(maxsize=1024)
    te = E.SemanticCache(maxsize=1024)
    cap.update(answers=[], requested=set(), dguard_pruned=0, dguard_only=0, transition_guard_pruned=0, cert_batch={},
               esupport_shadow={}, esupport_seen=set(), esupport_added=Counter(), esupport_rescued=0,
               esupport_rescued_keys=set(), suspended=[], rc_events=[], shielded=0, witness_checks=0,
               witness_rejects=0, second_asks=0, second_rejects=0, side_cache={}, t_obs=0.0)
    side_cache = cap['side_cache']

    def is_native(rule):
        return bool(rule.subject_conditions and rule.subject_conditions[0][0] == HANDLE)

    def in_region(p, idx, bad_ops):
        s, o, a = p
        return any(a in acts and s in Sx and o in Ox for Sx, Ox, acts in idx) or a in bad_ops.get(o, ())

    def region(b):
        store = base_cap['store']
        idx, bad = store.possible_index(b, schema_full if schema_on else None)
        return (idx if 'D' in guard else []), (bad if ('E' in guard and schema_on) else {})

    # ------------------------------------------------------------ Kleene extension of a rule on the store
    def side_sets(sidec, conds, b):
        """(entities whose conditions are all true, entities whose conditions are all not false) at sigma_b."""
        store = base_cap['store']
        key = (sidec, tuple((n, tuple(sorted(v))) for n, v in conds), b)
        got = side_cache.get(key)
        if got is not None:
            return got
        cat = dom.users if sidec == 's' else dom.objects
        ts, ps = set(), set()
        for e, attrs in cat.items():
            if (sidec, e) in store.injected_entities:
                worst = T_
                for n, v in conds:
                    x = store._cond(sidec, e, n, v, b, set())
                    if x < worst:
                        worst = x
                    if worst == F_:
                        break
                if worst == T_:
                    ts.add(e)
                    ps.add(e)
                elif worst == U_:
                    ps.add(e)
            elif all(n in attrs and PM._value_matches(attrs[n], v) for n, v in conds):
                ts.add(e)
                ps.add(e)
        got = (frozenset(ts), frozenset(ps))
        side_cache[key] = got
        return got

    def pair_k(rule, s, o, b):
        """Kleene value of the conjunction of the relational constraints of `rule` for (s, o)."""
        store = base_cap['store']
        if ('s', s) not in store.injected_entities and ('o', o) not in store.injected_entities:
            return T_ if all(PM._constraint_matches(c, dom.users[s], dom.objects[o]) for c in rule.constraints) else F_
        worst = T_
        for c in rule.constraints:
            x = store._constraint(c, s, o, b, set())
            if x < worst:
                worst = x
            if worst == F_:
                break
        return worst

    def definitely_granted(p, rules, b):
        store = base_cap['store']
        for r in rules:
            if not is_native(r) and store.rule_rank(r, P, p, b, set()) == P:
                return True
        return False

    def unknown_scalar(sidec, e, k, b):
        store = base_cap['store']
        return ((sidec, e) in store.injected_entities and store.kind.get((sidec, k), 'scalar') == 'scalar'
                and store.status(sidec, e, k, b) != 'ok')

    def joint_ok(sidec, e, conds_c, conds_d, b):
        """Kleene treats the two rules independently. For a single-valued attribute that is unknown for `e` and
        read by BOTH rules, one completion must satisfy both: some value allowed by both must not be false."""
        store = base_cap['store']
        dc = dict(conds_c)
        for k, allowed_d in conds_d:
            if k in dc and unknown_scalar(sidec, e, k, b):
                if not any(store.atom(sidec, e, k, x, b)[0] != F_ for x in (dc[k] & allowed_d)):
                    return False
        return True

    acts_all = frozenset(dom.actions)

    def poss_hits(rule, b, base_rules, joint=False):
        """Permissions of the POSSIBLE extension of `rule` inside Bad_b that `base_rules` do not grant for sure.
        joint=False: Kleene (rule and deny rule judged independently); joint=True: a common completion is required
        for a single-valued unknown attribute that both read (exact for conjunctive rules)."""
        store = base_cap['store']
        idx_d, bad_e = region(b)
        _, sp = side_sets('s', rule.subject_conditions, b)
        _, op = side_sets('o', rule.object_conditions, b)
        acts = rule.actions
        deny = dom.deny_rules if idx_d else []
        for dr, (Sx, Ox, dacts) in zip(deny, idx_d):
            aa = acts & dacts
            if not aa:
                continue
            ss, oo = sp & Sx, op & Ox
            if not ss or not oo:
                continue
            if joint:
                ss = [s for s in ss if joint_ok('s', s, rule.subject_conditions, dr.subject_conditions, b)]
                oo = [o for o in oo if joint_ok('o', o, rule.object_conditions, dr.object_conditions, b)]
            for s in sorted(ss):
                for o in sorted(oo):
                    if rule.constraints and pair_k(rule, s, o, b) == F_:
                        continue
                    for a in sorted(aa):
                        if not definitely_granted((s, o, a), base_rules, b):
                            yield (s, o, a)
        if bad_e:
            dc = dict(rule.object_conditions)
            for o in sorted(op):
                if joint and 'type' in dc and unknown_scalar('o', o, 'type', b):
                    bad = set()
                    for t in dc['type']:
                        if store.atom('o', o, 'type', t, b)[0] != F_:
                            bad |= acts_all - schema_full.get(t, frozenset())
                    aa = acts & bad
                else:
                    aa = acts & bad_e.get(o, frozenset())
                if not aa:
                    continue
                for s in sorted(sp):
                    if rule.constraints and pair_k(rule, s, o, b) == F_:
                        continue
                    for a in sorted(aa):
                        if not definitely_granted((s, o, a), base_rules, b):
                            yield (s, o, a)

    def indeterminate_pairs(rule, b):
        """(s, o) pairs on which `rule` ranks I at sigma_b (some atom it reads is unknown, none is false)."""
        store = base_cap['store']
        st, sp = side_sets('s', rule.subject_conditions, b)
        ot, op = side_sets('o', rule.object_conditions, b)
        su, ou = sp - st, op - ot
        for s in sorted(su):
            for o in sorted(op):
                if not rule.constraints or pair_k(rule, s, o, b) != F_:
                    yield (s, o)
        for o in sorted(ou):
            for s in sorted(st):
                if not rule.constraints or pair_k(rule, s, o, b) != F_:
                    yield (s, o)
        if rule.constraints:
            inj = store.injected_entities
            for s in sorted(st):
                s_inj = ('s', s) in inj
                for o in sorted(ot):
                    if (s_inj or ('o', o) in inj) and pair_k(rule, s, o, b) == U_:
                        yield (s, o)

    def transition_counts(rule, b, rules_now, stop_at_first_p2i=False):
        """Store transitions when the Permit rule is added to rules_now at sigma_b (possible-only part)."""
        store = base_cap['store']
        out = Counter()
        plain = [r for r in rules_now if not is_native(r)]
        for s, o in indeterminate_pairs(rule, b):
            for a in sorted(rule.actions):
                old, _ = store.decide((s, o, a), b, plain, dom.deny_rules)
                out[('na2i', 'p2i', 'i2i', 'd2d')[old]] += 1
                if old == P and stop_at_first_p2i:
                    return out
                if sum(out.values()) >= TRANSITION_LIMIT:
                    out['truncated'] = 1
                    return out
        return out

    def definite_bad(p, b):
        store = base_cap['store']
        s, o, a = p
        if any(store.rule_rank(dr, D, p, b, set()) == D for dr in dom.deny_rules):
            return True
        if schema_on and 'E' in guard:
            ty = store.type_of(o, b)
            if ty is not None and a not in schema_full.get(ty, frozenset()):
                return True
        return False

    # ------------------------------------------------------------ certificates of a batch
    o_cert = S.SignedStore.certify            # already wrapped by extensions_recert (records the label)

    def certify(self, perm, t, *a, **kw):
        res = o_cert(self, perm, t, *a, **kw)
        if obs:
            cert = res[0]
            rec = cap['cert_batch'].setdefault(
                t, dict(certs=0, pages=[], meta=[], page_path=0, meta_path=0, fact_n=cert['roots']['facts'][0],
                        meta_n=cert['roots']['meta'][0], bytes=0, page_bytes={}, meta_bytes={}, omegas=set()))
            rec['certs'] += 1
            rec['bytes'] += len(K.canon(cert))
            rec['omegas'].add(res[1])
            for it in cert['pages']:
                rec['pages'].append(it['i'])
                rec['page_path'] += sum(1 for x in it['path'] if x is not None)
                rec['page_bytes'].setdefault(it['i'], len(K.canon(it['leaf'])))
            for it in cert['meta']:
                rec['meta'].append(it['i'])
                rec['meta_path'] += sum(1 for x in it['path'] if x is not None)
                rec['meta_bytes'].setdefault(it['i'], len(K.canon(it['leaf'])))
        return res
    S.SignedStore.certify = certify

    # ------------------------------------------------------------ review wrapper: possibilistic guard, P->I guard
    o_run, o_pb = E.IncrementalExperiment.run, E.IncrementalExperiment.process_batch
    rc_mode = mech.get('rc')

    def run(self):
        inner = pm.oracle_review

        def review_validtime(candidates, current_rules, ground_truth_rules, users, objects, top_k,
                             semantic_cache=None, **kw):
            b = base_cap['batch']
            cap['requested'] = set(kw.get('requested') or ())
            cands = list(candidates)
            dg = mech.get('dguard')
            if (dg in ('possible', 'joint') or mech.get('transition_guard')) and base_cap['store'] is not None:
                current = semantic_cache.policy(current_rules, users, objects)
                idx_d, bad_e = region(b)
                kept = []
                for c in cands:
                    if is_native(c.rule):
                        kept.append(c)
                        continue
                    if dg in ('possible', 'joint') and guard and next(
                            poss_hits(c.rule, b, current_rules, joint=(dg == 'joint')), None) is not None:
                        cap['dguard_pruned'] += 1
                        new = semantic_cache.rule(c.rule, users, objects) - current
                        if not any(in_region(p, idx_d, bad_e) for p in new):
                            cap['dguard_only'] += 1
                        continue
                    if mech.get('transition_guard') and transition_counts(
                            c.rule, b, current_rules, stop_at_first_p2i=True)['p2i']:
                        cap['transition_guard_pruned'] += 1
                        continue
                    kept.append(c)
                cands = kept
            return inner(cands, current_rules, ground_truth_rules, users, objects, top_k,
                         semantic_cache=semantic_cache, **kw)
        pm.oracle_review = review_validtime
        if mech.get('shield'):
            orig = self._active_demand_records

            def active():
                b = base_cap['batch']
                susp = [r for r, kind in cap['suspended'] if kind == 'indeterminate']
                recs = orig()
                if not susp:
                    return recs
                users, objects = base_cap['store'].flat(b)
                cover = set()
                for r in susp:
                    cover |= te.rule(r, users, objects)
                out = []
                for r in recs:
                    if r.request.permission in cover:
                        cap['shielded'] += 1
                    else:
                        out.append(r)
                return out
            self._active_demand_records = active
        return o_run(self)

    def process_batch(self, b):
        base_cap['batch'] = b
        if rc_mode and guard and base_cap['store'] is not None:
            store = base_cap['store']
            users, objects = store.flat(b)
            idx_d, bad_e = region(b)
            p0 = list(self.scenario.initial_policy())
            base = te.policy(p0, users, objects)
            keep, susp = [], []
            old = [r for r, _ in cap['suspended']]
            for r in list(self.current_rules) + old:
                if r.source != 'accepted':
                    keep.append(r)
                    continue
                new = te.rule(r, users, objects) - base
                bad_pts = [p for p in new if in_region(p, idx_d, bad_e)]
                if not bad_pts and rc_mode in ('possible', 'joint') and not is_native(r):
                    hit = next(poss_hits(r, b, p0, joint=(rc_mode == 'joint')), None)
                    bad_pts = [hit] if hit is not None else []
                if bad_pts:
                    kind = 'definite' if any(definite_bad(p, b) for p in bad_pts[:200]) else 'indeterminate'
                    susp.append((r, kind))
                else:
                    keep.append(r)
            now = [r for r, _ in susp]
            back = [r for r in old if r in keep]
            fresh = [r for r in now if r not in old]
            if fresh or back:
                cap['rc_events'].append(dict(batch=b, suspended=len(fresh), reinstated=len(back), suspended_now=len(susp),
                                             kinds=dict(Counter(k for _, k in susp))))
            self.current_rules[:] = keep
            cap['suspended'] = susp
        return o_pb(self, b)
    E.IncrementalExperiment.run, E.IncrementalExperiment.process_batch = run, process_batch

    # ------------------------------------------------------------ non-distorting structural support
    esup = mech.get('esupport')
    if esup:
        labels = set(esup['labels'])
        shadow = cap['esupport_shadow']
        o_proc = TR.DeniedDecisionTriage.process
        o_diag = TR.DeniedDecisionTriage._record_group_diagnostics

        def proc(self, records, **kw):
            records = list(records)
            b = base_cap['batch']
            adm = {r.request.request_id for r in records}
            for r in base_cap['denied']:
                rid = r.request.request_id
                if rid in adm or rid in cap['esupport_seen']:
                    continue
                lab = ROUTE_KEY.get(base_cap['label'].get((tuple(r.request.permission), b)))
                if lab in labels and self._data_is_valid(r):
                    cap['esupport_seen'].add(rid)
                    cap['esupport_added'][lab] += 1
                    for key in self._pattern_keys(r):
                        g = shadow.setdefault(key, dict(ids=set(), subjects=set(), objects=set(), batches=set()))
                        g['ids'].add(rid)
                        g['subjects'].add(r.request.subject_id)
                        g['objects'].add(r.request.object_id)
                        g['batches'].add(r.request.batch_id)
            return o_proc(self, records, **kw)

        def diag(self, groups, scores, threshold):
            qualified = o_diag(self, groups, scores, threshold)
            cfg = self.config
            have = {g.key for g in qualified}
            weights = bounds = None
            if esup.get('mode') == 'thr+score' and self.weight_history:
                w = self.weight_history[-1].get('weights') or {}
                weights = [w.get('support'), w.get('stability'), w.get('diversity')]
                cal = self.calibrator
                if cal is not None and cal.weights is not None and cal.bounds:
                    bounds = [tuple(x) for x in cal.bounds]
                else:
                    raw = [[float(g.support), float(len(g.batches)), (len(g.subjects) * len(g.objects)) ** 0.5]
                           for g in groups]
                    bounds = [(min(c), max(c)) for c in zip(*raw)] if raw else None
            extra = []
            for group, raw_score in zip(groups, scores):
                if group.key in have:
                    continue
                sh = shadow.get(group.key)
                if not sh:
                    continue
                support = group.support + len(sh['ids'] - set(group.records))
                batches = len(group.batches | sh['batches'])
                subjects = len(group.subjects | sh['subjects'])
                objects = len(group.objects | sh['objects'])
                score = float(raw_score)
                if weights and bounds and None not in weights:
                    row = [float(support), float(batches), (subjects * objects) ** 0.5]
                    norm = [0.5 if hi == lo else min(1.0, max(0.0, (v - lo) / (hi - lo))) for v, (lo, hi) in zip(row, bounds)]
                    score = max(score, sum(wi * ni for wi, ni in zip(weights, norm)))
                if (support >= cfg.min_support and batches >= cfg.min_batches and subjects >= cfg.min_subjects
                        and objects >= cfg.min_objects and score >= threshold):
                    extra.append(group)
                    cap['esupport_rescued'] += 1
                    cap['esupport_rescued_keys'].add(repr(group.key))
                    d = self.last_group_diagnostics.get(group.key)
                    if d is not None:
                        d['qualified'] = True
            return qualified + extra
        TR.DeniedDecisionTriage.process = proc
        TR.DeniedDecisionTriage._record_group_diagnostics = diag

    # ------------------------------------------------------------ reviewer wrapper: observers, witness, two keys
    o_ans = FB.FeedbackContext.answer         # wrapper of extensions_recert (asym reviewer, answer log, vCTR)
    rv = base_mech.get('reviewer')
    wit = mech.get('witness')

    def model_answer(self, candidate, new_allow, valid, truth, salt):
        """A second, independent answer of the same reviewer model (salted coin)."""
        draw = FB.coin(self.seed, self.dataset, self.batch, (candidate.rule.canonical_key, salt))
        if rv and rv['model'] == 'asym':
            u = draw / 2.0 ** 64
            if valid:
                return not (u < rv['eps_minus'])
            if not new_allow:
                return False
            return u < (rv['eps_plus'] if (new_allow & truth) else rv['eps_minus'])
        if self.scenario == 'symmetric_flip_5pct':
            flip = draw * 20 < 2 ** 64
            return bool(new_allow) and ((not valid) if flip else valid)
        return bool(valid)

    def pick_witnesses(candidate, new_allow, demanded, pool, k, how, batch):
        """Truth-free choice of k witness permissions in NewAllow \\ D_out. 'far': the permissions whose subject
        and object carry the least demand inside the candidate; 'rand': a keyed pseudo-random choice."""
        if how == 'rand':
            salt = repr((candidate.rule.canonical_key, batch)).encode()
            return heapq.nsmallest(k, pool, key=lambda p: (zlib.crc32(salt + repr(p).encode()), p))
        cs, co = Counter(), Counter()
        for s, o, _ in demanded:
            cs[s] += 1
            co[o] += 1
        return heapq.nsmallest(k, pool, key=lambda p: (cs[p[0]] + co[p[1]], cs[p[0]], p))

    def undo_approval(self, valid):
        ev = self.events[-1]
        ev['approve'], ev['false_approval'], ev['false_rejection'] = False, False, bool(valid)
        if base_cap.get('answers'):
            base_cap['answers'][-1]['approve'] = False
        if base_cap.get('approved'):
            base_cap['approved'].pop()

    def answer(self, candidate, new_allow, valid, nominal_position, actual_position, truth):
        t0 = time.perf_counter()
        b = self.batch
        store = base_cap['store']
        demanded = new_allow & cap['requested']
        pool = new_allow - demanded
        rec = dict(batch=b, n=len(new_allow), d=len(demanded), valid=bool(valid), invalid=len(new_allow - truth))
        native = is_native(candidate.rule)
        if obs:
            rules_now = list(self.engine.current_rules)
            vt_cur = tc.policy(rules_now, dom.users, dom.objects)
            new_vt = tc.rule(candidate.rule, dom.users, dom.objects) - vt_cur
            rec.update(n_vt=len(new_vt), invalid_vt=len(new_vt - truth),
                       deny_vt=sum(1 for p in new_vt if dom.in_deny_true(p)))
            if not native and store is not None and store.injected_entities:
                moves = transition_counts(candidate.rule, b, rules_now)
                rec.update(na2i=moves['na2i'], p2i=moves['p2i'], i2i=moves['i2i'],
                           transitions_truncated=moves['truncated'])
                rec['poss_hit'] = (next(poss_hits(candidate.rule, b, rules_now), None) is not None) if guard else None
                rec['joint_hit'] = (next(poss_hits(candidate.rule, b, rules_now, joint=True), None) is not None) if guard else None
            if pool:
                far = pick_witnesses(candidate, new_allow, demanded, pool, 3, 'far', b)
                rnd = pick_witnesses(candidate, new_allow, demanded, pool, 3, 'rand', b)
                rec['w_far'] = [w in truth for w in far]
                rec['w_rand'] = [w in truth for w in rnd]
        cap['t_obs'] += time.perf_counter() - t0
        approve = o_ans(self, candidate, new_allow, valid, nominal_position, actual_position, truth)
        if wit and pool:
            ws = pick_witnesses(candidate, new_allow, demanded, pool, int(wit.get('k', 1)), wit.get('pick', 'far'), b)
            eps = float(wit.get('eps', 0.0))
            denied_w = False
            for j, w in enumerate(ws):
                cap['witness_checks'] += 1
                ok = w in truth
                if eps > 0:
                    u = FB.coin(self.seed, self.dataset, b, (candidate.rule.canonical_key, 'witness', j)) / 2.0 ** 64
                    if u < eps:
                        ok = not ok
                if not ok:
                    denied_w = True
                    break
            rec['witness_denied'] = denied_w
            if denied_w:
                cap['witness_rejects'] += 1
                if approve:
                    undo_approval(self, valid)
                    approve = False
        if mech.get('twokey') and approve and (rec['n'] - rec['d']) > rec['d']:
            cap['second_asks'] += 1
            rec['second'] = True
            if not model_answer(self, candidate, new_allow, valid, truth, 'second-key'):
                cap['second_rejects'] += 1
                undo_approval(self, valid)
                approve = False
        rec['approve'] = bool(approve)
        cap['answers'].append(rec)
        return approve
    FB.FeedbackContext.answer = answer

    # ------------------------------------------------------------ post-run observers
    def retro():
        """Bitemporal A3 monitor on the injected keys: definite value at (v=t, k=t) vs truth, and the first
        knowledge time t' > t at which the store's own value for valid time t differs."""
        store = base_cap['store']
        if store is None or not store.injected:
            return dict(keys=0, violations=0)

        def value(side, e, k, v, kt):
            el = [x for x in store.versions[(side, e, k)] if x['v0'] <= v < x['v1'] and x['k0'] <= kt < x['k1']]
            vals = {x['values'] for x in el}
            return next(iter(vals)) if len(vals) == 1 else None      # None: nothing recorded or contradiction
        viol, det, lat = [], 0, []
        for (side, e, k) in sorted(store.injected):
            tv = (dom.users if side == 's' else dom.objects)[e].get(k)
            true = frozenset() if tv is None else (tv if isinstance(tv, frozenset) else frozenset([tv]))
            for t in range(8):
                v0 = value(side, e, k, t, t)
                if v0 is None or v0 == true:
                    continue
                first = next((t2 for t2 in range(t + 1, 8) if value(side, e, k, t, t2) not in (None, v0)), None)
                viol.append(dict(side=side, entity=e, attribute=k, epoch=t, detected_at=first))
                if first is not None:
                    det += 1
                    lat.append(first - t)
        return dict(keys=len(store.injected), violations=len(viol), key_count=len({(x['side'], x['entity'], x['attribute']) for x in viol}),
                    detected=det, undetected=len(viol) - det, latency=dict(Counter(lat)), sample=viol[:6])

    def post(res):
        exp = base_cap['exp']
        ans = cap['answers']
        out = dict(mech=mech)
        nb = len(exp.policy_snapshots)
        truth_by = [tc.policy(exp.scenario.ground_truth_rules(b), dom.users, dom.objects) for b in range(nb)]
        vt_states = [tc.policy(list(exp.policy_snapshots[b]), dom.users, dom.objects) for b in range(nb)]
        out['vt_breach_by_epoch'] = [sum(1 for p in s if dom.in_deny_true(p)) for s in vt_states]
        out['vt_ogp_by_epoch'] = [len(s - tr) for s, tr in zip(vt_states, truth_by)]
        appr = [a for a in ans if a['approve']]
        asked_bad = [a for a in ans if not a['valid']]
        out.update(asked=len(ans), approved=len(appr),
                   exposure_invalid_asked=sum(a['invalid'] for a in asked_bad),
                   exposure_n_asked_invalid=sum(a['n'] for a in asked_bad),
                   fa_perm=sum(a['invalid'] for a in appr if not a['valid']),
                   fa_count=sum(1 for a in appr if not a['valid']),
                   fa_max_n=max((a['n'] for a in appr if not a['valid']), default=0),
                   dguard_pruned=cap['dguard_pruned'], dguard_only=cap['dguard_only'],
                   transition_guard_pruned=cap['transition_guard_pruned'], rc_events=cap['rc_events'],
                   suspended_at_end=len(cap['suspended']), suspended_kinds=dict(Counter(k for _, k in cap['suspended'])),
                   suspended_rule_epochs=sum(e['suspended_now'] for e in cap['rc_events']),
                   shielded=cap['shielded'], witness_checks=cap['witness_checks'], witness_rejects=cap['witness_rejects'],
                   second_asks=cap['second_asks'], second_rejects=cap['second_rejects'],
                   esupport_added=dict(cap['esupport_added']), esupport_rescued=cap['esupport_rescued'],
                   esupport_rescued_groups=len(cap['esupport_rescued_keys']), obs_seconds=round(cap['t_obs'], 3))
        if obs:
            lat = [a for a in appr if a['valid'] and a.get('invalid_vt', 0) > 0]
            out.update(latent_invalid_approvals=len(lat), latent_invalid_perms=sum(a['invalid_vt'] for a in lat),
                       latent_deny_perms=sum(a['deny_vt'] for a in lat),
                       latent_poss_hit=sum(1 for a in lat if a.get('poss_hit')),
                       latent_joint_hit=sum(1 for a in lat if a.get('joint_hit')),
                       latent_deny_approvals=sum(1 for a in lat if a.get('deny_vt', 0) > 0),
                       latent_deny_joint_hit=sum(1 for a in lat if a.get('deny_vt', 0) > 0 and a.get('joint_hit')),
                       approvals_poss_hit=sum(1 for a in appr if a.get('poss_hit')),
                       approvals_joint_hit=sum(1 for a in appr if a.get('joint_hit')),
                       valid_vt_approvals_joint_hit=sum(1 for a in appr if a.get('joint_hit') and a['valid'] and not a.get('invalid_vt')),
                       asked_poss_hit=sum(1 for a in ans if a.get('poss_hit')),
                       asked_joint_hit=sum(1 for a in ans if a.get('joint_hit')),
                       transitions=dict(na2i_approved=sum(a.get('na2i', 0) for a in appr), p2i_approved=sum(a.get('p2i', 0) for a in appr),
                               approvals_with_p2i=sum(1 for a in appr if a.get('p2i', 0)),
                               approvals_with_na2i=sum(1 for a in appr if a.get('na2i', 0)),
                               asked_with_p2i=sum(1 for a in ans if a.get('p2i', 0)),
                               asked_with_na2i=sum(1 for a in ans if a.get('na2i', 0)),
                               na2p_approved=sum(a['n'] for a in appr), truncated=sum(a.get('transitions_truncated', 0) for a in ans)),
                       candidates=[[a['batch'], a['n'], a['d'], int(a['valid']), a['invalid'], int(a['approve']),
                                    a.get('n_vt'), a.get('invalid_vt'), a.get('deny_vt'), a.get('p2i'), a.get('na2i'),
                                    (a.get('w_far') or [None])[0], (a.get('w_rand') or [None])[0],
                                    None if a.get('w_far') is None else int(all(a['w_far'])),
                                    None if a.get('w_rand') is None else int(all(a['w_rand']))] for a in ans])
            cert_cost = []
            for t, r in sorted(cap['cert_batch'].items()):
                up, um = sorted(set(r['pages'])), sorted(set(r['meta']))
                mp_f, mp_m = multiproof_nodes(r['fact_n'], up), multiproof_nodes(r['meta_n'], um)
                cert_cost.append(dict(epoch=t, certs=r['certs'], publications=len(r['omegas']), fact_leaves=r['fact_n'],
                               meta_leaves=r['meta_n'], page_openings=len(r['pages']), unique_pages=len(up),
                               meta_openings=len(r['meta']), unique_meta=len(um),
                               sibling_hashes_individual=r['page_path'] + r['meta_path'],
                               sibling_hashes_multiproof=mp_f + mp_m, bytes_individual=r['bytes'],
                               bytes_unique_leaves=sum(r['page_bytes'].values()) + sum(r['meta_bytes'].values())))
            out['cert_cost'] = cert_cost
            out['retro'] = retro()
        res['validtime_obs'] = out
        return res
    return post


