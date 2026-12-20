import sys; sys.dont_write_bytecode = True
"""Signed/Horn bitemporal store with epoch Merkle roots Omega_t, cut certificates and an
independent certificate verifier (CG-Triage).

Store model (signed Horn facts, bitemporal versions and epoch publication on one ABAC-Lab catalogue)
  * every (entity, attribute) of the policy vocabulary holds value-set versions with a valid
    interval [v0,v1) and a knowledge interval [k0,k1); a version asserts +a(e,x) for x in its
    values and -a(e,x) for every other x (closed-world completion). For single-valued
    attributes the negatives are the SAFE signed Horn clause
        -a(e,w) <- +a(e,v), +dom_a(w), v != w          (+dom_a(w) in the body keeps it safe)
  * a business Horn program per domain (derived attributes / semantic contradictions), each
    clause entity-local and safe; admitted only if it is consistent on the clean catalogue
  * the slice of epoch t is sigma_t = (v = t, k = t); a missing literal pair gives U (gap), a
    contradicting pair gives U (conflict); rules are ranked on NA < P < I < D (deny-overrides)
  * per-request projection on (s, o) is exact under entity-local safe Horn clauses

Epoch publication: Omega_t = H(omega/v1, domain, t, facts root, meta root), where the facts tree
holds one page per (side, entity, attribute) with the versions eligible at (t, t), and the meta
tree holds the vocabulary, the attribute kinds + Horn clauses, finite domains, the schema
contract E (type -> operations, or E-off), the explicit-deny rules D and the deployed P_t.

certify(q, t) -> cut certificate (route label, opened pages and meta leaves with Merkle paths);
verify_cert(q, cert, Omega_t) reads only (q, cert, Omega_t): it re-checks every Merkle path and
re-derives the route with its own evaluator (independent of the store's evaluator).
"""
import json
from collections import defaultdict
from pathlib import Path

SRC = Path(__file__).resolve().parent
sys.path.insert(0, str(SRC))
import common as C  # noqa: E402

INF = C.INF
F_, U_, T_ = 0, 1, 2
NA, P, I, D = 0, 1, 2, 3
RANK_NAME = {NA: 'NA', P: 'P', I: 'I', D: 'D'}
ROUTES = ('E', 'D', 'P', 'I_conf', 'I_gap', 'NA*')


# =========================================================================== Horn program
def _course_dept(course, departments):
    for d in sorted(departments, key=len, reverse=True):
        if str(course).startswith(d):
            return d
    return None


def _tenant_of(dept, tenants):
    if dept in (None, 'none'):
        return None
    best = None
    for t in tenants:
        if t != 'none' and str(dept).startswith(t) and (best is None or len(t) > len(best)):
            best = t
    return best


# Workforce organisation chart (workforce.abac groups its users by position under these units)
WF_POSITION_DEPT = {'applicationAdmin': 'admin', 'workforceManager': 'workforce', 'technician': 'workforce',
                    'helpdeskManager': 'helpdesk', 'helpdeskOperator': 'helpdesk',
                    'warehouseManager': 'warehouse', 'warehouseOperator': 'warehouse',
                    'salesManager': 'sales', 'maintenanceManager': 'maintenance'}
WF_SUPPORT_GROUPS = ('companySupport', 'residentialSupport')
WF_TYPE_DEPT = {'contract': 'workforce', 'workOrder': 'workforce', 'task': 'workforce',
                'resourceRequest': 'warehouse', 'stockRefillRequest': 'warehouse'}


def business_clauses(dom):
    """Ground, entity-local, safe signed Horn clauses: (id, side, head(sign, attr, value), body)."""
    out = []

    def values(side, k):
        cat = dom.users if side == 's' else dom.objects
        vs = set()
        for a in cat.values():
            v = a.get(k)
            if v is None:
                continue
            vs |= set(v) if isinstance(v, frozenset) else {v}
        return vs
    if dom.name == 'university':
        depts = values('s', 'department') | values('o', 'departments')
        for c in sorted(values('o', 'crs') | values('s', 'crsTaken') | values('s', 'crsTaught')):
            d = _course_dept(c, depts)
            if d is None:
                continue
            out.append(('U-H1a', 'o', ('+', 'departments', d), (('crs', c),)))
            out.append(('U-H1b', 's', ('+', 'department', d), (('crsTaught', c),)))
            out.append(('U-H1c', 's', ('+', 'department', d), (('crsTaken', c),)))
            out.append(('U-H2', 's', ('-', 'position', 'applicant'), (('crsTaken', c),)))
    elif dom.name == 'workforce':
        for p, d in sorted(WF_POSITION_DEPT.items()):
            out.append(('W-H1', 's', ('+', 'department', d), (('position', p),)))
        for g in WF_SUPPORT_GROUPS:
            out.append(('W-H2', 's', ('+', 'isCustomerSupport', 'True'), (('group', g),)))
        for t, d in sorted(WF_TYPE_DEPT.items()):
            out.append(('W-H3', 'o', ('+', 'department', d), (('type', t),)))
    elif dom.name == 'edocument':
        for side in ('s', 'o'):
            tenants = values(side, 'tenant')
            for dep in sorted(values(side, 'department')):
                t = _tenant_of(dep, tenants)
                if t is not None:
                    out.append(('E-H1', side, ('+', 'tenant', t), (('department', dep),)))
        out.append(('E-H2', 's', ('-', 'registered', 'True'), (('role', 'admin'),)))
    return out


class HornProgram:
    """Business clauses admitted by the clean-catalogue consistency gate (+ functional closure)."""

    def __init__(self, dom):
        self.dom = dom
        cands = business_clauses(dom)
        self.report = []
        fires = defaultdict(int)
        bad = defaultdict(list)
        for cid, side, (sg, hk, hv), body in cands:
            cat = dom.users if side == 's' else dom.objects
            for e, a in cat.items():
                if all(_has(a.get(bk), bv) for bk, bv in body):
                    fires[(cid, side, hk, hv, body)] += 1
                    holds = _has(a.get(hk), hv)
                    if (sg == '+' and not holds) or (sg == '-' and holds):
                        bad[(cid, side, hk, hv, body)].append(e)
        self.clauses = []
        for cid, side, (sg, hk, hv), body in cands:
            key = (cid, side, hk, hv, body)
            ok = not bad[key]
            self.report.append(dict(family=cid, side=side, head=[sg, hk, hv], body=[list(b) for b in body],
                                    fires_on_clean=fires[key], contradictions_on_clean=len(bad[key]),
                                    example=sorted(bad[key])[:3], kept=ok))
            if ok:
                self.clauses.append(dict(id=cid, side=side, sign=sg, attr=hk, value=hv,
                                         body=tuple(tuple(b) for b in body)))
        self.by_head = defaultdict(list)
        for c in self.clauses:
            self.by_head[(c['side'], c['attr'])].append(c)
        for key in self.by_head:
            self.by_head[key].sort(key=lambda c: (c['sign'], str(c['value']), repr(c['body']), c['id']))
        # acyclicity of the attribute dependency graph (bodies never depend on their own head)
        deps = defaultdict(set)
        for c in self.clauses:
            for bk, _ in c['body']:
                deps[(c['side'], c['attr'])].add((c['side'], bk))
        seen, stack = set(), set()

        def visit(n):
            if n in stack:
                raise ValueError(f'cyclic Horn program at {n}')
            if n in seen:
                return
            stack.add(n)
            for m in deps.get(n, ()):
                visit(m)
            stack.discard(n)
            seen.add(n)
        for n in list(deps):
            visit(n)
        self.deps = deps

    def attributes(self):
        sub, obj = set(), set()
        for c in self.clauses:
            tgt = sub if c['side'] == 's' else obj
            tgt.add(c['attr'])
            tgt.update(bk for bk, _ in c['body'])
        return sub, obj

    def canonical(self, side, k):
        return [[c['id'], c['sign'], c['value'], [list(b) for b in c['body']]] for c in self.by_head.get((side, k), ())]

    def summary(self):
        fam = defaultdict(lambda: dict(candidates=0, kept=0, fires_on_clean=0, contradictions=0))
        for r in self.report:
            f = fam[r['family']]
            f['candidates'] += 1
            f['kept'] += r['kept']
            f['fires_on_clean'] += r['fires_on_clean']
            f['contradictions'] += r['contradictions_on_clean']
        return dict(fam)


def _has(actual, v):
    if actual is None:
        return False
    if isinstance(actual, frozenset):
        return v in actual
    return actual == v


# =========================================================================== Merkle
def leaf_hash(obj):
    return C.H('leaf/v1', obj)


def node_hash(a, b):
    return C.H('node/v1', a, b)


class Merkle:
    """Binary Merkle tree; an odd last node is carried up unchanged; root binds the leaf count."""

    def __init__(self, leaf_hashes):
        self.n = len(leaf_hashes)
        levels = [list(leaf_hashes)]
        while len(levels[-1]) > 1:
            lv = levels[-1]
            levels.append([node_hash(lv[j], lv[j + 1]) if j + 1 < len(lv) else lv[j] for j in range(0, len(lv), 2)])
        self.levels = levels
        top = levels[-1][0] if self.n else C.H('empty/v1')
        self.root = C.H('root/v1', self.n, top)

    def proof(self, i):
        path = []
        for lv in self.levels[:-1]:
            sib = i ^ 1
            path.append(lv[sib] if sib < len(lv) else None)
            i //= 2
        return path


def merkle_verify(lh, i, n, path, root):
    if not (isinstance(i, int) and isinstance(n, int) and 0 <= i < n):
        return False
    width, h = n, lh
    steps = 0
    while width > 1:
        if steps >= len(path):
            return False
        sib = i ^ 1
        p = path[steps]
        if sib < width:
            if not isinstance(p, str):
                return False
            h = node_hash(p, h) if i % 2 else node_hash(h, p)
        elif p is not None:
            return False
        i //= 2
        width = (width + 1) // 2
        steps += 1
    if steps != len(path):
        return False
    return C.H('root/v1', n, h) == root


# =========================================================================== canonical rules
def canon_rule(r):
    return [r.rule_id,
            [[n, sorted(v)] for n, v in r.subject_conditions],
            [[n, sorted(v)] for n, v in r.object_conditions],
            sorted(r.actions),
            [[c.u_attr, c.op, c.r_attr] for c in r.constraints]]


# =========================================================================== the store
class SignedStore:
    """Signed facts with [v0,v1) x [k0,k1) intervals over one ABAC-Lab catalogue."""

    def __init__(self, dom, program, contract_on=True):
        self.dom = dom
        self.program = program
        hs, ho = program.attributes()
        # The footprint covers the whole attribute schema of the catalogue: QSC mines rules on any
        # catalogue attribute (e.g. Workforce assignedRegion), so a store limited to the attributes
        # of the full policy could not certify requests against such deployed rules.
        cat_s = {k for a in dom.users.values() for k in a}
        cat_o = {k for a in dom.objects.values() for k in a}
        self.policy_vocab = {'s': sorted(dom.sub_attrs | {'uid'}), 'o': sorted(dom.obj_attrs | {'rid'})}
        self.vocab = {'s': sorted(dom.sub_attrs | hs | cat_s | {'uid'}), 'o': sorted(dom.obj_attrs | ho | cat_o | {'rid'})}
        self.contract_on = contract_on
        self.versions = {}
        self.domains = defaultdict(set)
        for side, cat in (('s', dom.users), ('o', dom.objects)):
            for e, a in cat.items():
                for k in self.vocab[side]:
                    v = a.get(k)
                    vals = frozenset() if v is None else (v if isinstance(v, frozenset) else frozenset([v]))
                    self.versions[(side, e, k)] = [dict(values=vals, absent=v is None, v0=0, v1=INF, k0=0, k1=INF,
                                                        origin='base')]
                    self.domains[(side, k)] |= vals
        for r in list(dom.rules) + list(dom.deny_rules):
            for n, vals in r.subject_conditions:
                self.domains[('s', n)] |= set(vals)
            for n, vals in r.object_conditions:
                self.domains[('o', n)] |= set(vals)
        for c in program.clauses:
            self.domains[(c['side'], c['attr'])].add(c['value'])
            for bk, bv in c['body']:
                self.domains[(c['side'], bk)].add(bv)
        self.domains = {k: frozenset(v) for k, v in self.domains.items()}
        self.kind = {(side, k): dom.kinds.get((side, k), 'scalar') for side in 'so' for k in self.vocab[side]}
        self.injected = defaultdict(list)
        self.injected_entities = set()
        self._flat = {}
        self._view = {}
        self._clean_leaf = {}
        self._publications = {}
        self._possible = {}

    # ---------------------------------------------------------------- injections
    def lag(self, side, e, k, until):
        for ver in self.versions[(side, e, k)]:
            if ver['origin'] == 'base':
                ver['k0'] = until
        self.injected[(side, e, k)].append(('gap', until))
        self.injected_entities.add((side, e))
        self._invalidate()

    def contradict(self, side, e, k, wrong, start, stop):
        self.versions[(side, e, k)].append(dict(values=frozenset([wrong]), absent=False, v0=0, v1=INF,
                                                k0=start, k1=stop, origin='erroneous'))
        self.injected[(side, e, k)].append(('conflict', start, stop, wrong))
        self.injected_entities.add((side, e))
        self._invalidate()

    def _invalidate(self):
        self._flat.clear()
        self._view.clear()
        self._publications.clear()
        self._possible.clear()

    # ---------------------------------------------------------------- slices
    def eligible(self, side, e, k, t):
        return [v for v in self.versions.get((side, e, k), ())
                if v['v0'] <= t < v['v1'] and v['k0'] <= t < v['k1']]

    def view(self, side, e, t):
        """Saturated literal view of one entity at sigma_t: k -> (POS, vers, dplus, dminus, kind)."""
        key = (side, e, t) if (side, e) in self.injected_entities else (side, e)
        got = self._view.get(key)
        if got is not None:
            return got
        out = {}

        def attr(k):
            if k in out:
                return out[k]
            vers = [v['values'] for v in self.eligible(side, e, k, t)]
            dplus, dminus = set(), set()
            for c in self.program.by_head.get((side, k), ()):
                if all(bv in attr(bk)[0] for bk, bv in c['body']):
                    (dplus if c['sign'] == '+' else dminus).add(c['value'])
            pos = frozenset().union(*vers) | dplus if vers else frozenset(dplus)
            rec = (pos, vers, frozenset(dplus), frozenset(dminus), self.kind.get((side, k), 'scalar'))
            out[k] = rec
            return rec
        for k in self.vocab[side]:
            attr(k)
        self._view[key] = out
        return out

    @staticmethod
    def _neg(rec, x):
        pos, vers, dplus, dminus, kind = rec
        if any(x not in V for V in vers) or x in dminus:
            return True
        return kind == 'scalar' and any(p != x for p in dplus)

    def atom(self, side, e, k, x, t):
        rec = self.view(side, e, t).get(k)
        if rec is None:
            return U_, 'gap'
        pos = x in rec[0]
        neg = self._neg(rec, x)
        if pos == neg:
            return U_, ('conflict' if pos else 'gap')
        return (T_ if pos else F_), None

    def status(self, side, e, k, t):
        rec = self.view(side, e, t).get(k)
        if rec is None:
            return 'gap'
        pos, vers, dplus, dminus, kind = rec
        if any(self._neg(rec, x) for x in pos):
            return 'conflict'
        if not vers and not (kind == 'scalar' and dplus):
            return 'gap'            # nothing recorded and no derived value: the attribute is unknown
        return 'ok'

    def flat(self, t):
        """Flat catalogue of epoch t as a naive PIP serves it (unknown attribute omitted, latest
        recorded version wins, no inference): the PEP and QSC see only this view."""
        if t in self._flat:
            return self._flat[t]
        if self.clean_at(t):
            self._flat[t] = (self.dom.users, self.dom.objects)
            return self._flat[t]
        users = {e: dict(a) for e, a in self.dom.users.items()}
        objects = {e: dict(a) for e, a in self.dom.objects.items()}
        for (side, e, k) in sorted(self.injected):
            target = (users if side == 's' else objects)[e]
            el = self.eligible(side, e, k, t)
            if not el:
                target.pop(k, None)
                continue
            chosen = max(el, key=lambda v: (v['k0'], v['origin'] == 'erroneous'))
            if chosen['absent']:
                target.pop(k, None)
                continue
            target[k] = chosen['values'] if self.kind.get((side, k)) == 'set' else next(iter(chosen['values']))
        self._flat[t] = (users, objects)
        return users, objects

    def clean_at(self, t):
        for key in self.injected:
            el = self.eligible(*key, t)
            if len(el) != 1 or el[0]['origin'] != 'base':
                return False
        return True

    # ---------------------------------------------------------------- 4-valued evaluation
    def _cond(self, side, e, name, allowed, t, blk):
        best = F_
        for x in sorted(allowed):
            v, why = self.atom(side, e, name, x, t)
            if why:
                blk.add((side, e, name, why))
            best = max(best, v)
            if best == T_:
                return T_
        return best

    def _constraint(self, c, s, o, t, blk):
        """eq / contains / elem_of = exists x. u(s,x) & r(o,x); superset = forall x. r(o,x) -> u(s,x)
        over the finite domain; one sentinel stands for every unrecorded value."""
        ra, rb = self.view('s', s, t).get(c.u_attr), self.view('o', o, t).get(c.r_attr)
        dom = set()
        for rec in (ra, rb):
            if rec is not None:
                dom |= rec[0] | rec[3]
        sentinel = object()

        def val(side, e, name, rec, x):
            if x is sentinel:
                if rec is None:
                    return U_, 'gap'
                pos, vers, dplus, dminus, kind = rec
                if vers or (kind == 'scalar' and dplus):
                    return F_, None
                return U_, 'gap'
            return self.atom(side, e, name, x, t)
        xs = sorted(dom, key=str) + [sentinel]
        local = set()
        if c.op == 'superset':
            acc = T_
            for x in xs:
                a, wa = val('s', s, c.u_attr, ra, x)
                b, wb = val('o', o, c.r_attr, rb, x)
                for w, side, e, n in ((wa, 's', s, c.u_attr), (wb, 'o', o, c.r_attr)):
                    if w:
                        local.add((side, e, n, w))
                acc = min(acc, max(T_ - b, a))
        else:
            acc = F_
            for x in xs:
                a, wa = val('s', s, c.u_attr, ra, x)
                b, wb = val('o', o, c.r_attr, rb, x)
                for w, side, e, n in ((wa, 's', s, c.u_attr), (wb, 'o', o, c.r_attr)):
                    if w:
                        local.add((side, e, n, w))
                acc = max(acc, min(a, b))
                if acc == T_:
                    break
        if acc == U_:
            blk |= local
        return acc

    def rule_rank(self, rule, effect, perm, t, blk):
        s, o, a = perm
        if a not in rule.actions:
            return NA
        local = set()
        tgt = T_
        for name, allowed in rule.subject_conditions:
            tgt = min(tgt, self._cond('s', s, name, allowed, t, local))
            if tgt == F_:
                return NA
        for name, allowed in rule.object_conditions:
            tgt = min(tgt, self._cond('o', o, name, allowed, t, local))
            if tgt == F_:
                return NA
        if tgt == U_:
            blk |= local
            return I
        cond = T_
        for c in rule.constraints:
            cond = min(cond, self._constraint(c, s, o, t, local))
            if cond == F_:
                return NA
        if cond == U_:
            blk |= local
            return I
        return effect

    def decide(self, perm, t, permit_rules, deny_rules):
        blk = set()
        dec = NA
        for r in deny_rules:
            dec = max(dec, self.rule_rank(r, D, perm, t, blk))
        for r in permit_rules:
            dec = max(dec, self.rule_rank(r, P, perm, t, blk))
        return dec, sorted(blk)

    def type_of(self, o, t):
        """Determined object type at sigma_t, or None when unknown / absent."""
        if self.status('o', o, 'type', t) != 'ok':
            return None
        pos = self.view('o', o, t)['type'][0]
        return next(iter(pos)) if len(pos) == 1 else None

    def route(self, perm, t, permit_rules, deny_rules, schema):
        """Route of one PEP-denied request: E | D | P | I_conf | I_gap | NA* (store evaluator)."""
        s, o, a = perm
        if schema is not None:
            ty = self.type_of(o, t)
            if ty is not None and a not in schema.get(ty, frozenset()):
                return 'E', None
        blk = set()
        dec = NA
        for r in deny_rules:
            dec = max(dec, self.rule_rank(r, D, perm, t, blk))
            if dec == D:
                return 'D', r.rule_id
        for r in permit_rules:
            dec = max(dec, self.rule_rank(r, P, perm, t, blk))
        if dec == P:
            return 'P', None
        if dec == I:
            return ('I_conf' if any(b[3] == 'conflict' for b in blk) else 'I_gap'), None
        foot = [st for side, e in (('s', s), ('o', o)) for k in self.vocab[side]
                for st in [self.status(side, e, k, t)] if st != 'ok']
        if foot:
            return ('I_conf' if 'conflict' in foot else 'I_gap'), None
        return 'NA*', None

    # ---------------------------------------------------------------- C2: possibly-denied index
    def possible_index(self, t, schema):
        """N^<>_t (some deny rule ranks >= I) and possible schema errors at sigma_t."""
        key = (t, schema is not None)
        got = self._possible.get(key)
        if got is not None:
            return got
        idx = []
        for r in self.dom.deny_rules:
            S = frozenset(u for u in self.dom.users
                          if all(self._cond('s', u, n, v, t, set()) != F_ for n, v in r.subject_conditions))
            O = frozenset(o for o in self.dom.objects
                          if all(self._cond('o', o, n, v, t, set()) != F_ for n, v in r.object_conditions))
            idx.append((S, O, r.actions))
        bad_ops = {}
        if schema is not None:
            acts = frozenset(self.dom.actions)
            types = self.domains.get(('o', 'type'), frozenset())
            for o in self.dom.objects:
                ptypes = [x for x in sorted(types) if self.atom('o', o, 'type', x, t)[0] != F_]
                bad = set()
                for x in ptypes:
                    bad |= acts - schema.get(x, frozenset())
                if bad:
                    bad_ops[o] = frozenset(bad)
        got = (idx, bad_ops)
        self._possible[key] = got
        return got

    # ---------------------------------------------------------------- epoch publication
    def _page_obj(self, side, e, k, t):
        vers = sorted(([sorted(v['values'], key=str), bool(v['absent']), v['v0'], v['v1'], v['k0'], v['k1']]
                       for v in self.eligible(side, e, k, t)), key=lambda x: json.dumps(x))
        return ['page', side, e, k, vers]

    def publish(self, t, permit_rules, schema):
        """Build (or reuse) the epoch publication of sigma_t with the deployed P_t."""
        pkey = (t, tuple(sorted(json.dumps(canon_rule(r)) for r in permit_rules)), schema is not None)
        got = self._publications.get(pkey)
        if got is not None:
            return got
        keys = sorted(self.versions)
        hashes = []
        for key in keys:
            side, e, k = key
            if (side, e) not in self.injected_entities:
                h = self._clean_leaf.get(key)
                if h is None:
                    h = leaf_hash(self._page_obj(side, e, k, t))
                    self._clean_leaf[key] = h
            else:
                h = leaf_hash(self._page_obj(side, e, k, t))
            hashes.append(h)
        facts = Merkle(hashes)
        meta = []
        for side in 'so':
            meta.append(['vocab', side, list(self.vocab[side])])
            for k in self.vocab[side]:
                meta.append(['attr', side, k, dict(kind=self.kind.get((side, k), 'scalar'),
                                                   clauses=self.program.canonical(side, k))])
                meta.append(['dom', side, k, sorted(self.domains.get((side, k), ()), key=str)])
        meta.append(['contract', 'E', 'on' if schema is not None else 'off'])
        if schema is not None:
            for ty in sorted(self.domains.get(('o', 'type'), ()), key=str):
                meta.append(['ops', ty, sorted(schema.get(ty, frozenset()))])
        acts = sorted(set(self.dom.actions))
        for a in acts:
            meta.append(['deny', a, [canon_rule(r) for r in self.dom.deny_rules if a in r.actions]])
            meta.append(['permit', a, [canon_rule(r) for r in permit_rules if a in r.actions]])
        meta.sort(key=lambda m: json.dumps(m[:-1]))
        mtree = Merkle([leaf_hash(m) for m in meta])
        omega = C.H('omega/v1', self.dom.name, t, facts.n, facts.root, mtree.n, mtree.root)
        pub = dict(t=t, omega=omega, facts=facts, fact_index={k: i for i, k in enumerate(keys)}, meta=meta,
                   meta_tree=mtree, meta_index={tuple(m[:-1]): i for i, m in enumerate(meta)},
                   roots=dict(facts=[facts.n, facts.root], meta=[mtree.n, mtree.root]))
        if len(self._publications) > 64:
            self._publications.clear()
        self._publications[pkey] = pub
        return pub

    def certify(self, perm, t, permit_rules, deny_rules, schema, pub=None):
        """Store route + minimal cut certificate: exactly the leaves the verifier's evaluator reads
        (collected by a dry run of that evaluator over the publication)."""
        assert list(deny_rules) == list(self.dom.deny_rules), 'D is always published'
        label, witness = self.route(perm, t, permit_rules, deny_rules, schema)
        pub = pub or self.publish(t, permit_rules, schema)
        prov = _PubProvider(self, pub, t)
        v_label = _VerifierEval(prov, t).route(tuple(perm))
        cert = dict(v='cg-cert/1', domain=self.dom.name, epoch=t, q=list(perm), label=label, witness=witness,
                    roots=pub['roots'],
                    pages=[dict(leaf=self._page_obj(*key, t), i=pub['fact_index'][key],
                                path=pub['facts'].proof(pub['fact_index'][key])) for key in prov.pages_used],
                    meta=[dict(leaf=pub['meta'][pub['meta_index'][key]], i=pub['meta_index'][key],
                               path=pub['meta_tree'].proof(pub['meta_index'][key])) for key in prov.meta_used])
        return cert, pub['omega'], v_label


class _PubProvider:
    """Serves leaves of a publication to the verifier's evaluator and records what it reads."""

    def __init__(self, store, pub, t):
        self.store, self.pub, self.t = store, pub, t
        self.pages_used, self.meta_used, self._p, self._m = [], [], set(), set()

    def page(self, side, e, k):
        key = (side, e, k)
        if key not in self.pub['fact_index']:
            raise _Missing(('page', key))
        if key not in self._p:
            self._p.add(key)
            self.pages_used.append(key)
        return self.store._page_obj(side, e, k, self.t)[4]

    def meta(self, key):
        if key not in self.pub['meta_index']:
            raise _Missing(('meta', key))
        if key not in self._m:
            self._m.add(key)
            self.meta_used.append(key)
        return self.pub['meta'][self.pub['meta_index'][key]][-1]


# =========================================================================== independent verifier
class _Missing(Exception):
    pass


class _Reject(Exception):
    pass


class _VerifierEval:
    """Second, separately written evaluator: reads leaves only through `prov` (cert material)."""

    def __init__(self, prov, t):
        self.prov, self.t = prov, t
        self.memo = {}

    def _attr(self, side, e, k):
        key = (side, e, k)
        if key in self.memo:
            return self.memo[key]
        meta = self.prov.meta(('attr', side, k))
        vers = []
        for vals, absent, v0, v1, k0, k1 in self.prov.page(side, e, k):
            if v0 <= self.t < v1 and k0 <= self.t < k1:
                vers.append(frozenset(vals))
        plus, minus = set(), set()
        for cid, sign, value, body in meta['clauses']:
            if all(bv in self._attr(side, e, bk)['pos'] for bk, bv in body):
                (plus if sign == '+' else minus).add(value)
        pos = set().union(*vers) | plus if vers else set(plus)
        rec = dict(pos=frozenset(pos), vers=vers, plus=frozenset(plus), minus=frozenset(minus), kind=meta['kind'])
        self.memo[key] = rec
        return rec

    @staticmethod
    def _neg(rec, x):
        if any(x not in V for V in rec['vers']):
            return True
        if x in rec['minus']:
            return True
        return rec['kind'] == 'scalar' and any(p != x for p in rec['plus'])

    def _truth(self, rec, x):
        p, n = x in rec['pos'], self._neg(rec, x)
        if p and not n:
            return T_, None
        if n and not p:
            return F_, None
        return U_, ('conflict' if p else 'gap')

    def _status(self, side, e, k):
        rec = self._attr(side, e, k)
        if any(self._neg(rec, x) for x in rec['pos']):
            return 'conflict'
        if not rec['vers'] and not (rec['kind'] == 'scalar' and rec['plus']):
            return 'gap'
        return 'ok'

    def _cond(self, side, e, name, allowed, why):
        rec = self._attr(side, e, name)
        best = F_
        for x in sorted(allowed):
            v, w = self._truth(rec, x)
            if w:
                why.add((side, e, name, w))
            best = max(best, v)
            if best == T_:
                break
        return best

    def _relation(self, s, o, ua, op, ra, why):
        A, B = self._attr('s', s, ua), self._attr('o', o, ra)
        xs = sorted(A['pos'] | A['minus'] | B['pos'] | B['minus'], key=str)
        local = set()

        def other(rec):
            if rec['vers'] or (rec['kind'] == 'scalar' and rec['plus']):
                return F_, None
            return U_, 'gap'
        pairs = [(self._truth(A, x), self._truth(B, x)) for x in xs] + [(other(A), other(B))]
        if op == 'superset':
            acc = T_
            for (a, wa), (b, wb) in pairs:
                if wa:
                    local.add(('s', s, ua, wa))
                if wb:
                    local.add(('o', o, ra, wb))
                acc = min(acc, max(T_ - b, a))
        else:
            acc = F_
            for (a, wa), (b, wb) in pairs:
                if wa:
                    local.add(('s', s, ua, wa))
                if wb:
                    local.add(('o', o, ra, wb))
                acc = max(acc, min(a, b))
                if acc == T_:
                    break
        if acc == U_:
            why |= local
        return acc

    def _rank(self, rule, effect, s, o, a, why):
        rid, subc, objc, acts, cons = rule
        if a not in acts:
            return NA
        local = set()
        tgt = T_
        for name, allowed in subc:
            tgt = min(tgt, self._cond('s', s, name, allowed, local))
            if tgt == F_:
                return NA
        for name, allowed in objc:
            tgt = min(tgt, self._cond('o', o, name, allowed, local))
            if tgt == F_:
                return NA
        if tgt == U_:
            why |= local
            return I
        cond = T_
        for ua, op, ra in cons:
            cond = min(cond, self._relation(s, o, ua, op, ra, local))
            if cond == F_:
                return NA
        if cond == U_:
            why |= local
            return I
        return effect

    def route(self, perm):
        s, o, a = perm
        flag = self.prov.meta(('contract', 'E'))
        if flag == 'on':
            if self._status('o', o, 'type') == 'ok':
                pos = self._attr('o', o, 'type')['pos']
                if len(pos) == 1:
                    ty = next(iter(pos))
                    if a not in set(self.prov.meta(('ops', ty))):
                        return 'E'
        elif flag != 'off':
            raise _Reject('bad contract flag')
        why = set()
        dec = NA
        for rule in self.prov.meta(('deny', a)):
            dec = max(dec, self._rank(rule, D, s, o, a, why))
            if dec == D:
                return 'D'
        for rule in self.prov.meta(('permit', a)):
            dec = max(dec, self._rank(rule, P, s, o, a, why))
        if dec == P:
            return 'P'
        if dec == I:
            return 'I_conf' if any(w[3] == 'conflict' for w in why) else 'I_gap'
        bad = []
        for side, e in (('s', s), ('o', o)):
            for k in self.prov.meta(('vocab', side)):
                st = self._status(side, e, k)
                if st != 'ok':
                    bad.append(st)
        if bad:
            return 'I_conf' if 'conflict' in bad else 'I_gap'
        return 'NA*'


def verify_cert(q, cert, omega):
    """Accept iff every Merkle path checks against Omega_t and the route re-derived from the
    opened leaves alone equals the certificate's label. Reads only (q, cert, omega)."""
    try:
        if not isinstance(cert, dict) or cert.get('v') != 'cg-cert/1':
            raise _Reject('format')
        if list(q) != list(cert.get('q', ())):
            raise _Reject('request mismatch')
        t = cert['epoch']
        (fn, froot), (mn, mroot) = cert['roots']['facts'], cert['roots']['meta']
        if C.H('omega/v1', cert['domain'], t, fn, froot, mn, mroot) != omega:
            raise _Reject('root mismatch (Omega_t)')
        pages, meta = {}, {}
        for item in cert['pages']:
            leaf = item['leaf']
            if leaf[0] != 'page' or not merkle_verify(leaf_hash(leaf), item['i'], fn, item['path'], froot):
                raise _Reject('bad page path')
            pages[(leaf[1], leaf[2], leaf[3])] = leaf[4]
        for item in cert['meta']:
            leaf = item['leaf']
            if not merkle_verify(leaf_hash(leaf), item['i'], mn, item['path'], mroot):
                raise _Reject('bad meta path')
            meta[tuple(leaf[:-1])] = leaf[-1]

        class Prov:
            def page(self, side, e, k):
                if (side, e, k) not in pages:
                    raise _Missing(('page', side, e, k))
                return pages[(side, e, k)]

            def meta(self, key):
                if key not in meta:
                    raise _Missing(('meta', key))
                return meta[key]
        label = _VerifierEval(Prov(), t).route(tuple(q))
        if label != cert['label']:
            raise _Reject(f'label mismatch: certificate says {cert["label"]}, leaves give {label}')
        return True, 'ok', label
    except _Missing as m:
        return False, f'incomplete certificate: missing {m.args[0]}', None
    except _Reject as r:
        return False, str(r), None
    except (KeyError, TypeError, ValueError, IndexError) as x:
        return False, f'malformed: {type(x).__name__}', None


# =========================================================================== certificate mutations
def mutations(cert, omega_other=None):
    """Forgery families: each must be rejected by verify_cert."""
    import copy
    out = []
    c = copy.deepcopy(cert)
    c['roots']['facts'][1] = C.H('forged', c['roots']['facts'][1])
    out.append(('forged_facts_root', c))
    c = copy.deepcopy(cert)
    c['roots']['meta'][1] = C.H('forged', c['roots']['meta'][1])
    out.append(('forged_meta_root', c))
    for lab in ROUTES:
        if lab != cert['label']:
            c = copy.deepcopy(cert)
            c['label'] = lab
            out.append((f'relabel_{lab}', c))
    if cert['pages']:
        for j in range(len(cert['pages'])):
            c = copy.deepcopy(cert)
            del c['pages'][j]
            out.append((f'drop_page_{j}', c))
        c = copy.deepcopy(cert)
        leaf = c['pages'][0]['leaf']
        leaf[4] = [[['__forged__'], False, 0, INF, 0, INF]] if leaf[4] != [[['__forged__'], False, 0, INF, 0, INF]] else []
        out.append(('tamper_page_content', c))
    if cert['meta']:
        c = copy.deepcopy(cert)
        del c['meta'][-1]
        out.append(('drop_meta_last', c))
    c = copy.deepcopy(cert)
    c['epoch'] = cert['epoch'] + 1 if cert['epoch'] < 7 else cert['epoch'] - 1
    out.append(('swap_epoch_field', c))
    return out
