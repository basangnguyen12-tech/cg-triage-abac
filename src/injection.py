import sys; sys.dont_write_bytecode = True
"""Deterministic defect injection (CG-Triage): gaps / conflicts / errors and `mixed`.

Every channel draws from its own SHA-256 seeded RNG, keyed by
    sha256(json([channel, domain, seed, strategy, rate]))
so the result does not depend on the order in which channels are applied or on any other
random call. Valid requests of the tape are never altered; truth stays the valid-time truth.

  errors(r)    per batch, round(r * #invalid requests) invalid tape items become two clustered
               campaigns probing one schema-valid prohibited operation of a D region
               (3 subjects x 3 objects x 1 action); truth stays deny
  gaps(r)      round(r * #entities active in valid requests by batch 6) entities get one policy
               attribute (not uid/rid/type) recorded at epoch min(7, first valid use + delta),
               delta in {1, 2}; valid time from 0 (true bitemporal recording lag)
  conflicts(r) as gaps for the choice; one contradicting record on a single-valued policy
               attribute known during [first use, first use + 2); flat PIP = last writer wins
  mixed        {gaps: 0.2, conflicts: 0.1, errors: 0.2}
"""
from pathlib import Path

SRC = Path(__file__).resolve().parent
sys.path.insert(0, str(SRC))
import common as C  # noqa: E402

SCENARIOS = {
    'clean': {},
    'mixed': {'gaps': 0.2, 'conflicts': 0.1, 'errors': 0.2},
    'gaps_only': {'gaps': 0.2},
    'conflicts_only': {'conflicts': 0.2},
    'errors_only': {'errors': 0.2},
}


def inject_errors(dom, tape, rate, seed, strategy, schema):
    C.check_seed(seed)
    if rate <= 0 or not dom.deny_rules:
        return [dict(x) for x in tape], []
    rng = C.rng('errors', dom.name, seed, strategy, rate)
    pool = []
    for S, O, acts in dom.d_index:
        subs, objs = sorted(S), sorted(O)
        for act in sorted(acts):
            good = [o for o in objs if not dom.schema_error(('-', o, act), dom.objects, schema)]
            if len(subs) >= 2 and len(good) >= 2:
                pool.append((subs, good, act))
    if not pool:
        return [dict(x) for x in tape], []
    campaigns = []
    for subs, objs, act in rng.sample(pool, min(2, len(pool))):
        campaigns.append(dict(subjects=rng.sample(subs, min(3, len(subs))),
                              objects=rng.sample(objs, min(3, len(objs))), action=act))
    out = [dict(x) for x in tape]
    rewritten = []
    for b in range(8):
        invalid = [i for i in range(b * 120, (b + 1) * 120) if not out[i]['truth_permit']]
        k = round(rate * len(invalid))
        chosen = sorted(rng.sample(invalid, k)) if k else []
        for j, i in enumerate(chosen):
            camp = campaigns[(b + j) % len(campaigns)]
            s = camp['subjects'][(j + b) % len(camp['subjects'])]
            o = camp['objects'][(j // 2 + b) % len(camp['objects'])]
            perm = (s, o, camp['action'])
            assert perm not in dom.full_semantics and dom.in_deny_true(perm)
            out[i] = dict(index=i, subject=s, object=o, action=camp['action'], truth_permit=False)
            rewritten.append(i)
    return out, rewritten


def entities_in_valid(tape):
    first = {}
    for x in tape:
        b = x['index'] // 120
        if x['truth_permit']:
            for side, e in (('s', x['subject']), ('o', x['object'])):
                first.setdefault((side, e), b)
    return first


def inject_gaps(store, tape, rate, seed, strategy, lag=(1, 2)):
    C.check_seed(seed)
    dom = store.dom
    if rate <= 0:
        return []
    rng = C.rng('gaps', dom.name, seed, strategy, rate)
    first = entities_in_valid(tape)
    pool = sorted(k for k in first if first[k] <= 6)
    n = round(rate * len(pool))
    chosen = sorted(rng.sample(pool, n)) if n else []
    out = []
    for side, e in chosen:
        names = dom.sub_attrs if side == 's' else dom.obj_attrs
        cat = dom.users if side == 's' else dom.objects
        cand = sorted(k for k in names if k in cat[e] and k not in ('uid', 'rid', 'type'))
        if not cand:
            continue
        k = rng.choice(cand)
        until = min(7, first[(side, e)] + rng.choice(lag))
        store.lag(side, e, k, until)
        out.append(dict(side=side, entity=e, attribute=k, recorded_at=until, first_valid_use=first[(side, e)]))
    return out


def inject_conflicts(store, tape, rate, seed, strategy, width=2):
    C.check_seed(seed)
    dom = store.dom
    if rate <= 0:
        return []
    rng = C.rng('conflicts', dom.name, seed, strategy, rate)
    first = entities_in_valid(tape)
    pool = sorted(k for k in first if first[k] <= 6)
    n = round(rate * len(pool))
    chosen = sorted(rng.sample(pool, n)) if n else []
    domains = {}
    for side, cat in (('s', dom.users), ('o', dom.objects)):
        for e, a in cat.items():
            for k, v in a.items():
                if not isinstance(v, frozenset):
                    domains.setdefault((side, k), set()).add(v)
    out = []
    for side, e in chosen:
        names = dom.sub_attrs if side == 's' else dom.obj_attrs
        cat = dom.users if side == 's' else dom.objects
        cand = sorted(k for k in names if k in cat[e] and k not in ('uid', 'rid')
                      and dom.kinds.get((side, k)) == 'scalar' and len(domains[(side, k)]) > 1)
        if not cand:
            continue
        k = rng.choice(cand)
        wrong = rng.choice(sorted(domains[(side, k)] - {cat[e][k]}))
        start = first[(side, e)]
        store.contradict(side, e, k, wrong, start, min(8, start + width))
        out.append(dict(side=side, entity=e, attribute=k, true=cat[e][k], wrong=wrong,
                        window=[start, min(8, start + width)]))
    return out


def apply(dom, store, tape, injection, seed, strategy, schema_for_errors):
    """Apply one scenario's channels (errors on the tape, gaps/conflicts on the store)."""
    tape2, rewritten = inject_errors(dom, tape, injection.get('errors', 0.0), seed, strategy, schema_for_errors)
    gaps = inject_gaps(store, tape2, injection.get('gaps', 0.0), seed, strategy)
    conflicts = inject_conflicts(store, tape2, injection.get('conflicts', 0.0), seed, strategy)
    return tape2, rewritten, gaps, conflicts


def fingerprint(tape, rewritten, gaps, conflicts, store):
    """Bit-level fingerprint of one injection outcome (tape + store versions)."""
    vers = sorted((list(k), [[sorted(v['values'], key=str), v['absent'], v['v0'], v['v1'], v['k0'], v['k1'], v['origin']]
                             for v in vs]) for k, vs in store.versions.items() if k in store.injected)
    return C.H('injection/v1', tape, rewritten, gaps, conflicts, vers)
