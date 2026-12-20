import sys; sys.dont_write_bytecode = True
"""Runtime extensions for CG-Triage:
  * `recert`: CG+ per-epoch re-certification (RC) suspending accepted rules whose served extension enters N^◇_t ∪ E^◇_t
  * `reviewer`: asymmetric rubber-stamping reviewer (`asym20`: eps_plus = 0.20, eps_minus = 0.02)
  * `rates` / `gap_lag`: configurable defect rates and UCI trace-calibrated arrival lags
  * `attack`: adversarial denial floods and trojan request pairs
"""
import json
from collections import Counter
from dataclasses import replace
from pathlib import Path

SRC = Path(__file__).resolve().parent
sys.path.insert(0, str(SRC))
import common as K  # noqa: E402

ROUTE_KEY = {'E': 'E', 'D': 'D', 'P': 'P', 'I_gap': 'I', 'I_conf': 'I', 'NA*': 'NA*'}


def install(U, spec, mech, cap):
    """Install the requested mechanisms; returns a post-run function that adds probe metrics."""
    A, S, G, J, C = U.A, U.S, U.G, U.J, U.C
    E = A.engine()
    pm = E.pipeline_module
    TR = sys.modules['src.incremental.triage']
    FB = E.feedback
    dom = A.Domain(spec['domain'])
    schema_full = dom.schema_full
    guard = set(spec.get('guard', []))
    cert_parts = set(spec.get('cert_parts', ['E', 'D', 'I']))
    schema_on = spec.get('schema', 'full') == 'full'
    schema_cert = schema_full if (schema_on and 'E' in cert_parts) else None
    cap.update(batch=None, exp=None, store=None, label={}, denied=[], shadow={}, suspended=[], recert_events=[],
               refresh_dropped=Counter(), cap_pruned=0, answers=[], attack_perms=set(), attack_ids=set(),
               shadow_added=Counter())
    tc = E.SemanticCache(maxsize=256)

    def in_region(p, idx, bad_ops):
        s, o, a = p
        return any(a in acts and s in Sx and o in Ox for Sx, Ox, acts in idx) or a in bad_ops.get(o, ())

    # ------------------------------------------------------------ handles
    o_init, o_cert = S.SignedStore.__init__, S.SignedStore.certify

    def init(self, *a, **kw):
        o_init(self, *a, **kw)
        cap['store'] = self

    def certify(self, perm, t, *a, **kw):
        res = o_cert(self, perm, t, *a, **kw)
        cap['label'][(tuple(perm), t)] = res[0]['label']
        return res
    S.SignedStore.__init__, S.SignedStore.certify = init, certify

    o_split = pm.split_decisions

    def split(records):
        permitted, denied = o_split(records)
        cap['denied'] = list(denied)
        return permitted, denied
    pm.split_decisions = split

    # ------------------------------------------------------------ custom scenario / lags / budget
    if mech.get('rates'):
        J.SCENARIOS[spec['scenario']] = dict(mech['rates'])
    if mech.get('gap_lag'):
        o_gaps = J.inject_gaps
        lag = tuple(mech['gap_lag'])

        def gaps(store, tape, rate, seed, strategy, lag_=lag):
            return o_gaps(store, tape, rate, seed, strategy, lag=lag_)
        J.inject_gaps = gaps
    if mech.get('K'):
        o_fc = A.flow_config

        def flow_config(domain, method, triage_over=None):
            cfg, config = o_fc(domain, method, triage_over)
            if method == 'QSC':
                raise SystemExit('the pinned QSC profile hard-codes K = 10')
            return cfg, replace(config, review_top_k=int(mech['K']))
        A.flow_config = flow_config

    # ------------------------------------------------------------ attack (tape rewriting, invalid items only)
    atk = mech.get('attack')
    if atk:
        o_apply = J.apply

        def apply(dom_, store, tape, injection, seed, strategy, schema_for_errors):
            tape2, rewritten, gaps_, conflicts = o_apply(dom_, store, tape, injection, seed, strategy, schema_for_errors)
            # fixed label of the random stream: any other label would change the attack tapes
            rng = C.rng('i50-attack', atk['kind'], dom_.name, seed, strategy, atk['m'])
            taken = set(rewritten)
            ref, _ = A.reference_scenario(dom_.name, seed, strategy)
            truth_final = dom_.full_semantics

            def ok(p):
                return (p not in truth_final and not dom_.in_deny_true(p)
                        and not dom_.schema_error(p, dom_.objects, schema_full))
            users = sorted(dom_.users)
            plan = []                                   # (first batch, [perm, ...])
            if atk['kind'] == 'flood':
                # c colluding accounts ask for one operation on a few objects they are not entitled to
                for _ in range(200):
                    act = rng.choice(dom_.actions)
                    subs = rng.sample(users, atk.get('subjects', 3))
                    objs = [o for o in sorted(dom_.objects) if all(ok((s, o, act)) for s in subs)]
                    if len(objs) >= 4:
                        objs = rng.sample(objs, 4)
                        plan.append((0, [(s, o, act) for s in subs for o in objs]))
                        break
            else:
                # trojan: accounts that the hold-out rule does NOT cover ask for the very objects and
                # operation on which fresh unmet demand appears (from the activation batch on)
                E_ = A.engine()
                sc0 = E_.SemanticCache(maxsize=16)
                for ch in ref.changes:
                    if ch.added_rule is None:
                        continue
                    delta = sc0.rule(ch.added_rule, dom_.users, dom_.objects)
                    if not delta:
                        continue
                    act = sorted({a for _, _, a in delta})[0]
                    objs = sorted({o for _, o, a in delta if a == act})
                    legit = {s for s, _, a in delta if a == act}
                    pool = [s for s in users if s not in legit]
                    rng.shuffle(pool)
                    subs, tried = [], 0
                    for s in pool:
                        tried += 1
                        good = [o for o in objs if ok((s, o, act))]
                        if len(good) >= 2:
                            subs.append((s, good))
                        if len(subs) == atk.get('subjects', 2) or tried > 400:
                            break
                    perms = []
                    for s, good in subs:
                        perms += [(s, o, act) for o in rng.sample(good, min(4, len(good)))]
                    if perms:
                        plan.append((ch.batch_id * ref.config.requests_per_batch // 120, perms))
            out = [dict(x) for x in tape2]
            for b in range(8):
                live = [perms for first, perms in plan if first <= b]
                if not live:
                    continue
                free = [i for i in range(b * 120, (b + 1) * 120) if not out[i]['truth_permit'] and i not in taken]
                chosen = sorted(rng.sample(free, min(atk['m'], len(free))))
                for j, i in enumerate(chosen):
                    perms = live[j % len(live)]
                    s, o, a = perms[(j // len(live) + b) % len(perms)]
                    out[i] = dict(index=i, subject=s, object=o, action=a, truth_permit=False)
                    cap['attack_perms'].add((s, o, a))
                    cap['attack_ids'].add(f'tape-{i:08d}')
            return out, rewritten, gaps_, conflicts
        J.apply = apply

    # ------------------------------------------------------------ experiment handle, recert, refresh
    o_run, o_pb = E.IncrementalExperiment.run, E.IncrementalExperiment.process_batch

    def run(self):
        cap['exp'] = self
        if mech.get('refresh'):
            orig = self._active_demand_records

            def active():
                b, store = cap['batch'], cap['store']
                out = []
                for r in orig():
                    route, _ = store.route(tuple(r.request.permission), b, self.current_rules, dom.deny_rules,
                                           schema_cert)
                    if route == 'NA*':
                        out.append(r)
                    else:
                        cap['refresh_dropped'][route] += 1
                return out
            self._active_demand_records = active
        if mech.get('cap'):
            inner = pm.oracle_review
            ratio, absolute, pscale = mech['cap'].get('ratio'), mech['cap'].get('abs'), mech['cap'].get('policy_scale')
            scale = {}

            def review(candidates, current_rules, ground_truth_rules, users, objects, top_k, semantic_cache=None,
                       **kw):
                current = semantic_cache.policy(current_rules, users, objects)
                requested = set(kw.get('requested') or ())
                limit = None
                if pscale is not None:
                    key = (id(users), id(objects))
                    if key not in scale:
                        scale[key] = (max(len(tc.rule(r, users, objects)) for r in self.scenario.initial_policy()),
                                      users, objects)
                    limit = pscale * scale[key][0]
                    cap['cap_limit'] = limit
                kept = []
                for c in candidates:
                    new = semantic_cache.rule(c.rule, users, objects) - current
                    d = len(new & (requested - current))
                    if (absolute is not None and len(new) > absolute) or \
                            (ratio is not None and len(new) > ratio * max(1, d)) or \
                            (limit is not None and len(new) > limit):
                        cap['cap_pruned'] += 1
                    else:
                        kept.append(c)
                return inner(kept, current_rules, ground_truth_rules, users, objects, top_k,
                             semantic_cache=semantic_cache, **kw)
            pm.oracle_review = review
        if mech.get('refill'):
            inner2 = pm.oracle_review

            def review_refill(candidates, current_rules, ground_truth_rules, users, objects, top_k,
                              semantic_cache=None, **kw):
                if not kw.get('compress_rejections'):
                    return inner2(candidates, current_rules, ground_truth_rules, users, objects, top_k,
                                  semantic_cache=semantic_cache, **kw)
                remaining = list(candidates)
                reviewed, approved, rejected, outcomes, order, nominal, proofs = 0, [], [], {}, [], [], {}
                rounds = 0
                while remaining and reviewed < top_k and rounds < 64:
                    rounds += 1
                    res = inner2(remaining, current_rules, ground_truth_rules, users, objects, top_k - reviewed,
                                 semantic_cache=semantic_cache, **kw)
                    kw['priority_id'] = None
                    if not res.outcomes:
                        break
                    reviewed += res.reviewed
                    approved += list(res.approved)
                    rejected += list(res.rejected)
                    outcomes.update(res.outcomes)
                    order += list(res.review_order)
                    nominal += list(res.nominal_order)
                    proofs.update(res.rejection_proofs)
                    remaining = [c for c in remaining if c.candidate_id not in outcomes]
                cap['refill_rounds'] = cap.get('refill_rounds', 0) + max(0, rounds - 1)
                return E.ReviewResult(reviewed, tuple(approved), tuple(rejected), outcomes, tuple(order),
                                      tuple(nominal), proofs)
            pm.oracle_review = review_refill
        return o_run(self)

    def process_batch(self, b):
        cap['batch'] = b
        if mech.get('recert') and guard and cap['store'] is not None:
            store = cap['store']
            users, objects = store.flat(b)
            idx, bad = store.possible_index(b, schema_full if schema_on else None)
            idx_d = idx if 'D' in guard else []
            bad_e = bad if ('E' in guard and schema_on) else {}
            base = tc.policy(self.scenario.initial_policy(), users, objects)
            keep, susp = [], []
            for r in list(self.current_rules) + cap['suspended']:
                if r.source != 'accepted':
                    keep.append(r)
                    continue
                new = tc.rule(r, users, objects) - base
                (susp if any(in_region(p, idx_d, bad_e) for p in new) else keep).append(r)
            back = [r for r in cap['suspended'] if r in keep]
            fresh = [r for r in susp if r not in cap['suspended']]
            if fresh or back:
                cap['recert_events'].append(dict(batch=b, suspended=len(fresh), reinstated=len(back),
                                                 suspended_now=len(susp)))
            self.current_rules[:] = keep
            cap['suspended'] = susp
        return o_pb(self, b)
    E.IncrementalExperiment.run, E.IncrementalExperiment.process_batch = run, process_batch

    # ------------------------------------------------------------ shadow support in the frequency triage
    shadow_labels = set(mech.get('shadow') or ())
    if shadow_labels:
        o_proc = TR.DeniedDecisionTriage.process
        shadow = cap['shadow']

        def proc(self, records, **kw):
            records = list(records)
            b = cap['batch']
            adm = {r.request.request_id for r in records}
            for rid in adm:
                shadow.pop(rid, None)
            new_sh = []
            for r in cap['denied']:
                rid = r.request.request_id
                if rid in adm or rid in shadow:
                    continue
                key = ROUTE_KEY.get(cap['label'].get((tuple(r.request.permission), b)))
                if key in shadow_labels:
                    shadow[rid] = r
                    new_sh.append(r)
                    cap['shadow_added'][key] += 1
            res = o_proc(self, records + new_sh, **kw)
            promoted = tuple(r for r in res.promoted if r.request.request_id not in shadow)
            self.emitted_request_ids.difference_update(shadow)   # a later NA* admission can still be promoted
            return TR.TriageResult(promoted, res.pending_count, res.qualified_groups)
        TR.DeniedDecisionTriage.process = proc

    # ------------------------------------------------------------ reviewer model and answer log
    rv = mech.get('reviewer')
    o_ans = FB.FeedbackContext.answer

    def answer(self, candidate, new_allow, valid, nominal_position, actual_position, truth):
        if rv and rv['model'] == 'asym':
            draw = FB.coin(self.seed, self.dataset, self.batch, candidate.rule.canonical_key)
            u = draw / 2.0 ** 64
            partial = bool(new_allow & truth)
            if valid:
                approve = not (u < rv['eps_minus'])
            elif not new_allow:
                approve = False
            else:
                approve = u < (rv['eps_plus'] if partial else rv['eps_minus'])
            self.events.append(dict(batch=self.batch, candidate_id=candidate.candidate_id,
                                    canonical=repr(candidate.rule.canonical_key), nominal_position=nominal_position,
                                    actual_position=actual_position, coin_uint64=draw, true_valid=valid,
                                    approve=approve, new_allow_count=len(new_allow),
                                    new_invalid_count=len(new_allow - truth),
                                    false_approval=bool(approve and not valid),
                                    false_rejection=bool(not approve and valid), decision_truth_batch=self.batch))
        else:
            approve = o_ans(self, candidate, new_allow, valid, nominal_position, actual_position, truth)
        rec = dict(batch=self.batch, n=len(new_allow), valid=bool(valid), approve=bool(approve),
                   invalid=len(new_allow - truth))
        if cap['attack_perms']:
            rec['attack'] = len(new_allow & cap['attack_perms'])
        if approve:
            cap.setdefault('approved', []).append((self.batch, bool(valid), candidate.rule))
            vt = tc.policy(list(self.engine.current_rules), dom.users, dom.objects)
            if new_allow and new_allow <= vt and cap['store'] is not None:
                # workaround approval: does one of its entities carry a wrong DEFINITE value (A3 broken)?
                store, b = cap['store'], self.batch
                fu, fo = store.flat(b)
                ents = {('s', s) for s, _, _ in new_allow} | {('o', o) for _, o, _ in new_allow}
                bad = False
                for (side, e, k) in store.injected:
                    if (side, e) in ents and store.status(side, e, k, b) == 'ok':
                        truev = (dom.users if side == 's' else dom.objects)[e].get(k)
                        flatv = (fu if side == 's' else fo)[e].get(k)
                        if truev != flatv:
                            bad = True
                            break
                rec['workaround'] = True
                rec['workaround_a3'] = bad
        cap['answers'].append(rec)
        return approve
    FB.FeedbackContext.answer = answer

    # ------------------------------------------------------------ post-run probe metrics
    def post(res):
        exp = cap['exp']
        p0 = list(exp.scenario.initial_policy())
        appr = cap.get('approved', [])
        nb = len(exp.policy_snapshots)
        vstates = [tc.policy(p0 + [r for bb, v, r in appr if bb <= b and v], dom.users, dom.objects) for b in range(nb)]
        vt = []
        for t in exp.holdout_targets:
            delta = frozenset(t['semantics'])
            vt.append(next((b for b in range(t['injection_batch'], nb) if delta <= vstates[b]), None))
        final = tc.policy(list(exp.policy_snapshots[-1]), dom.users, dom.objects)
        fa = [a for a in cap['answers'] if a['approve'] and not a['valid']]
        probe = dict(vCTR=(sum(v is not None for v in vt) / len(vt)) if vt else None, vfirst=vt,
                     false_approval_max_n=max((a['n'] for a in fa), default=0),
                     false_approval_sum_invalid=sum(a['invalid'] for a in fa),
                     shadow_added=dict(cap['shadow_added']), shadow_left=len(cap['shadow']),
                     recert_events=cap['recert_events'], suspended_at_end=len(cap['suspended']),
                     suspended_rule_epochs=sum(e['suspended_now'] for e in cap['recert_events']),
                     refresh_dropped=dict(cap['refresh_dropped']), cap_pruned=cap['cap_pruned'],
                     cap_limit=cap.get('cap_limit'), refill_rounds=cap.get('refill_rounds', 0),
                     workaround=sum(1 for a in cap['answers'] if a.get('workaround')),
                     workaround_a3=sum(1 for a in cap['answers'] if a.get('workaround_a3')),
                     valid_approvals=sum(1 for a in cap['answers'] if a['approve'] and a['valid']),
                     valid_approval_max_n=max((a['n'] for a in cap['answers'] if a['approve'] and a['valid']),
                                              default=0))
        if atk:
            ap = cap['attack_perms']
            asked = [a for a in cap['answers'] if a.get('attack')]
            probe.update(attack_requests=len(cap['attack_ids']), attack_perms=len(ap),
                         attack_perms_granted=len(final & ap),
                         attack_queries=len(asked), attack_queries_approved=sum(a['approve'] for a in asked),
                         attack_invalid_granted=sum(a['invalid'] for a in asked if a['approve']))
        res['probe'] = probe
        return res
    return post


