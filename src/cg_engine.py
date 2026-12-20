import sys; sys.dont_write_bytecode = True
"""CG-Triage engine (Core Wrapper): certificate-guided triage plugged into QSC / M0 / S0.

  C1  verified certificate routing: every PEP-denied request of batch t gets a cut certificate
      on the epoch root Omega_t and must pass verify_cert(q, cert, Omega_t) before routing
        E -> DROP_SCHEMA, D -> BLOCK_DENY, I_conf -> QUARANTINE_CONFLICT, I_gap -> BUFFER_DEFER,
        NA* -> ADMIT_TO_DEMAND, P (Horn-healed data denial) -> resolved, not mined
      held records (I_gap / I_conf) are replayed on Omega_t at the start of every epoch:
        P -> resolved with 0 reviewer queries, NA* -> admitted late, D/E -> dropped, I -> held
      the outstanding demand D_t is evaluated on the epoch catalogue
  C2  certified guard: a candidate is pruned before review when NewAllow(c) meets the
      possibly-denied region N^<>_t (some deny rule ranks D or I on the store) or a possible
      schema error of the contract E
  C3u demand-unlocked cross-batch rejection memory: a rejection certificate
      (c0, R0, b0) survives its batch; it is retired at b > b0 when outstanding demand that did
      not exist at b0 falls into its residual R0 \\ Sem(P_b)
      optional: `reverify` = {'mode': 'streak', 'tau': k} | {'mode': 'slack'}
  C4  zero-demand abstention: no query for a candidate with d = |NewAllow(c) & D_b| = 0

Only the review function, the triage admission and the outstanding-demand evaluation are
substituted, in this process; the pinned engine files are never edited.
"""
import json
import os
import subprocess
import time
from collections import Counter
from dataclasses import replace
from pathlib import Path

SRC = Path(__file__).resolve().parent
sys.path.insert(0, str(SRC))
import common as C  # noqa: E402
import qsc_adapter as A  # noqa: E402
import bitemporal_store as S  # noqa: E402
import injection as J  # noqa: E402

ENGINE_FILES = ('common.py', 'qsc_adapter.py', 'bitemporal_store.py', 'injection.py', 'cg_engine.py')


def code_digest():
    return C.H('engine-code/v1', [[f, C.sha256_file(SRC / f)] for f in ENGINE_FILES])


# --------------------------------------------------------------------------- arms
ARMS = {
    'B': dict(),
    'CG-L1': dict(triage='cert', cert_parts=['E', 'D', 'I']),
    'CG-full': dict(triage='cert', cert_parts=['E', 'D', 'I'], guard=['D', 'E'], memory='persist_unlock', abstain=True),
    'CG-full-minus-C1': dict(guard=['D', 'E'], memory='persist_unlock', abstain=True),
    'CG-full-minus-C2': dict(triage='cert', cert_parts=['E', 'D', 'I'], memory='persist_unlock', abstain=True),
    'CG-full-minus-C3': dict(triage='cert', cert_parts=['E', 'D', 'I'], guard=['D', 'E'], abstain=True),
    'CG-full-minus-C4': dict(triage='cert', cert_parts=['E', 'D', 'I'], guard=['D', 'E'], memory='persist_unlock', abstain=False),
    'L1-oracle': dict(triage='oracle'),
    'CG-full-noE': dict(triage='cert', cert_parts=['D', 'I'], guard=['D'], memory='persist_unlock', abstain=True,
                        schema='off'),
    'CG-full-noI': dict(triage='cert', cert_parts=['E', 'D'], guard=['D', 'E'], memory='persist_unlock', abstain=True),
    'CG-full-relax': dict(triage='cert', cert_parts=['E', 'D', 'I'], guard=['D', 'E'], memory='persist_unlock',
                          abstain=True, triage_cfg={'min_support': 2, 'min_batches': 1}),
}


def make_spec(domain, seed, strategy, method, arm, scenario='clean', feedback='clean', **extra):
    C.check_seed(seed)
    spec = dict(domain=domain, seed=seed, strategy=strategy, method=method, arm=arm, scenario=scenario,
                feedback=feedback, **ARMS[arm])
    spec.update(extra)
    return spec


# --------------------------------------------------------------------------- one cell
class EpochReplay:
    @staticmethod
    def make(ref, tape, store):
        E = A.engine()

        class _Scenario(E.ReplayScenario):
            def generate_batch(self, batch_id, current_rules, policy_version, semantic_cache=None):
                self.users, self.objects = store.flat(batch_id)
                return super().generate_batch(batch_id, current_rules, policy_version, semantic_cache)
        sc = _Scenario(ref, tape, 120)
        sc.users, sc.objects = ref.users, ref.objects
        return sc


def run_cell(spec):
    E = A.engine()
    t_start = time.perf_counter()
    dom_name, seed, strategy, method = spec['domain'], C.check_seed(spec['seed']), spec['strategy'], spec['method']
    feedback_scenario = spec.get('feedback', 'clean')
    triage_mode = spec.get('triage', 'native')               # native | oracle | cert
    cert_parts = set(spec.get('cert_parts', ['E', 'D', 'I']))
    guard = set(spec.get('guard', []))                       # {'D'}, {'D','E'}
    memory = spec.get('memory', 'batch')                     # batch | persist_unlock
    reverify = spec.get('reverify')                          # None | {'mode': 'streak', 'tau': k} | {'mode': 'slack'}
    abstain = bool(spec.get('abstain', False))
    injection = J.SCENARIOS[spec.get('scenario', 'clean')]
    ref, tape0 = A.reference_scenario(dom_name, seed, strategy)
    dom = A.Domain(dom_name, ref.users, ref.objects)
    schema = dom.schema_full if spec.get('schema', 'full') == 'full' else None
    if 'E' not in cert_parts:
        schema_cert = None
    else:
        schema_cert = schema
    program = S.HornProgram(dom)
    store = S.SignedStore(dom, program)
    tape, rewritten, gaps, conflicts = J.apply(dom, store, tape0, injection, seed, strategy, dom.schema_full)
    scenario = EpochReplay.make(ref, tape, store) if (gaps or conflicts) else E.ReplayScenario(ref, tape, 120)
    true_users, true_objects = dom.users, dom.objects
    assert scenario.users is ref.users
    cfg, config = A.flow_config(dom_name, method, spec.get('triage_cfg'))
    pm = E.pipeline_module
    st = dict(batch=0, buffer=[], routes=Counter(), route_truth=Counter(), resolved_free=0, late_admitted=0,
              replay=Counter(), queries=[], memory=None, unlock_events=0, promoted_ids=set(), denied_ids=set(),
              denied_invalid_ids=set(), triage_input=0, guard_pruned=0, abstained=0, cert_demand={},
              req_class={}, route_inj=Counter(), workaround_approvals=0, target_approvals=0,
              verify_pass=0, verify_reject=0, verify_reasons=Counter(), cert_bytes=0, cert_pages=0,
              cert_meta=0, publish=[], guard_region_approvals=0, healed_P=0, healed_P_truth=Counter(),
              reverify_queries=0, reverify_approved=0, reverify_valid=0, blocked=Counter(), xblocks=0,
              rv_state={}, verify_seconds=0.0, certify_seconds=0.0, approved_outside_policy_vocab=0)
    truth_cache = E.SemanticCache(maxsize=4096)
    if memory != 'batch':
        st['memory'] = E.RejectionMemory()
    all_rejections = []

    def truth_at(b):
        return truth_cache.policy(scenario.ground_truth_rules(b), true_users, true_objects)
    ctx_holder = {}

    class Experiment(E.IncrementalExperiment):
        def process_batch(self, b):
            st['batch'] = b
            ctx_holder['ctx'].begin(b)
            return super().process_batch(b)

        def _active_demand_records(self):
            # Eq. (1) of the QSC paper on the epoch catalogue (identical to the pinned code when
            # the catalogue is static; required once records can be stale).
            users, objects = self.scenario.users, self.scenario.objects
            out = []
            for record in self.promoted_records.values():
                s, o, a = record.request.permission
                d, _ = E.evaluate_policy(self.current_rules, users[s], objects[o], a)
                if d is E.Decision.DENY:
                    out.append(record)
            return out

    exp = Experiment(scenario, config)
    context = E.feedback.FeedbackContext(exp, dom_name, seed, feedback_scenario)
    ctx_holder['ctx'] = context
    native_triage = exp.triage

    def true_unmet(perm, b):
        s, o, a = perm
        if perm not in truth_at(b):
            return False
        d, _ = E.evaluate_policy(exp.current_rules, true_users[s], true_objects[o], a)
        return d is E.Decision.DENY

    rewritten_ids = {f'tape-{i:08d}' for i in rewritten}
    inj_keys = sorted(store.injected)

    def inj_class(rec, b):
        if rec.request.request_id in rewritten_ids:
            return 'probe'
        s, o, _ = rec.request.permission
        kinds = set()
        for side, e, k in inj_keys:
            if (side == 's' and e == s) or (side == 'o' and e == o):
                stt = store.status(side, e, k, b)
                if stt != 'ok':
                    kinds.add(stt)
        return 'conflict' if 'conflict' in kinds else ('gap' if 'gap' in kinds else 'none')

    def admit_record(rec):
        users, objects = scenario.users, scenario.objects
        s, o, _ = rec.request.permission
        req = replace(rec.request, subject_attributes=dict(users[s]), object_attributes=dict(objects[o]))
        return replace(rec, request=req)

    def certified_route(perm, b, pub):
        """C1: certificate on Omega_t + independent verification; returns the routing label."""
        t0 = time.perf_counter()
        cert, omega, _ = store.certify(perm, b, exp.current_rules, dom.deny_rules, schema_cert, pub=pub)
        t1 = time.perf_counter()
        ok, why, label = S.verify_cert(perm, cert, pub['omega'])
        st['certify_seconds'] += t1 - t0
        st['verify_seconds'] += time.perf_counter() - t1
        st['cert_pages'] += len(cert['pages'])
        st['cert_meta'] += len(cert['meta'])
        if ok:
            st['verify_pass'] += 1
            return label
        st['verify_reject'] += 1
        st['verify_reasons'][why] += 1
        return 'I_gap'                    # fail safe: an unverifiable certificate never admits nor drops

    class TriageProxy:
        def __init__(self, inner):
            self.inner = inner

        def __getattr__(self, name):
            return getattr(self.inner, name)

        def process(self, denied, **kw):
            b = state_batch = st['batch']
            denied = list(denied)
            for r in denied:
                st['denied_ids'].add(r.request.request_id)
                if r.ground_truth_label is E.GroundTruthLabel.CORRECT_DENY:
                    st['denied_invalid_ids'].add(r.request.request_id)
                cls = inj_class(r, b)
                truth = 'unmet' if true_unmet(r.request.permission, b) else (
                    'stale' if r.ground_truth_label is E.GroundTruthLabel.UNMET_DEMAND else 'invalid')
                st['req_class'][r.request.request_id] = (cls, truth)
            if triage_mode == 'native':
                admitted = denied
            elif triage_mode == 'oracle':
                admitted = [r for r in denied if true_unmet(r.request.permission, b)]
            else:
                admitted = []
                pub = store.publish(b, exp.current_rules, schema_cert)
                st['publish'].append(dict(epoch=b, omega=pub['omega'], facts=pub['roots']['facts'][0],
                                          meta=pub['roots']['meta'][0], permit_rules=len(exp.current_rules)))
                keep = []
                for rec in st['buffer']:
                    route = certified_route(rec.request.permission, b, pub)
                    truth = st['req_class'][rec.request.request_id][1]
                    st['replay'][(route, truth)] += 1
                    if route == 'P':
                        st['resolved_free'] += 1
                    elif route == 'NA*':
                        admitted.append(admit_record(rec))
                        st['late_admitted'] += 1
                    elif route in ('D', 'E'):
                        pass
                    else:
                        keep.append(rec)
                st['buffer'] = keep
                for rec in denied:
                    route = certified_route(rec.request.permission, b, pub)
                    if route in ('I_gap', 'I_conf') and 'I' not in cert_parts:
                        route = 'NA*'
                    cls, truth = st['req_class'][rec.request.request_id]
                    st['routes'][route] += 1
                    st['route_truth'][(route, truth)] += 1
                    st['route_inj'][(route, cls, truth)] += 1
                    if route == 'NA*':
                        admitted.append(rec)
                    elif route in ('I_gap', 'I_conf'):
                        if spec.get('buffer', True):
                            st['buffer'].append(rec)
                    elif route == 'P':
                        st['healed_P'] += 1
                        st['healed_P_truth'][truth] += 1
            del state_batch
            st['triage_input'] += len(admitted)
            res = self.inner.process(admitted, **kw)
            for r in res.promoted:
                st['promoted_ids'].add(r.request.request_id)
            return res

    exp.triage = TriageProxy(native_triage)

    def in_region(p, idx, bad_ops):
        s, o, a = p
        if any(a in acts and s in Sx and o in Ox for Sx, Ox, acts in idx):
            return True
        return a in bad_ops.get(o, ())

    def probe_review(candidates, current_rules, ground_truth_rules, users, objects, top_k,
                     semantic_cache=None, *, budget_aware=False, requested=None, max_expansion_risk=1.0,
                     rerank=None, efficient=False, priority_id=None, oracle_cache=None,
                     select_candidate=None, selector_uses_public_counts=False, compress_rejections=False):
        b = st['batch']
        ground_truth = truth_at(b)
        current = semantic_cache.policy(current_rules, users, objects)
        requested = set(requested or ())
        false_demand = {p for p in requested if p not in ground_truth}
        cands = list(candidates)
        g_idx, g_bad = store.possible_index(b, schema)
        g_idx_d, g_bad_e = (g_idx if 'D' in guard else []), (g_bad if 'E' in guard and schema is not None else {})
        if guard:
            kept = []
            for c in cands:
                new = semantic_cache.rule(c.rule, users, objects) - current
                if any(in_region(p, g_idx_d, g_bad_e) for p in new):
                    st['guard_pruned'] += 1
                else:
                    kept.append(c)
            cands = kept
        mem = (st['memory'] if st['memory'] is not None else E.RejectionMemory()) if compress_rejections else None
        if mem is not None and memory == 'persist_unlock':
            outstanding_now = requested - current
            kept = []
            for cert in mem.certificates:
                before = st['cert_demand'].get(cert[0], frozenset())
                if cert[2] != ('b', b) and (cert[1] - current) & (outstanding_now - before):
                    st['unlock_events'] += 1
                else:
                    kept.append(cert)
            mem.certificates = kept
        nominal_order, rejection_proofs = [], {}
        approved, rejected, outcomes, review_order = [], [], {}, []
        reviewed = 0
        pool = list(cands if budget_aware else cands[:top_k])
        revision = 0
        counts = {}
        public_counts = {}
        blocked_now = []

        def ask(cand, nominal_position, reverification=None):
            nonlocal reviewed, revision, current
            cover = semantic_cache.rule(cand.rule, users, objects)
            reviewed += 1
            review_order.append(cand.candidate_id)
            new_allow = cover - current
            valid = bool(new_allow and new_allow <= ground_truth)
            xb = next((rb for rid, R, rb in all_rejections if rb < b and (R - current) and (R - current) <= new_allow), None)
            approve = context.answer(cand, new_allow, valid, nominal_position, reviewed, ground_truth)
            dem = requested - current
            d_all = new_allow & dem
            st['queries'].append(dict(
                batch=b, candidate=cand.candidate_id, n=len(new_allow), d=len(d_all),
                d_false=len(d_all & false_demand), d_true=len(d_all - false_demand), valid=valid,
                approved=bool(approve), deny_hit=sum(1 for p in new_allow if dom.in_deny_true(p)),
                schema_hit=sum(1 for p in new_allow if dom.schema_error(p, objects, dom.schema_full)),
                invalid=len(new_allow - ground_truth), xbatch_from=xb, reverify=reverification is not None))
            if reverification is not None:
                st['reverify_queries'] += 1
                st['reverify_valid'] += bool(valid)
            if approve:
                valid_time_cur = truth_cache.policy(current_rules, true_users, true_objects)
                if new_allow <= valid_time_cur:
                    st['workaround_approvals'] += 1
                if any(new_allow & t['semantics'] for t in exp.holdout_targets):
                    st['target_approvals'] += 1
                if any(in_region(p, g_idx, g_bad) for p in new_allow):
                    st['guard_region_approvals'] += 1
                r = cand.rule
                used_s = {n for n, _ in r.subject_conditions} | {c.u_attr for c in r.constraints}
                used_o = {n for n, _ in r.object_conditions} | {c.r_attr for c in r.constraints}
                if (used_s - dom.sub_attrs - {'uid'}) or (used_o - dom.obj_attrs - {'rid'}):
                    st['approved_outside_policy_vocab'] += 1
                accepted = E.PolicyRule(rule_id=f'accepted:{cand.candidate_id}',
                                        subject_conditions=cand.rule.subject_conditions,
                                        object_conditions=cand.rule.object_conditions,
                                        actions=cand.rule.actions, constraints=cand.rule.constraints,
                                        source='accepted')
                current_rules.append(accepted)
                current |= new_allow
                revision += 1
                approved.append(cand)
                outcomes[cand.candidate_id] = 'approved'
                if reverification is not None:
                    st['reverify_approved'] += 1
                    mem.certificates = [c for c in mem.certificates if c[0] != reverification]
            else:
                rejected.append(cand)
                outcomes[cand.candidate_id] = 'over_granting' if new_allow else 'redundant_rejected'
                if new_allow:
                    all_rejections.append((cand.candidate_id, frozenset(new_allow), b))
                if mem is not None and new_allow:
                    mem.certificates.append((cand.candidate_id, frozenset(new_allow), ('b', b)))
                    st['cert_demand'][cand.candidate_id] = frozenset(requested - current)
                    if reverification is not None:
                        st['cert_demand'][reverification] = frozenset(requested - current)
            return approve

        while pool and (len(nominal_order) if compress_rejections else reviewed) < top_k:
            nominal_position = len(nominal_order) + 1 if compress_rejections else reviewed + 1
            if budget_aware:
                refreshed, public_counts = [], {}
                outstanding = requested - current
                for c in pool:
                    key = (c.candidate_id, revision)
                    if efficient and key in counts:
                        n, d = counts[key]
                    else:
                        cover = semantic_cache.rule(c.rule, users, objects)
                        if efficient:
                            n = len(cover) - len(cover & current)
                            d = len(cover & outstanding)
                            counts[key] = (n, d)
                        else:
                            new = cover - current
                            n, d = len(new), len(new & outstanding)
                    if not n:
                        outcomes[c.candidate_id] = 'redundant_skipped'
                        continue
                    c.demand_coverage = d / max(1, len(outstanding))
                    c.expansion_risk = (n - d) / n
                    c.reliability = 1.0 - c.expansion_risk
                    c.new_allow_count = n
                    if c.expansion_risk > max_expansion_risk:
                        outcomes[c.candidate_id] = 'risk_filtered'
                        continue
                    if abstain and d == 0:
                        outcomes[c.candidate_id] = 'abstained'
                        st['abstained'] += 1
                        continue
                    refreshed.append(c)
                    public_counts[c.candidate_id] = (n, d)
                pool = list(rerank(refreshed) if rerank and refreshed else refreshed)
                if not pool:
                    break
            if select_candidate is not None:
                ident = (select_candidate(pool, len(nominal_order) if compress_rejections else reviewed, public_counts)
                         if selector_uses_public_counts else
                         select_candidate(pool, len(nominal_order) if compress_rejections else reviewed))
                idx = next((i for i, c in enumerate(pool) if c.candidate_id == ident), None)
                if idx is None:
                    raise ValueError('review selector returned an ineligible candidate')
                cand = pool.pop(idx)
            elif priority_id is not None:
                idx = next((i for i, c in enumerate(pool) if c.candidate_id == priority_id), None)
                cand = pool.pop(idx) if idx is not None else pool.pop(0)
                priority_id = None
            else:
                cand = pool.pop(0)
            if not budget_aware:
                if cand.expansion_risk > max_expansion_risk:
                    outcomes[cand.candidate_id] = 'risk_filtered'
                    continue
                if abstain:
                    cov = semantic_cache.rule(cand.rule, users, objects)
                    if not (cov - current) & (requested - current):
                        outcomes[cand.candidate_id] = 'abstained'
                        st['abstained'] += 1
                        continue
            cover = semantic_cache.rule(cand.rule, users, objects)
            reverification = None
            if mem is not None:
                nominal_order.append(cand.candidate_id)
                witness = mem.witness(cover, current)
                if witness is not None:
                    wid = witness['rejected_candidate_id']
                    new_c = cover - current
                    wcert = next(c for c in mem.certificates if (c[1] - current) and (c[1] - current) <= new_c)
                    assert wcert[0] == wid
                    d_c = public_counts.get(cand.candidate_id, (0, 0))[1]
                    if wcert[2] != ('b', b) and d_c > 0:
                        st['xblocks'] += 1
                        rv = st['rv_state'].setdefault(wid, dict(last=None, streak=0, done=False))
                        if rv['last'] != b:
                            rv['streak'] = rv['streak'] + 1 if rv['last'] == b - 1 else 1
                            rv['last'] = b
                        if reverify and not rv['done']:
                            if reverify['mode'] == 'streak' and rv['streak'] >= reverify['tau']:
                                rv['done'] = True
                                reverification = wid
                            elif reverify['mode'] == 'slack':
                                blocked_now.append((cand, wid, nominal_position))
                    if reverification is None:
                        context.inferred(cand, cover - current, witness, nominal_position, reviewed, ground_truth)
                        outcomes[cand.candidate_id] = 'rejection_implied'
                        rejection_proofs[cand.candidate_id] = dict(witness, nominal_position=len(nominal_order),
                                                                   after_feedback=reviewed)
                        continue
            ask(cand, nominal_position, reverification)
        if reverify and reverify['mode'] == 'slack' and reviewed < top_k and blocked_now:
            # one leftover slot: re-ask the highest-Q candidate blocked by a cross-batch certificate
            for cand, wid, npos in blocked_now:
                rv = st['rv_state'][wid]
                still = any(c[0] == wid for c in mem.certificates)
                if rv['done'] or not still:
                    continue
                cover = semantic_cache.rule(cand.rule, users, objects)
                if not (cover - current):
                    continue
                rv['done'] = True
                outcomes.pop(cand.candidate_id, None)
                rejection_proofs.pop(cand.candidate_id, None)
                context.inferences[:] = [x for x in context.inferences
                                         if not (x['batch'] == b and x['candidate_id'] == cand.candidate_id)]
                ask(cand, npos, wid)
                break
        return E.ReviewResult(reviewed, tuple(approved), tuple(rejected), outcomes, tuple(review_order),
                              tuple(nominal_order), rejection_proofs)

    original = pm.oracle_review
    pm.oracle_review = probe_review
    try:
        wall = time.perf_counter()
        result = exp.run()
        wall = time.perf_counter() - wall
    finally:
        pm.oracle_review = original
    assert not result.summary['enumeration_truncated']
    metrics = evaluate(dom, store, scenario, exp, result, truth_at, st, context, tape)
    metrics.update(engine_wall_seconds=wall, cell_seconds=time.perf_counter() - t_start,
                   request_sha256=E.tape_hash(tape), tape_rewritten=len(rewritten),
                   gaps_injected=len(gaps), conflicts_injected=len(conflicts),
                   injection_fingerprint=J.fingerprint(tape, rewritten, gaps, conflicts, store),
                   horn_clauses=len(program.clauses))
    return dict(spec=spec, metrics=metrics, queries=st['queries'], publish=st['publish'],
                holdouts=[dict(target_id=t['target_id'], activation=t['injection_batch'], rule=t['rule'].rule_id,
                               size=len(t['semantics'])) for t in exp.holdout_targets])


def evaluate(dom, store, scenario, exp, result, truth_at, st, context, tape):
    E = A.engine()
    cache = E.SemanticCache(maxsize=4096)
    users, objects = dom.users, dom.objects
    states = [cache.policy(snap, users, objects) for snap in result.policy_snapshots]
    truths = [truth_at(b) for b in range(len(states))]
    p0 = cache.policy(scenario.initial_policy(), users, objects)
    targets, union = [], set()
    for t in exp.holdout_targets:
        delta = set(t['semantics'])
        union |= delta
        first = next((b for b in range(t['injection_batch'], 8) if delta <= states[b]), None)
        targets.append(dict(id=t['target_id'], activation=t['injection_batch'], first=first,
                            partial=len(delta & states[-1]) / len(delta)))
    F = result.summary['total_reviewed']
    A_ = result.summary['total_approved']
    q = st['queries']
    rej = [x for x in q if not x['approved']]
    false_perm = [len(s - tr) for s, tr in zip(states, truths)]
    breach = [sum(1 for p in s if dom.in_deny_true(p)) for s in states]
    breach_new = [sum(1 for p in (s - p0) if dom.in_deny_true(p)) for s in states]
    # policy-level breach on the system (flat) catalogue of each epoch, for new rules only
    breach_sys = []
    for b, snap in enumerate(result.policy_snapshots):
        if store.clean_at(b):
            breach_sys.append(breach_new[b])
            continue
        fu, fo = store.flat(b)
        fc = E.SemanticCache(maxsize=64)
        sem_new = fc.policy(snap, fu, fo) - fc.policy(scenario.initial_policy(), fu, fo)
        n_flat = set()
        for r in dom.deny_rules:
            n_flat |= fc.rule(r, fu, fo)
        breach_sys.append(len(sem_new & n_flat))
    invalid_denied = len(st['denied_invalid_ids'])
    promoted_invalid = len(st['promoted_ids'] & st['denied_invalid_ids'])
    rmst = sum(min((t['first'] - t['activation']) if t['first'] is not None else 3, 3)
               for t in targets) / max(1, len(targets))
    false_appr = sum(e['false_approval'] for e in context.events)
    m = dict(
        queries=F, approvals=A_, QAR=(A_ / F if F else None),
        true_QAR=((A_ - false_appr) / F if F else None),
        wf_QAR=((A_ - st['workaround_approvals']) / F if F else None),
        skips=sum(v for k, v in result.review_outcomes.items() if k == 'rejection_implied'),
        wrongly_inferred_valid=sum(e['truly_valid'] for e in context.inferences),
        false_approvals=false_appr,
        false_rejections=sum(e['false_rejection'] for e in context.events),
        CTR=sum(t['first'] is not None for t in targets) / max(1, len(targets)),
        PR=(len(union & states[-1]) / len(union)) if union else None,
        RMST3=rmst, targets=targets,
        OGP_final=false_perm[-1], OGP_max=max(false_perm),
        breach_final=breach[-1], breach_max=max(breach), breach_new_max=max(breach_new),
        breach_sys_max=max(breach_sys), guard_region_approvals=st['guard_region_approvals'],
        final_rules=len(result.current_rules), final_wsc=result.summary['final_policy_wsc'],
        denied=len(st['denied_ids']), denied_invalid=invalid_denied,
        promoted=len(st['promoted_ids']), promoted_invalid=promoted_invalid,
        contamination_rate=(promoted_invalid / invalid_denied) if invalid_denied else None,
        promoted_purity=(1 - promoted_invalid / len(st['promoted_ids'])) if st['promoted_ids'] else None,
        triage_input=st['triage_input'], rejected=len(rej),
        rej_no_demand=sum(1 for x in rej if x['d'] == 0),
        rej_contaminated=sum(1 for x in rej if x['d'] > 0 and x['d_false'] > 0),
        rej_overgen_clean=sum(1 for x in rej if x['d'] > 0 and x['d_false'] == 0),
        rej_xbatch=sum(1 for x in rej if x['xbatch_from'] is not None),
        guard_pruned=st['guard_pruned'], abstained=st['abstained'], unlock_events=st['unlock_events'],
        workaround_approvals=st['workaround_approvals'], target_approvals=st['target_approvals'],
        verify_pass=st['verify_pass'], verify_reject=st['verify_reject'],
        verify_reasons=dict(st['verify_reasons']),
        cert_pages_mean=(st['cert_pages'] / st['verify_pass']) if st['verify_pass'] else None,
        cert_meta_mean=(st['cert_meta'] / st['verify_pass']) if st['verify_pass'] else None,
        certify_seconds=st['certify_seconds'], verify_seconds=st['verify_seconds'],
        healed_P=st['healed_P'], healed_P_truth=dict(st['healed_P_truth']),
        approved_outside_policy_vocab=st['approved_outside_policy_vocab'],
        xbatch_blocks=st['xblocks'], reverify_queries=st['reverify_queries'],
        reverify_approved=st['reverify_approved'], reverify_valid=st['reverify_valid'],
        routes=dict(st['routes']),
        route_truth={f'{a}|{b}': v for (a, b), v in sorted(st['route_truth'].items())},
        route_inj={f'{a}|{b}|{c}': v for (a, b, c), v in sorted(st['route_inj'].items())},
        replay={f'{a}|{b}': v for (a, b), v in sorted(st['replay'].items())},
        denied_by_class={f'{c}|{t}': v for (c, t), v in sorted(Counter(st['req_class'].values()).items())},
        buffer_resolved_free=st['resolved_free'], buffer_late_admitted=st['late_admitted'],
        buffer_left=len(st['buffer']),
        lost_true_demand=sum(v for (a, b), v in st['route_truth'].items() if a in ('E', 'D') and b == 'unmet')
        + sum(v for (a, b), v in st['replay'].items() if a in ('E', 'D') and b == 'unmet'),
    )
    return m


# --------------------------------------------------------------------------- cells in children
def cell_path(spec, out_dir, digest):
    return Path(out_dir) / f"{spec['domain']}_{spec['method']}_{spec['arm']}_{C.spec_key(dict(spec=spec, code=digest))}.json"


def run_cells_parallel(specs, out_dir, workers=12, log=None):
    """Every spec runs once in its own deterministic child; results are cached by (spec, code)."""
    from concurrent.futures import ThreadPoolExecutor
    digest = code_digest()
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    for sp in specs:
        C.check_seed(sp['seed'])
    done = [0]

    def one(spec):
        path = cell_path(spec, out_dir, digest)
        if path.exists():
            return C.read_json(path)
        tmp = path.with_name(path.stem + f'.{os.getpid()}.tmp')
        proc = subprocess.run(C.child_cmd(SRC / 'cg_engine.py', '--cell', json.dumps(spec, sort_keys=True), '--out', tmp),
                              env=C.child_env(), cwd=str(C.REPO_ROOT), capture_output=True, text=True, encoding='utf-8')
        if proc.returncode != 0:
            raise RuntimeError(f'cell failed {spec}\n{proc.stdout[-2000:]}\n{proc.stderr[-4000:]}')
        res = C.read_json(tmp)
        if res.get('code_digest') != digest:
            raise RuntimeError(f'engine code changed while the grid was running ({res.get("code_digest")} != {digest})')
        os.replace(tmp, path)
        done[0] += 1
        if log and done[0] % 25 == 0:
            print(f'  ... {done[0]} new cells', flush=True)
        return res
    with ThreadPoolExecutor(max_workers=workers) as pool:
        return list(pool.map(one, specs))


def cell_main(argv):
    C.assert_child_flags()
    spec = json.loads(argv[argv.index('--cell') + 1])
    out = Path(argv[argv.index('--out') + 1])
    digest = code_digest()
    res = run_cell(spec)
    res['code_digest'] = digest
    C.write_json(out, res)


if __name__ == '__main__':
    if '--cell' in sys.argv:
        cell_main(sys.argv)
    else:
        raise SystemExit(__doc__)
