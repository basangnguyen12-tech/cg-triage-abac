import sys; sys.dont_write_bytecode = True
"""Adapter to the pinned QSC v1 engine (vendor/qsc_v1, imported from the verified LF mirror)
and the domain knowledge of the three ABAC-Lab catalogues.

Nothing here edits the engine: the only run-time substitutions (review function, triage
admission, outstanding-demand evaluation) are made in the calling process by cg_engine.

Domain knowledge (all declared, none derived from P0 or from a request tape):
  * schema contract E: object type -> valid operations, from the type conditions of the full
    ABAC-Lab rule set (a declared schema assumption; the arm `CG-full-noE` switches it off)
  * explicit-deny rules D (written from the policy descriptions before any tape was seen)
    with the automatic disjointness gate Sem(d) & Sem(P*_final) = {}
  * the policy vocabulary (attributes of the full policy, of D and of the Horn program)
"""
import json
import os
from collections import defaultdict
from pathlib import Path

SRC = Path(__file__).resolve().parent
sys.path.insert(0, str(SRC))
import common as C  # noqa: E402

_E = None


def engine():
    """Import the pinned engine exactly as research/flow-noise-stress/worker.py does, from the
    verified LF mirror; the authors' contract.verify_runtime() runs unmodified first."""
    global _E
    if _E is not None:
        return _E
    if not (C.MIRROR / 'vendor/qsc_v1/manifest.json').exists():
        raise SystemExit('LF mirror missing: call common.ensure_qsc_mirror() first')
    sys.path[:0] = [str(C.MIRROR / 'vendor/qsc_v1'), str(C.MIRROR / 'src/qsc'),
                    str(C.MIRROR / 'research/qsc-feedback-stress'), str(C.MIRROR / 'research/flow-end-to-end')]
    import contract
    contract.verify_runtime()
    from src.abac_parser import parse_abac_file, Constraint
    from src.incremental import pipeline as pipeline_module
    from src.incremental.pipeline import IncrementalExperiment, PipelineConfig
    from src.incremental.candidates import CandidateConfig
    from src.incremental.triage import TriageConfig
    from src.incremental.evolution import EvolutionScenario, EvolutionConfig
    from src.incremental.replay import ReplayScenario, build_tape, tape_hash
    from src.incremental.policy import PolicyRule, SemanticCache, evaluate_policy
    from src.incremental.models import Decision, GroundTruthLabel
    from src.incremental.review import ReviewResult
    from src.incremental.rejection_memory import RejectionMemory
    import feedback

    class NS:
        pass
    E = NS()
    for k, v in dict(contract=contract, parse_abac_file=parse_abac_file, Constraint=Constraint,
                     pipeline_module=pipeline_module, IncrementalExperiment=IncrementalExperiment,
                     PipelineConfig=PipelineConfig, CandidateConfig=CandidateConfig, TriageConfig=TriageConfig,
                     EvolutionScenario=EvolutionScenario, EvolutionConfig=EvolutionConfig,
                     ReplayScenario=ReplayScenario, build_tape=build_tape, tape_hash=tape_hash,
                     PolicyRule=PolicyRule, SemanticCache=SemanticCache, evaluate_policy=evaluate_policy,
                     Decision=Decision, GroundTruthLabel=GroundTruthLabel, ReviewResult=ReviewResult,
                     RejectionMemory=RejectionMemory, feedback=feedback).items():
        setattr(E, k, v)
    E.dataset_path = contract.dataset_path
    E.profile_config = contract.profile_config
    _E = E
    return E


def flow_config(domain, method, triage_over=None):
    """S0 / M0 / QSC configuration exactly as the authors' workers translate the profile."""
    E = engine()
    cfg = E.profile_config(domain, 'qsc')
    if triage_over:
        unknown = set(triage_over) - set(cfg['triage'])
        if unknown:
            raise KeyError(unknown)
        cfg['triage'].update(triage_over)
    if method in ('M0', 'S0'):
        cfg.update(compress_rejection_reviews=False, review_selection_mode='ahp_global',
                   candidate_pool_mode='m0', q_single_subject_multi_object=False)
    if method == 'S0':
        cfg.update(budget_aware_review=False)
    if method not in ('M0', 'S0', 'QSC'):
        raise ValueError(method)
    cfg['completion_trace'] = True
    config = E.PipelineConfig(**{**cfg, 'candidate': E.CandidateConfig(**cfg['candidate']),
                                 'triage': E.TriageConfig(**cfg['triage'])})
    return cfg, config


def reference_scenario(domain, seed, strategy):
    """Reference scenario + 960-request tape of the noise-stress worker (tape cached with its hash)."""
    C.check_seed(seed)
    E = engine()
    ref = E.EvolutionScenario.from_abac_file(
        E.dataset_path(domain), E.EvolutionConfig(total_batches=8, requests_per_batch=120, seed=seed),
        holdout_count=2, holdout_strategy=strategy, holdout_seed=seed + 50000)
    cache = C.WORK / 'tapes' / f'{domain}_{seed}_{strategy}.json'
    tape = None
    if cache.exists():
        stored = json.loads(cache.read_text(encoding='utf-8'))
        if E.tape_hash(stored['tape']) == stored['request_sha256']:
            tape = stored['tape']
    if tape is None:
        tape = E.build_tape(ref, 960)
        cache.parent.mkdir(parents=True, exist_ok=True)
        tmp = cache.with_name(f'{cache.stem}.{os.getpid()}.tmp')
        tmp.write_text(json.dumps(dict(request_sha256=E.tape_hash(tape), tape=tape)), encoding='utf-8')
        os.replace(tmp, cache)
    ref.universe = []
    return ref, tape


# --------------------------------------------------------------------------- domain knowledge
def rule_attributes(rules):
    sub, obj = set(), set()
    for r in rules:
        sub.update(n for n, _ in r.subject_conditions)
        obj.update(n for n, _ in r.object_conditions)
        for c in r.constraints:
            sub.add(c.u_attr)
            obj.add(c.r_attr)
    return sub, obj


def op_schema(rules, objects):
    """Schema contract E: object type -> operations, from the rules' type conditions."""
    types = sorted({a.get('type') for a in objects.values() if a.get('type') is not None})
    schema = defaultdict(set)
    for r in rules:
        tcond = [vals for n, vals in r.object_conditions if n == 'type']
        for a in r.actions:
            for t in (tcond[0] if tcond else types):
                schema[t].add(a)
    return {t: frozenset(v) for t, v in schema.items()}


# Organisational prohibitions written from the ABAC-Lab policy descriptions before any request
# tape was looked at (the disjointness gate below decides which of them are kept).
DENY_CANDIDATES = {
    'university': [
        ('U1', {'position': ['applicant']}, {'type': ['gradebook', 'roster', 'transcript']},
         ['readMyScores', 'addScore', 'readScore', 'changeScore', 'assignGrade', 'read', 'write'],
         'applicants have no access to academic records'),
        ('U2', {'position': ['student']}, {'type': ['gradebook']}, ['changeScore', 'assignGrade'],
         'grade integrity: students (incl. TAs) never change scores or assign grades'),
        ('U3', {'department': ['cs', 'ee', 'admissions']}, {'type': ['roster']}, ['write'],
         'roster integrity: only the registrar writes rosters'),
        ('U4', {'position': ['student', 'applicant', 'faculty']}, {'type': ['application']}, ['setStatus'],
         'admission integrity: only admissions staff set application status'),
    ],
    'workforce': [
        ('W1', {'provider': ['telco']}, {'tenant': ['powerProtection']},
         ['createOneTimeWorkOrder', 'createRecurrentWorkOrder', 'createAppointment', 'modify', 'delete',
          'view', 'complete', 'markComplete', 'receive'],
         'tenant isolation: telco staff never act on powerProtection objects'),
        ('W2', {'provider': ['powerProtection']}, {'tenant': ['telco']},
         ['createOneTimeWorkOrder', 'createRecurrentWorkOrder', 'createAppointment', 'modify', 'delete',
          'view', 'complete', 'markComplete', 'receive'],
         'tenant isolation: powerProtection staff never act on telco objects'),
        ('W3', {'position': ['helpdeskOperator', 'helpdeskManager', 'salesManager', 'warehouseOperator',
                             'warehouseManager', 'maintenanceManager', 'applicationAdmin']},
         {'type': ['task']}, ['complete'],
         'only technicians and workforce managers complete tasks'),
        ('W4', {'position': ['technician', 'warehouseOperator']}, {'type': ['contract']},
         ['createOneTimeWorkOrder', 'createRecurrentWorkOrder', 'createAppointment'],
         'field and warehouse operators never create work orders or appointments'),
        ('W5', {'department': ['warehouse']}, {'type': ['workOrder']}, ['modify', 'delete'],
         'warehouse staff never modify or delete work orders'),
    ],
    'edocument': [
        ('E1', {'role': ['customer', 'admin']}, {}, ['send', 'search', 'readMetaInfo'],
         'customers and administrators never send, search or read meta-information'),
        ('E2', {'role': ['admin', 'helpdesk']}, {'isConfidential': ['True']}, ['view'],
         'confidential documents are never shown to administrators or helpdesk'),
        ('E3', {'role': ['customer']}, {'isConfidential': ['True'], 'type': ['paycheck', 'bankingNote']},
         ['view'], 'customers never view confidential paychecks or banking notes'),
    ],
}


def _match(actual, allowed):
    if actual is None:
        return False
    if isinstance(actual, (set, frozenset, list, tuple)):
        return bool(set(actual) & set(allowed))
    return actual in allowed


def deny_rule(rid, sub, obj, actions):
    E = engine()
    return E.PolicyRule(rule_id=f'D:{rid}',
                        subject_conditions=tuple(sorted((k, frozenset(v)) for k, v in sub.items())),
                        object_conditions=tuple(sorted((k, frozenset(v)) for k, v in obj.items())),
                        actions=frozenset(actions), constraints=(), source='explicit-deny')


class Domain:
    """Catalogue, full policy, schema contract, explicit-deny rules (gated) and vocabulary."""

    def __init__(self, name, users=None, objects=None):
        E = engine()
        self.name = name
        u0, o0, parsed = E.parse_abac_file(E.dataset_path(name))
        if users is not None:
            assert users == u0 and objects == o0, 'catalogue differs from the pinned file'
        self.users = users if users is not None else u0
        self.objects = objects if objects is not None else o0
        self.rules = [E.PolicyRule.from_abac_rule(r, source='ground_truth') for r in parsed]
        self.actions = sorted({a for r in self.rules for a in r.actions})
        self.schema_full = op_schema(self.rules, self.objects)
        self.sub_attrs, self.obj_attrs = rule_attributes(self.rules)
        kinds = {}
        for side, cat in (('s', self.users), ('o', self.objects)):
            for e, attrs in cat.items():
                for k, v in attrs.items():
                    if isinstance(v, frozenset):
                        kinds[(side, k)] = 'set'
                    else:
                        kinds.setdefault((side, k), 'scalar')
        self.kinds = kinds
        self.cache = E.SemanticCache(maxsize=4096)
        self.full_semantics = self.cache.policy(self.rules, self.users, self.objects)
        # automatic disjointness gate for the explicit-deny candidates
        self.deny_rules, self.deny_report = [], []
        for rid, sub, obj, acts, why in DENY_CANDIDATES[name]:
            rule = deny_rule(rid, sub, obj, acts)
            sem = E.SemanticCache(maxsize=4).rule(rule, self.users, self.objects)
            overlap = sem & self.full_semantics
            ok = not overlap
            self.deny_report.append(dict(id=rule.rule_id, why=why, size=len(sem), overlap=len(overlap),
                                         kept=ok, example_overlap=sorted(overlap)[:3]))
            if ok:
                self.deny_rules.append(rule)
        d_sub, d_obj = rule_attributes(self.deny_rules)
        self.sub_attrs |= d_sub
        self.obj_attrs |= d_obj
        self.deny_semantics = frozenset().union(*[E.SemanticCache(maxsize=4).rule(r, self.users, self.objects)
                                                   for r in self.deny_rules]) if self.deny_rules else frozenset()
        self.d_index = [(frozenset(u for u, a in self.users.items()
                                   if all(k in a and _match(a[k], v) for k, v in r.subject_conditions)),
                         frozenset(o for o, a in self.objects.items()
                                   if all(k in a and _match(a[k], v) for k, v in r.object_conditions)),
                         r.actions) for r in self.deny_rules]

    def in_deny_true(self, perm):
        """Membership in N on the valid-time (true) catalogue - evaluation only, never a system input."""
        s, o, a = perm
        return any(a in acts and s in S and o in O for S, O, acts in self.d_index)

    def schema_error(self, perm, objects, schema):
        if schema is None:
            return False
        t = objects.get(perm[1], {}).get('type')
        if t is None:
            return False
        return perm[2] not in schema.get(t, frozenset())
