import sys; sys.dont_write_bytecode = True
"""Standalone CLI runner for CG-Triage and CG+ experiments on top of `incremental-abac-qsc` (v1.0.0).

Example:
  python -B -X utf8 src/run_cell.py \
    --qsc-dir ../incremental-abac-qsc \
    --domain university --seed 31138 --strategy tail \
    --miner QSC --arm CG+ --scenario mixed --reviewer exact
"""
import argparse
import os
import time
from pathlib import Path

SRC = Path(__file__).resolve().parent
sys.path.insert(0, str(SRC))
import common as C  # noqa: E402


SCENARIOS = ('clean', 'mixed', 'gaps_only', 'conflicts_only', 'errors_only', 'uci_gaps', 'flood', 'trojan')
SCENARIO_ALIASES = {'gaps': 'gaps_only', 'conflicts': 'conflicts_only', 'errors': 'errors_only', 'uci': 'uci_gaps'}

# Attribute gaps fitted to the UCI Amazon Access Samples at daily epochs: 3.3% of the active entities get one
# attribute recorded late, by 1 / 2 / 3 / 4 epochs in 34 / 21 / 18 / 27% of the cases.
UCI_GAPS = {'rates': {'gaps': 0.033}, 'gap_lag': [1] * 34 + [2] * 21 + [3] * 18 + [4] * 27}

# Adversarial denials on clean tapes: 12 invalid requests per batch are replaced by attack requests.
ATTACKS = {'flood': {'kind': 'flood', 'm': 12, 'subjects': 3},
           'trojan': {'kind': 'trojan', 'm': 12, 'subjects': 2}}

# Rubber-stamping reviewer: approves an invalid candidate that contains a true permission with probability
# eps_plus = 0.20; every other answer is wrong with probability eps_minus = 0.02.
RUBBER_STAMP = {'model': 'asym', 'eps_plus': 0.20, 'eps_minus': 0.02}

# Witness gate: probability that the reviewer answers the question on one concrete permission wrongly.
WITNESS_EPS = {'exact': 0.0, 'noisy_5pct': 0.05, 'rubber_stamp': 0.02}


class RuntimeHandle:
    pass


def parse_args(argv=None):
    ap = argparse.ArgumentParser(description='Run one CG-Triage / CG+ / baseline policy-mining experiment cell.')
    ap.add_argument('--qsc-dir', type=Path, default=None,
                    help='Path to local checkout of incremental-abac-qsc (v1.0.0), or set QSC_REPO_DIR.')
    ap.add_argument('--domain', choices=C.DOMAINS, default='university')
    ap.add_argument('--seed', type=int, default=31001,
                    help='Stream seed (e.g. dev 31001-31003, main 31138-31149, confirmation 41001-41012).')
    ap.add_argument('--strategy', choices=C.STRATEGIES, default='tail')
    ap.add_argument('--miner', choices=('QSC', 'M0', 'S0', 'K-LOG'), default='QSC')
    ap.add_argument('--arm', choices=(
        'B', 'CG-L1', 'CG-full', 'CG+',
        'CG-full-minus-C1', 'CG-full-minus-C2', 'CG-full-minus-C3', 'CG-full-minus-C4',
        'CG-full-noE', 'CG-full-noI',
        'joint-guard', 'e-support', 'witness-gate',
    ), default='CG+')
    ap.add_argument('--scenario', choices=(*SCENARIOS, *SCENARIO_ALIASES), default='mixed',
                    help='Defect or attack scenario; gaps, conflicts, errors and uci are short names of gaps_only, '
                         'conflicts_only, errors_only and uci_gaps.')
    ap.add_argument('--reviewer', choices=('exact', 'noisy_5pct', 'rubber_stamp'), default='exact')
    ap.add_argument('--defect-rate', type=float, default=None,
                    help='Defect rate r of the mixed scenario: r for gaps and errors, r/2 for conflicts '
                         '(0.05, 0.10 and 0.30 in the paper; mixed itself uses 0.20).')
    ap.add_argument('--out', type=Path, default=None, help='Optional output JSON file path.')
    args = ap.parse_args(argv)
    args.scenario = SCENARIO_ALIASES.get(args.scenario, args.scenario)
    if args.defect_rate is not None:
        if args.scenario != 'mixed':
            ap.error('--defect-rate applies to --scenario mixed only')
        if not 0 < args.defect_rate <= 1:
            ap.error('--defect-rate must lie in (0, 1]')
    return args


def main():
    args = parse_args()
    if args.qsc_dir is not None:
        os.environ['QSC_REPO_DIR'] = str(args.qsc_dir.resolve())
    C.ensure_deterministic(Path(__file__))
    C.ensure_qsc_mirror(args.qsc_dir)

    import qsc_adapter as A
    import bitemporal_store as S
    import injection as J
    import cg_engine as G
    import extensions_recert as ER
    import extensions_validtime as EV
    import klog_adapter as KL

    U = RuntimeHandle()
    U.C, U.A, U.S, U.J, U.G = C, A, S, J, G

    method = 'QSC' if args.miner == 'K-LOG' else args.miner
    base_arm = 'CG-full' if args.arm in ('CG+', 'joint-guard', 'e-support', 'witness-gate') else args.arm
    scenario = args.scenario if args.defect_rate is None else f'mixed_r{round(args.defect_rate * 100):02d}'
    feedback = C.FLIP if args.reviewer == 'noisy_5pct' else 'clean'

    spec = G.make_spec(args.domain, args.seed, args.strategy, method, base_arm,
                       scenario='clean' if scenario in ATTACKS else scenario, feedback=feedback)

    mech = {}                   # run-time extensions: re-certification, reviewer, defect rates, attacks
    vt_mech = {'obs': True}     # valid-time extensions and observers
    if args.arm == 'CG+':
        mech['recert'] = True
    elif args.arm == 'joint-guard':
        vt_mech['dguard'] = 'joint'
    elif args.arm == 'e-support':
        vt_mech['esupport'] = {'labels': ['E'], 'mode': 'thr'}
    elif args.arm == 'witness-gate':
        vt_mech['witness'] = {'k': 1, 'pick': 'far', 'eps': WITNESS_EPS[args.reviewer]}

    if args.reviewer == 'rubber_stamp':
        mech['reviewer'] = dict(RUBBER_STAMP)
    if args.defect_rate is not None:
        r = args.defect_rate
        mech['rates'] = {'gaps': r, 'conflicts': r / 2, 'errors': r}
    if scenario == 'uci_gaps':
        mech.update(UCI_GAPS)
    elif scenario in ATTACKS:
        mech['attack'] = dict(ATTACKS[scenario])

    cap, vt_cap = {}, {}
    post = ER.install(U, spec, mech, cap)
    kcap = None
    if args.miner == 'K-LOG':
        kcap = {}
        KL.install_klog(U, spec, kcap)
    vt_post = EV.install_validtime(U, spec, mech, vt_mech, cap, vt_cap)

    t0 = time.perf_counter()
    res = G.run_cell(spec)
    wall = round(time.perf_counter() - t0, 2)
    res = post(res)
    res = vt_post(res)
    res['validtime_obs']['wall_seconds'] = wall
    if kcap is not None:
        res['klog'] = dict(log=kcap['log'], mine_seconds=kcap['mine_seconds'],
                           native_rules_evaluated=len(kcap['decoded']))

    out_path = args.out or (
        C.RESULTS / f'{args.domain}_{args.seed}_{args.strategy}_{args.miner}_{args.arm}_{scenario}_{args.reviewer}.json'
    )
    sha = C.write_json(out_path, res)
    m = res['metrics']
    print(
        f"[{args.domain} seed={args.seed} {args.strategy} | miner={args.miner} arm={args.arm} "
        f"scenario={scenario} reviewer={args.reviewer}] "
        f"QAR={m['QAR']:.4f} CTR={m['CTR']:.4f} PR={m['PR']:.4f} "
        f"queries={m['queries']} approvals={m['approvals']} workarounds={m['workaround_approvals']} "
        f"breach_sys_max={m['breach_sys_max']} -> {out_path.name} ({sha[:12]})"
    )


if __name__ == '__main__':
    main()
