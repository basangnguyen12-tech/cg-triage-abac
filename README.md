# CG-Triage: Certificate-Guided Triage of Denied Requests in Incremental ABAC Policy Mining

Reference Python implementation and **Lean 4 (v4.36.0)** formal mechanization accompanying the paper:

> **A Method for Certificate-Guided Triage of Denied Requests in Incremental ABAC Policy Mining**
> Duc-Hieu Nguyen, Ba-Sang Nguyen, Phuong-Nhung Vo, Van-Hiep Phan, and Van-Phuc Nguyen.

---

## Overview

A policy enforcement point (PEP) returns a single flat `deny` whether no rule grants a request, an explicit prohibition applies, the object type lacks the requested operation, or attribute records are late or contradictory. `CG-Triage` places a bitemporal verification layer between the PEP and an unmodified incremental attribute-based access control (ABAC) miner:

- **C1 — Verified Cut-Certificate Routing:** Certifies each denied request against an epoch Merkle root $\Omega_t$ over a bitemporal attribute store with closed-world safe Horn rules, routing explicit prohibitions (`D`) and schema contract errors (`E`) out of demand, holding indeterminate gaps/conflicts (`I_gap`, `I_conf`) for replay, healing Horn-resolved permits (`P`) with zero queries, and admitting only clean not-applicable requests (`NA*`) to the miner.
- **C2 — Possibilistic Guard:** Prunes candidate rules whose new permissions intersect the possibly denied region $N^\diamond_t$ or possible contract errors $\bar{\mathfrak{E}}^\diamond_t$.
- **C3u — Demand-Unlocked Cross-Batch Rejection Memory:** Preserves rejection certificates $(c_0, R_0, b_0)$ across batches and retires an entry only when fresh outstanding demand enters its residual $R_0 \setminus \mathrm{Sem}(P_b)$.
- **C4 — Zero-Demand Abstention:** Suppresses reviewer queries when a candidate covers zero outstanding demand ($d(c) = 0$).
- **RC (`CG+`) — Per-Epoch Re-Certification:** Suspends accepted intensional rules whose served extension drifts into $N^\diamond_t \cup \bar{\mathfrak{E}}^\diamond_t$ at later epochs and reinstates them once clean.

---

## Repository Structure

```text
cg-triage-abac/
├── lean/                            # Lean 4 (v4.36.0) mechanization (pure Init, zero external dependencies)
│   ├── lean-toolchain               # leanprover/lean4:v4.36.0
│   ├── lakefile.toml
│   ├── CGTriage.lean
│   └── CGTriage/
│       ├── Basic.lean               # Kleene truth algebra (F < U < T) and rank lattice (NA < P < I < D)
│       ├── Formula.lean             # Monotone 3-valued rule evaluation & store refinement
│       ├── Route.lean               # Theorem 4.1(a)-(d): routing soundness, demand preservation, twin bound
│       ├── Mining.lean              # Lemma 4.2(a)-(b): exact-reviewer purity & Q-score distortion
│       ├── Guard.lean               # Theorem 4.3(a): guarded-region invariant & catalog-drift counterexample
│       ├── Recert.lean              # Theorem 4.3(b): multi-epoch safety of CG+ re-certification (RC)
│       ├── Memory.lean              # Proposition 4.4(a)-(e): replay healing & cross-batch memory C3u
│       ├── Boundary.lean            # Theorem 4.3(c): unbounded over-granting outside the guarded region; support starvation
│       ├── ValidTimeAndWitness.lean # Theorem 4.3(d): joint valid-time guard, E-support, witness gate (24 theorems)
│       ├── Vectors.lean             # 270 kernel-checked route vectors against the Python engine
│       └── AxiomAudit.lean          # `#print axioms` audit across all mechanized theorems and lemmas
└── src/                             # Standalone Python reference engine & experiment runner
    ├── common.py                    # Deterministic runtime (PYTHONHASHSEED=0) & QSC v1.0.0 LF mirror check
    ├── bitemporal_store.py          # Bitemporal store, safe Horn saturation, Merkle root Omega_t, cut certificates
    ├── injection.py                 # Deterministic stream defect injectors (gaps, conflicts, errors, mixed)
    ├── qsc_adapter.py               # Unmodified black-box adapter to QSC, M0, and S0 miners
    ├── klog_adapter.py              # Unmodified black-box adapter to K-LOG (per-operation design 2.0.1)
    ├── cg_engine.py                 # Core CG-Triage wrapper (C1, C2, C3u, C4, and ablations)
    ├── extensions_recert.py         # CG+ epoch re-certification (RC), rubber-stamping reviewer, flood/trojan attacks
    ├── extensions_validtime.py      # Joint valid-time guard, threshold-only E-support, witness gate, (A3) monitor
    ├── stats.py                     # Paired 10,000-replicate bootstrap CIs & Holm-Bonferroni sign-flip tests
    └── run_cell.py                  # CLI runner for single-stream reproduction across all arms and miners
```

---

## 1. Verifying the Lean 4 Proofs (368 Statements, Zero `sorry`)

Install [elan](https://github.com/leanprover/elan) (which automatically selects `leanprover/lean4:v4.36.0` from `lean/lean-toolchain`), then build from scratch:

```bash
cd lean
lake build
lake env lean CGTriage/AxiomAudit.lean
```

All **98** theorems and lemmas (74 core + 24 valid-time/extension statements) plus **270** kernel-checked route test vectors (**368** statements in total) compile with core `Init` only and zero `sorry`.

---

## 2. Running Python Experiments

### Prerequisites

1. **Python 3.11+** with `numpy`, `scipy`, and `networkx` (`pip install numpy scipy networkx`).
2. Clone the unmodified baseline miner artifact **`incremental-abac-qsc` (`v1.0.0`)** ([GitHub](https://github.com/Hi3PHan/incremental-abac-qsc) · [Zenodo DOI: 10.5281/zenodo.25395122](https://doi.org/10.5281/zenodo.25395122)) next to this repository:

```bash
git clone --branch v1.0.0 https://github.com/Hi3PHan/incremental-abac-qsc.git ../incremental-abac-qsc
```

### Example Commands

Run `CG+` vs. baseline `B` on the `university` benchmark under mixed bitemporal defects:

```bash
python -B -X utf8 src/run_cell.py \
  --qsc-dir ../incremental-abac-qsc \
  --domain university --seed 31138 --strategy tail \
  --miner QSC --arm CG+ --scenario mixed --reviewer exact

python -B -X utf8 src/run_cell.py \
  --qsc-dir ../incremental-abac-qsc \
  --domain university --seed 31138 --strategy tail \
  --miner QSC --arm B --scenario mixed --reviewer exact
```

Other settings of the paper on the same stream: a defect rate of 30%, gaps fitted to the UCI trace, and a denial flood:

```bash
python -B -X utf8 src/run_cell.py --qsc-dir ../incremental-abac-qsc \
  --domain university --seed 31138 --strategy tail --miner QSC --arm CG-full --scenario mixed --defect-rate 0.30

python -B -X utf8 src/run_cell.py --qsc-dir ../incremental-abac-qsc \
  --domain university --seed 31138 --strategy tail --miner QSC --arm CG-full --scenario uci_gaps

python -B -X utf8 src/run_cell.py --qsc-dir ../incremental-abac-qsc \
  --domain university --seed 31138 --strategy tail --miner QSC --arm CG-full --scenario flood
```

Each run prints a one-line summary (QAR, CTR, PR, queries, approvals, workarounds, breaches) and writes all metrics to a JSON file. The same options always give the same metrics.

Supported CLI options in `src/run_cell.py` (defaults in bold):
- `--qsc-dir`: path to the `incremental-abac-qsc` checkout (**`QSC_REPO_DIR`** if set, otherwise **`external/incremental-abac-qsc`** or **`../incremental-abac-qsc`**)
- `--domain`: **`university`**, `workforce`, `edocument`
- `--seed`: development (**`31001`**`..31003`), pre-registered main (`31138..31149`), fresh confirmation (`41001..41012`)
- `--strategy`: **`tail`**, `diverse`, `random`
- `--miner`: **`QSC`**, `M0`, `S0`, `K-LOG`
- `--arm`: `B`, `CG-L1`, `CG-full`, **`CG+`**, `CG-full-minus-C1`, `CG-full-minus-C2`, `CG-full-minus-C3`, `CG-full-minus-C4`, `CG-full-noE`, `CG-full-noI`, `joint-guard`, `e-support`, `witness-gate`
- `--scenario`: `clean`, **`mixed`**, `gaps_only`, `conflicts_only`, `errors_only`, `uci_gaps`, `flood`, `trojan` (`gaps`, `conflicts`, `errors`, and `uci` are accepted as short names)
- `--defect-rate`: rate `r` of the `mixed` scenario in (0, 1]: `r` for gaps and errors, `r/2` for conflicts (0.05, 0.10, and 0.30 in the paper; `mixed` without this option uses 0.20)
- `--reviewer`: **`exact`**, `noisy_5pct`, `rubber_stamp`
- `--out`: output JSON file (**`work/results/<settings>.json`**)

---

## License

Released under the [MIT License](LICENSE).
