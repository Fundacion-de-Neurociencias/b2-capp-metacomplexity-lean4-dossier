# Pure-`Init` Lean 4 Verification Dossier for $B_2$ Circuit Analysis, Metacomplexity Bridges, and Falsified Barrier Obstructions

This standalone repository contains the complete, self-contained **zero-`Mathlib`** Lean 4 (`v4.35.0`) formalization, independent `leanchecker --fresh` receipts, exact 65,536-function $n=4$ minimum $B_2$ circuit-size table, 32-entry constructive falsification atlas, and accompanying technical preprint manuscript.

## Scope and Explicit Epistemic Boundaries

Every formal theorem in `lean/tc0_capp/` compiles against Lean 4 `Init` alone (zero external packages, zero `sorry`, zero `native_decide`, zero custom axioms). All open complexity-theory frontiers remain **explicitly `OPEN`**:

- Super-linear circuit lower bounds $\omega(n)$ over $B_2$: **`OPEN`**
- $\mathrm{NP}$-hardness of total $\mathrm{MCSP}$: **`OPEN`**
- Crossing the Hardness Magnification threshold for general $B_2$ DAGs: **`OPEN`**
- $\mathrm{P} \neq \mathrm{NP}$: **`OPEN`**

## Repository Contents

- `lean/` — Standalone Lake project (`leanprover/lean4:v4.35.0`, **26 pure-`Init` modules, 14,565 LOC, zero `Mathlib`**):
  - Core $B_2$ DAG semantics, Schnorr $2n-3$ and $2.5n$ lower bounds, and unconditional exact `#SAT`/`CAPP` beating $2^n$ for all $B_2$ DAGs of size $s \le 2.05n$ (`B2HybridCAPP205.lean`, `B2WeightedLocal6Bound.lean`).
  - Concrete Nondeterministic Time Hierarchy separation (`ZakLazyNondeterministicHierarchy.lean`) discharged internally inside `WilliamsTransfer.lean`.
  - Concrete $B_2$ MCSP-to-$K^t$ bridge (`B2MCSPBridge.lean`), concrete $q = 4 < 8$ CHOPRS locality-barrier witness (`MagnificationTransfer.lean`), and the conditional self-referential `MCSP -> Learning -> CAPP -> Lower Bound` bridge (`B2MCSPLearningBridge.lean`).
- `reports/pbom_v1_1_0.json` — Proof Bill of Materials with per-file SHA-256 digests and line counts.
- `reports/b2_exact_mcsp_n4_npn222_table.json` — Exact minimum $B_2$ DAG circuit size across all 65,536 Boolean functions of $n=4$ via 222 NPN equivalence classes (`s = 0..7`: `4, 66, 456, 2474, 10624, 24184, 25008, 2720`; `12/12` explicit 7-gate witnesses verified).
- `reports/obstruction_atlas_32.json` — Complete 32-entry constructively falsified obstruction atlas (`20` $B_2$ CAPP/treewidth/barrier refutations + `12` metacomplexity refutations, including post-audit forensic downgrades).
- `certificates/` — Verbatim `leanchecker --fresh` and `#print axioms` receipts.
- `manuscript/` — LaTeX source (`main.tex`, `references.bib`) and compiled PDF (`main.pdf`) for arXiv (`cs.LO`, `cs.CC`, `cs.SE`).
- `scripts/verify_all.sh` — Single-command verification script.
- `SHA256SUMS.txt` — Cryptographic manifest covering every artifact.

## One-Command Independent Verification

```bash
bash scripts/verify_all.sh
```

Or run the Lean 4 kernel check directly without downloading `Mathlib`:

```bash
cd lean
lake build
lake env leanchecker --fresh tc0_capp.B2HybridCAPP205
lake env leanchecker --fresh tc0_capp.B2MCSPLearningBridge
```

## Related Public Repository

- Open scientific verification coordination framework: https://github.com/Fundacion-de-Neurociencias/coresearcher
