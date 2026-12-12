# Review Guide: What Is Proved, Where, and How to Audit It

This guide is designed for human reviewers and requires no Lean 4 installation to read the specifications, scope boundaries, and verification receipts.

## 1. Specification Files & Paper-to-Lean Dictionary

All definitions live in pure Lean 4 `Init` (`leanprover/lean4:v4.35.0`, zero `Mathlib`). Executable bridge checks confirming that Lean definitions match manuscript notation live in [`lean/tc0_capp/SpecSanity.lean`](lean/tc0_capp/SpecSanity.lean).

| Manuscript Notion | Lean 4 Definition | File |
|---|---|---|
| Full binary basis $B_2$ circuit DAG ($n$ inputs, $s$ gates) | `B2Circuit n s` (`eval`, `evalWireSeq`) | `lean/tc0_capp/B2CircuitDAG.lean` |
| Truth table of circuit $C$ ($N = 2^n$ bits) | `truthTable C : Fin (2 ^ n) → Bool` | `lean/tc0_capp/B2MCSPSpec.lean` |
| $\mathrm{MCSP}[s]$ / $\mathrm{GapMCSP}[s_{\text{yes}}, s_{\text{no}}]$ | `InMCSP n s tt`, `GapMCSPYes`, `GapMCSPNo` | `lean/tc0_capp/B2MCSPSpec.lean` |
| Time-bounded Kolmogorov complexity $K^t$ | `B2Program`, `evalB2Program`, `KtLe t b tt` | `lean/tc0_capp/B2MCSPSpec.lean` |
| $q$-local oracle circuit (CHOPRS locality barrier) | `LocalOracleB2Circuit` | `lean/tc0_capp/MagnificationContractSpec.lean` |
| Linear-size hybrid CAPP ($s \le 2.05n$) | `B2HybridCAPP205` | `lean/tc0_capp/B2HybridCAPP205.lean` |

## 2. Headline Theorems & Epistemic Classification

| Theorem / Module | Classification | Axioms | Verification |
|---|---|---|---|
| `B2SchnorrLowerBound.schnorr_t2_b2_lower_bound` | `CONCRETE_DOMAIN_GROUNDED` (`cond = []`) | `[propext, Classical.choice, Quot.sound]` | `leanchecker --fresh` |
| `B2LowerBound25n` (Stockmeyer $2.5n$ base) | `CONCRETE_DOMAIN_GROUNDED` (`cond = []`) | `[propext, Quot.sound]` | `leanchecker --fresh` |
| `B2HybridCAPP205` (exact CAPP up to $2.05n$) | `CONCRETE_DOMAIN_GROUNDED` (`cond = []`) | `[propext, Classical.choice, Quot.sound]` | `leanchecker --fresh` |
| `B2MCSPBridge.inMCSP_implies_kt_le` | `CONCRETE_DOMAIN_GROUNDED` (`cond = []`) | `[propext, Quot.sound]` | `leanchecker --fresh` |
| `MagnificationTransfer.choprs_locality_obstruction_concrete` | `CONCRETE_DOMAIN_GROUNDED` (`cond = []`) | `[propext, Quot.sound]` | `leanchecker --fresh` |
| `B2MCSPLearningBridge.small_b2_decider_has_short_kt` | `CONCRETE_DOMAIN_GROUNDED` (`cond = []`) | `[propext, Quot.sound]` | `leanchecker --fresh` |
| `WilliamsTransfer.williams_valiant_circuit_lower_bound` | `CONDITIONAL_ON_HYPOTHESES` | `[propext, Classical.choice, Quot.sound]` | `leanchecker --fresh` |
| `B2MCSPLearningBridge.mcsp_decider_via_learning_to_lower_bound` | `CONDITIONAL_ON_HYPOTHESES` | `[propext, Classical.choice, Quot.sound]` | `leanchecker --fresh` |

## 3. Explicit Open Frontier (Not Claimed Proved)

The following conjectures remain explicitly **`OPEN`** and are NOT claimed by any theorem in this repository:
- Superlinear ($\omega(n)$) unconditional $B_2$ circuit lower bounds.
- $\mathrm{NP}$-hardness of total $\mathrm{MCSP}$ (`MCSP_NP_HARD`).
- Unconditional Hardness Magnification threshold crossing (`MAGNIFICATION_THRESHOLD`).
- $\mathrm{P} \neq \mathrm{NP}$.

## 4. One-Command Independent Reproduction

```bash
bash scripts/verify_all.sh
```

This runs `lake build`, `lake env leanchecker --fresh` across the root modules, and verifies `SHA256SUMS.txt`.
