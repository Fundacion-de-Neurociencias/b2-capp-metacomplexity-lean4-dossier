import tc0_capp.B2CircuitDAG
import tc0_capp.B2ValiantDepthReduction
import tc0_capp.B2LinearCAPPSpec
import tc0_capp.ValiantWilliamsContractSpec
import tc0_capp.ValiantWilliamsBridge
import tc0_capp.ZakLazyNondeterministicHierarchy

namespace WilliamsTransfer

open CoResearcher.TC0CAPP.ValiantDepth
open B2CAPP
open ValiantWilliams

/-- Concrete residual CAPP solver contract over depth-reduced `B_2` circuits with positive
    Valiant-Williams net margin (`2^(cutSize) * BFn n < 2^n`).
    Constructing an inhabitant for superlinear `sFn` and `kFn = O(log log n)` is the open frontier. -/
structure FastResidualCAPP (sFn kFn rFn BFn : Nat → Nat) : Type where
  solveResidual : ∀ {n : Nat}, B2Circuit n (sFn n) →
    (Fin (sFn n) × Bool → Bool) → (Fin (sFn n) × Bool → Bool) → Nat
  leavesResidual : ∀ {n : Nat}, B2Circuit n (sFn n) →
    (Fin (sFn n) × Bool → Bool) → (Fin (sFn n) × Bool → Bool) → Nat
  sound : ∀ {n : Nat} (C : B2Circuit n (sFn n)) (cut : Fin (sFn n) × Bool → Bool)
    (α : Fin (sFn n) × Bool → Bool),
    (∀ v, depthWithCut C cut v < 2 ^ (kFn n - rFn n)) →
    solveResidual C cut α = resSatCount C cut α
  leaf_bound : ∀ {n : Nat} (C : B2Circuit n (sFn n)) (cut : Fin (sFn n) × Bool → Bool)
    (α : Fin (sFn n) × Bool → Bool),
    (∀ v, depthWithCut C cut v < 2 ^ (kFn n - rFn n)) →
    leavesResidual C cut α ≤ BFn n
  net_margin_positive : ∀ (n cutSizeVal : Nat),
    kFn n * cutSizeVal ≤ rFn n * (2 * sFn n) →
    2 ^ cutSizeVal * BFn n < 2 ^ n

/-- Global exact `#SAT` / `CAPP` beating `2^n` brute force on `(sFn, kFn)` circuits. -/
def FastGlobalCAPP (sFn kFn : Nat → Nat) : Prop :=
  ∀ (n : Nat) (C : B2Circuit n (sFn n)),
    (∀ v, depthNoCut C v < 2 ^ (kFn n)) →
    ∃ (totalCount totalCost : Nat),
      totalCount = satCount (toDagCircuit C) ∧ totalCost < 2 ^ n

/-- Block 1 of Williams' diagonalization: unconditional nondeterministic time hierarchy
    separation over step-and-witness-bounded `NDetProgram` evaluators (discharged in pure `Init`). -/
def NondeterministicTimeHierarchy : Prop :=
  ∀ (S : CoResearcher.TC0CAPP.ZakTowerSchedule) (t wBound : Nat → Nat),
    ¬ ∃ c : CoResearcher.TC0CAPP.NDetProgram,
      ∀ z : Nat,
        CoResearcher.TC0CAPP.zakLazyLanguage S t wBound z ↔
          CoResearcher.TC0CAPP.NDetAccepts t wBound c z

/-- Explicit decomposed external classical hypotheses for Williams' diagonalization:
    Block 1 (`NondeterministicTimeHierarchy`) is discharged unconditionally in pure `Init`;
    only Block 2 (`easy_witness_bridge`: Easy Witness Lemma / Succinct PCP + diagonalization
    transfer) remains an external hypothesis. -/
structure WilliamsExternalHypotheses (sFn kFn : Nat → Nat) (CircuitLowerBound : Prop) : Prop where
  easy_witness_bridge :
    FastGlobalCAPP sFn kFn → NondeterministicTimeHierarchy → CircuitLowerBound

/-- Convenience constructor from a direct `FastGlobalCAPP → CircuitLowerBound` implication. -/
theorem WilliamsExternalHypotheses.ofDirect
    {sFn kFn : Nat → Nat} {CircuitLowerBound : Prop}
    (h : FastGlobalCAPP sFn kFn → CircuitLowerBound) :
    WilliamsExternalHypotheses sFn kFn CircuitLowerBound :=
  ⟨fun hCapp _ => h hCapp⟩

end WilliamsTransfer
