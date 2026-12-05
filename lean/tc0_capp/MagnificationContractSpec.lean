-- Pure Init
import tc0_capp.B2MCSPSpec

/-!
# Hardness Magnification & CHOPRS Locality Contract Specification (Audit-Cycle)

Structural twin of `WilliamsTransferSpec.lean` for Metacomplexity (`GapMCSP`):
- `DecidesGapMCSP`: concrete `B2Circuit (2 ^ n) s_dec` deciding `GapMCSP[s_yes, s_no]`.
- `SuperlinearGapMCSPLowerBound`: the open frontier predicate asserting that every `B_2` circuit
  deciding `GapMCSP[sYesFn n, sNoFn n]` has size at least `sDecFn n`.
- `MagnificationExternalHypotheses`: explicit external classical Hardness Magnification contract
  (`SuperlinearGapMCSPLowerBound → CircuitLowerBound`, `CONDITIONAL_ON_HYPOTHESES`).
- `LocalOracleB2Circuit` & `MeasureRespectsLocalOracleB2`: pure-`Init` CHOPRS Locality Barrier
  types for auditing non-locality of candidate measures.
-/

namespace CoResearcher.TC0CAPP.Magnification

open CoResearcher.TC0CAPP
open CoResearcher.TC0CAPP.MCSP

/-- A concrete `B_2` circuit `D` on `N = 2^n` input bits decides `GapMCSP[s_yes, s_no]` iff
    it accepts every `YES` truth table (circuit size `≤ s_yes`) and rejects every `NO` truth table
    (no circuit of size `≤ s_no`). -/
def DecidesGapMCSP (n s_yes s_no s_dec : Nat) (D : B2Circuit (2 ^ n) s_dec) : Prop :=
  (∀ tt : Fin (2 ^ n) → Bool, GapMCSPYes n s_yes tt → D.eval tt = true) ∧
  (∀ tt : Fin (2 ^ n) → Bool, GapMCSPNo n s_no tt → D.eval tt = false)

/-- Open frontier predicate: every `B_2` circuit deciding `GapMCSP[sYesFn n, sNoFn n]` requires
    size at least `sDecFn n` (for superlinear `sDecFn n`, e.g., `N^{1+ε}`).
    Explicitly uninhabited (`OPEN`). -/
def SuperlinearGapMCSPLowerBound (sYesFn sNoFn sDecFn : Nat → Nat) : Prop :=
  ∀ (n s_dec : Nat) (D : B2Circuit (2 ^ n) s_dec),
    DecidesGapMCSP n (sYesFn n) (sNoFn n) s_dec D → sDecFn n ≤ s_dec

/-- Explicit external classical Hardness Magnification hypothesis
    (Oliveira-Santhanam / Chen-Jin-Williams): a superlinear `B_2` lower bound for `GapMCSP`
    implies a strong circuit lower bound (`CircuitLowerBound`, e.g. `NP ⊄ P/poly`). -/
structure MagnificationExternalHypotheses
    (sYesFn sNoFn sDecFn : Nat → Nat) (CircuitLowerBound : Prop) : Prop where
  hardness_magnification : SuperlinearGapMCSPLowerBound sYesFn sNoFn sDecFn → CircuitLowerBound

/-- Concrete `k`-local oracle-augmented circuit over `N` Boolean inputs (pure-`Init` CHOPRS model). -/
structure LocalOracleB2Circuit (N k : Nat) where
  gateCount : Nat
  eval : (Fin N → Bool) → Bool
  hNonEmpty : 0 < gateCount

/-- `f` is computable by a `k`-local oracle circuit of size at most `s`. -/
def OracleComputableInSizeB2 (N k s : Nat) (f : (Fin N → Bool) → Bool) : Prop :=
  ∃ C : LocalOracleB2Circuit N k, C.eval = f ∧ C.gateCount ≤ s

/-- A complexity measure `μ` respects `k`-local oracle gates iff `μ f ≤ s` whenever `f` admits
    a `k`-local oracle circuit of size `≤ s`. -/
def MeasureRespectsLocalOracleB2 (N k : Nat) (μ : ((Fin N → Bool) → Bool) → Nat) : Prop :=
  ∀ (f : (Fin N → Bool) → Bool) (s : Nat), OracleComputableInSizeB2 N k s f → μ f ≤ s

end CoResearcher.TC0CAPP.Magnification
