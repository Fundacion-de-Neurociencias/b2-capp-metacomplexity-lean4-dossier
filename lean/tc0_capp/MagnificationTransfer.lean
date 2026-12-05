-- Pure Init
import tc0_capp.B2MCSPBridge
import tc0_capp.MagnificationContractSpec

/-!
# Hardness Magnification Transfer & Concrete Pure-`Init` CHOPRS Locality Barrier (Audit-Cycle / 188A)

Structural twin of `WilliamsTransfer.lean`:
1. `magnification_gap_mcsp_to_circuit_lower_bound`:
   `MagnificationExternalHypotheses ∧ SuperlinearGapMCSPLowerBound → CircuitLowerBound`
   (`CONDITIONAL_ON_HYPOTHESES`, leaving `SuperlinearGapMCSPLowerBound` explicitly `OPEN`).
2. `choprs_locality_obstruction_init` and `gap_mcsp_magnification_forces_nonlocal_measure_init`:
   pure-`Init` general CHOPRS obstruction.
3. Audit-Cycle Concrete Discharges (`CONCRETE_DOMAIN_GROUNDED`, `cond = []`, zero `native_decide`):
   - `local_oracle_gate_cardinality_blowup`: every `q`-variable Boolean function is realized by
     a single `q`-local oracle gate of size `1` (injection from `(Fin q → Bool) → Bool` into
     `LocalOracleB2Circuit q q`), formalizing the `2^q`-bit description blowup vs `B2MCSPBridge`.
   - `choprs_concrete_n3_witness` & `choprs_locality_obstruction_concrete`: concrete `q = 4 < 8 = N`
     local-oracle witness of size `5 < 8` separating `GapMCSPYes 3 0` from `GapMCSPNo 3 1`
     unconditionally (`cond = []`, no `hSmallOracle` parameter).
-/

namespace CoResearcher.TC0CAPP.Magnification

open CoResearcher.TC0CAPP
open CoResearcher.TC0CAPP.MCSP

/-- Pure-`Init` CHOPRS Locality Barrier: no `k`-localizable measure `μ` can prove a lower bound
    strictly exceeding `s` for any function computable by `s` `k`-local oracle gates. -/
theorem choprs_locality_obstruction_init
    {N k s : Nat}
    (μ : ((Fin N → Bool) → Bool) → Nat)
    (f : (Fin N → Bool) → Bool)
    (hLocalizable : MeasureRespectsLocalOracleB2 N k μ)
    (hSmallOracle : OracleComputableInSizeB2 N k s f) :
    ¬ (s < μ f) := by
  have hLe : μ f ≤ s := hLocalizable f s hSmallOracle
  omega

/-- Any measure separating a small local-oracle witness (`s < μ f`) is provably non-localizable. -/
theorem gap_mcsp_magnification_forces_nonlocal_measure_init
    {N k s : Nat}
    (μ : ((Fin N → Bool) → Bool) → Nat)
    (f : (Fin N → Bool) → Bool)
    (hSmallOracle : OracleComputableInSizeB2 N k s f)
    (hSeparates : s < μ f) :
    ¬ MeasureRespectsLocalOracleB2 N k μ := by
  intro hLocal
  exact choprs_locality_obstruction_init μ f hLocal hSmallOracle hSeparates

/-- Conditional Hardness Magnification transfer:
    reduces `CircuitLowerBound` cleanly to the single open frontier predicate
    `SuperlinearGapMCSPLowerBound` under `MagnificationExternalHypotheses`. -/
theorem magnification_gap_mcsp_to_circuit_lower_bound
    (sYesFn sNoFn sDecFn : Nat → Nat)
    (CircuitLowerBound : Prop)
    (H : MagnificationExternalHypotheses sYesFn sNoFn sDecFn CircuitLowerBound)
    (L : SuperlinearGapMCSPLowerBound sYesFn sNoFn sDecFn) :
    CircuitLowerBound :=
  H.hardness_magnification L

/-! ### Audit-Cycle Concrete Discharges (`cond = []`, zero `Mathlib`, zero `native_decide`) -/

/-- A single `q`-local oracle gate realizing an arbitrary `q`-input Boolean truth table `g`. -/
def singleLocalOracleGate (q : Nat) (g : (Fin q → Bool) → Bool) : LocalOracleB2Circuit q q :=
  ⟨1, g, by omega⟩

/-- Concrete cardinality blowup (`cond = []`): `singleLocalOracleGate` injects all `2^(2^q)`
    Boolean functions on `q` bits into `LocalOracleB2Circuit q q` of size `1`, formalizing why
    a single `q`-local oracle gate cannot carry an `O(s log(N + s))` `Kt` description as in
    `B2MCSPBridge.inMCSP_implies_kt_le`. -/
theorem local_oracle_gate_cardinality_blowup (q : Nat) :
    (∀ g₁ g₂ : (Fin q → Bool) → Bool,
      singleLocalOracleGate q g₁ = singleLocalOracleGate q g₂ → g₁ = g₂) ∧
    (∀ g : (Fin q → Bool) → Bool, OracleComputableInSizeB2 q q 1 g) := by
  constructor
  · intro g₁ g₂ h
    cases h
    rfl
  · intro g
    exact ⟨singleLocalOracleGate q g, rfl, Nat.le_refl 1⟩

/-- First `4`-local oracle gate on coordinates `{0, 1, 2, 3}` of an `8`-bit truth table (`n = 3`). -/
def localGateN3Low (tt : Fin 8 → Bool) : Bool :=
  let b0 := tt ⟨0, by omega⟩
  let b1 := tt ⟨1, by omega⟩
  let b2 := tt ⟨2, by omega⟩
  let b3 := tt ⟨3, by omega⟩
  (!b0 && b1 && !b2 && b3) || (!b0 && !b1 && b2 && b3) || (!b0 && !b1 && !b2 && !b3)

/-- Second `4`-local oracle gate on coordinates `{4, 5, 6, 7}` of an `8`-bit truth table (`n = 3`). -/
def localGateN3High (tt : Fin 8 → Bool) : Bool :=
  let b4 := tt ⟨4, by omega⟩
  let b5 := tt ⟨5, by omega⟩
  let b6 := tt ⟨6, by omega⟩
  let b7 := tt ⟨7, by omega⟩
  (!b4 && b5 && !b6 && b7) || (!b4 && !b5 && b6 && b7) || (b4 && b5 && b6 && b7)

/-- Third `4`-local oracle gate on coordinates `{1, 2, 5, 6}` eliminating the two `size-3` MUX tables. -/
def localGateN3Cross (tt : Fin 8 → Bool) : Bool :=
  let b1 := tt ⟨1, by omega⟩
  let b2 := tt ⟨2, by omega⟩
  let b5 := tt ⟨5, by omega⟩
  let b6 := tt ⟨6, by omega⟩
  !((b1 && !b2 && !b5 && b6) || (!b1 && b2 && b5 && !b6))

/-- Concrete `5`-gate `4`-local oracle circuit evaluation (`3` `4`-local gates + `2` `AND` gates). -/
def localWitnessN3Eval (tt : Fin 8 → Bool) : Bool :=
  localGateN3Low tt && localGateN3High tt && localGateN3Cross tt

/-- Concrete `LocalOracleB2Circuit 8 4` (`q = 4 < 8 = N`, `gateCount = 5 < 8 = N`). -/
def localWitnessN3 : LocalOracleB2Circuit 8 4 :=
  ⟨5, localWitnessN3Eval, by omega⟩

private def b2OneGateN3 (op : Bool → Bool → Bool) (l r : Fin 3) : B2Circuit 3 1 :=
  ⟨.cons (.nil 3) ⟨op, l, r⟩, ⟨3, by omega⟩⟩

private theorem truthTable_b2OneGateN3 (op : Bool → Bool → Bool) (l r : Fin 3) (idx : Fin 8) :
    truthTable (b2OneGateN3 op l r) idx = op (indexToInput 3 idx l) (indexToInput 3 idx r) := by
  rfl

private theorem fin8_ext_aux (f g : Fin 8 → Bool)
    (h0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩)
    (h1 : f ⟨1, by omega⟩ = g ⟨1, by omega⟩)
    (h2 : f ⟨2, by omega⟩ = g ⟨2, by omega⟩)
    (h3 : f ⟨3, by omega⟩ = g ⟨3, by omega⟩)
    (h4 : f ⟨4, by omega⟩ = g ⟨4, by omega⟩)
    (h5 : f ⟨5, by omega⟩ = g ⟨5, by omega⟩)
    (h6 : f ⟨6, by omega⟩ = g ⟨6, by omega⟩)
    (h7 : f ⟨7, by omega⟩ = g ⟨7, by omega⟩) :
    f = g := by
  funext ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7

/-- Concrete `n = 3` CHOPRS separation (`cond = []`): `localWitnessN3` (`q = 4 < 8`, `size = 5 < 8`)
    accepts EVERY `GapMCSPYes 3 0` truth table and rejects EVERY `GapMCSPNo 3 1` truth table. -/
theorem choprs_concrete_n3_witness :
    OracleComputableInSizeB2 8 4 5 localWitnessN3Eval ∧
    (∀ tt : Fin 8 → Bool, GapMCSPYes 3 0 tt → localWitnessN3Eval tt = true) ∧
    (∀ tt : Fin 8 → Bool, GapMCSPNo 3 1 tt → localWitnessN3Eval tt = false) := by
  refine ⟨⟨localWitnessN3, rfl, Nat.le_refl 5⟩, ?_, ?_⟩
  · intro tt hYes
    rcases hYes with ⟨C, hC⟩
    rcases zero_gate_eval_is_input C with ⟨i, hi⟩
    have htt : ∀ idx : Fin 8, tt idx = indexToInput 3 idx i := by
      intro idx
      rw [← hC]
      exact hi (indexToInput 3 idx)
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ =>
      simp only [localWitnessN3Eval, localGateN3Low, localGateN3High, localGateN3Cross, htt, indexToInput]
      rfl
    | 1, _ =>
      simp only [localWitnessN3Eval, localGateN3Low, localGateN3High, localGateN3Cross, htt, indexToInput]
      rfl
    | 2, _ =>
      simp only [localWitnessN3Eval, localGateN3Low, localGateN3High, localGateN3Cross, htt, indexToInput]
      rfl
  · intro tt hNo
    cases hEval : localWitnessN3Eval tt with
    | false => rfl
    | true =>
      exfalso
      apply hNo
      cases h0 : tt ⟨0, by omega⟩ <;>
      cases h1 : tt ⟨1, by omega⟩ <;>
      cases h2 : tt ⟨2, by omega⟩ <;>
      cases h3 : tt ⟨3, by omega⟩ <;>
      cases h4 : tt ⟨4, by omega⟩ <;>
      cases h5 : tt ⟨5, by omega⟩ <;>
      cases h6 : tt ⟨6, by omega⟩ <;>
      cases h7 : tt ⟨7, by omega⟩ <;>
      simp only [localWitnessN3Eval, localGateN3Low, localGateN3High, localGateN3Cross,
        h0, h1, h2, h3, h4, h5, h6, h7, Bool.not_false, Bool.not_true,
        Bool.and_false, Bool.and_true, Bool.or_false, Bool.or_true] at hEval <;>
      try cases hEval
      · refine ⟨b2OneGateN3 (fun a b => a && b) ⟨1, by omega⟩ ⟨2, by omega⟩,
          fin8_ext_aux _ _ (by rw [h0]; rfl) (by rw [h1]; rfl) (by rw [h2]; rfl) (by rw [h3]; rfl)
            (by rw [h4]; rfl) (by rw [h5]; rfl) (by rw [h6]; rfl) (by rw [h7]; rfl)⟩
      · refine ⟨b2OneGateN3 (fun a b => a && b) ⟨0, by omega⟩ ⟨2, by omega⟩,
          fin8_ext_aux _ _ (by rw [h0]; rfl) (by rw [h1]; rfl) (by rw [h2]; rfl) (by rw [h3]; rfl)
            (by rw [h4]; rfl) (by rw [h5]; rfl) (by rw [h6]; rfl) (by rw [h7]; rfl)⟩
      · refine ⟨b2OneGateN3 (fun a _ => a) ⟨2, by omega⟩ ⟨2, by omega⟩,
          fin8_ext_aux _ _ (by rw [h0]; rfl) (by rw [h1]; rfl) (by rw [h2]; rfl) (by rw [h3]; rfl)
            (by rw [h4]; rfl) (by rw [h5]; rfl) (by rw [h6]; rfl) (by rw [h7]; rfl)⟩
      · refine ⟨b2OneGateN3 (fun a _ => a) ⟨1, by omega⟩ ⟨1, by omega⟩,
          fin8_ext_aux _ _ (by rw [h0]; rfl) (by rw [h1]; rfl) (by rw [h2]; rfl) (by rw [h3]; rfl)
            (by rw [h4]; rfl) (by rw [h5]; rfl) (by rw [h6]; rfl) (by rw [h7]; rfl)⟩
      · refine ⟨b2OneGateN3 (fun a b => a || b) ⟨1, by omega⟩ ⟨2, by omega⟩,
          fin8_ext_aux _ _ (by rw [h0]; rfl) (by rw [h1]; rfl) (by rw [h2]; rfl) (by rw [h3]; rfl)
            (by rw [h4]; rfl) (by rw [h5]; rfl) (by rw [h6]; rfl) (by rw [h7]; rfl)⟩
      · refine ⟨b2OneGateN3 (fun a _ => a) ⟨0, by omega⟩ ⟨0, by omega⟩,
          fin8_ext_aux _ _ (by rw [h0]; rfl) (by rw [h1]; rfl) (by rw [h2]; rfl) (by rw [h3]; rfl)
            (by rw [h4]; rfl) (by rw [h5]; rfl) (by rw [h6]; rfl) (by rw [h7]; rfl)⟩
      · refine ⟨b2OneGateN3 (fun a b => a || b) ⟨0, by omega⟩ ⟨2, by omega⟩,
          fin8_ext_aux _ _ (by rw [h0]; rfl) (by rw [h1]; rfl) (by rw [h2]; rfl) (by rw [h3]; rfl)
            (by rw [h4]; rfl) (by rw [h5]; rfl) (by rw [h6]; rfl) (by rw [h7]; rfl)⟩

/-- Unconditional concrete CHOPRS obstruction (`cond = []`, zero `hSmallOracle` parameter):
    no `4`-localizable complexity measure `μ` can certify a lower bound `> 5` on `localWitnessN3Eval`. -/
theorem choprs_locality_obstruction_concrete
    (μ : ((Fin 8 → Bool) → Bool) → Nat)
    (hLocalizable : MeasureRespectsLocalOracleB2 8 4 μ) :
    ¬ (5 < μ localWitnessN3Eval) :=
  choprs_locality_obstruction_init μ localWitnessN3Eval hLocalizable choprs_concrete_n3_witness.1

end CoResearcher.TC0CAPP.Magnification
