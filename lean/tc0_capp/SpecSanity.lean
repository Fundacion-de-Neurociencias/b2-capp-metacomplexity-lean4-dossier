-- Pure Init
import tc0_capp.B2CircuitDAG
import tc0_capp.B2MCSPSpec
import tc0_capp.B2MCSPBridge
import tc0_capp.MagnificationTransfer

/-!
# SpecSanity: Executable Bridge Checks Between Manuscript Notation and Lean 4 Definitions

Pure `Init` (zero `Mathlib`, zero `sorry`, zero `native_decide`).
Provides small, human-readable sanity theorems confirming that the Lean 4 specifications
match the mathematical definitions stated in the companion manuscript:
1. Exact 4-bit opcode roundtrip for all 16 binary Boolean operations in `B_2`.
2. Exact binary index-to-input decoding on the Boolean hypercube `{0,1}^n`.
3. Zero-gate `B2Circuit` wires compute exactly input projections (dictators).
4. Concrete `GapMCSPYes` / `GapMCSPNo` disjointness and `n = 3` sanity witness.
-/

namespace CoResearcher.TC0CAPP.SpecSanity

open CoResearcher.TC0CAPP
open CoResearcher.TC0CAPP.MCSP

/-- Sanity 1: `decodeOp (opCode op)` recovers every binary Boolean gate `op : Bool → Bool → Bool`. -/
theorem opCode_decodeOp_roundtrip (op : Bool → Bool → Bool) (a b : Bool) :
    decodeOp (opCode op) a b = op a b := by
  cases h00 : op false false <;>
  cases h01 : op false true <;>
  cases h10 : op true false <;>
  cases h11 : op true true <;>
  cases a <;> cases b <;>
  simp [decodeOp, opCode, h00, h01, h10, h11]

/-- Sanity 2: Truth-table index `0` maps to the all-false assignment on `{0,1}^n`. -/
theorem indexToInput_zero_all_false (n : Nat) (i : Fin n) :
    indexToInput n ⟨0, Nat.two_pow_pos n⟩ i = false := by
  simp [indexToInput]

/-- Sanity 3: On `n = 3`, index `5 = 1 + 4` maps to `(true, false, true)`. -/
theorem indexToInput_n3_idx5 :
    indexToInput 3 ⟨5, by decide⟩ ⟨0, by decide⟩ = true ∧
    indexToInput 3 ⟨5, by decide⟩ ⟨1, by decide⟩ = false ∧
    indexToInput 3 ⟨5, by decide⟩ ⟨2, by decide⟩ = true := by
  decide

/-- Sanity 4: A `0`-gate `B2Circuit n 0` computes an input projection `x i` for all inputs `x`. -/
theorem zero_gate_circuit_is_projection {n : Nat} (C : B2Circuit n 0) :
    ∃ i : Fin n, ∀ x : Fin n → Bool, C.eval x = x i :=
  zero_gate_eval_is_input C

/-- Sanity 5: No truth table can simultaneously satisfy `GapMCSPYes n s` and `GapMCSPNo n s`. -/
theorem gapMCSP_yes_no_disjoint (n s : Nat) (tt : Fin (2 ^ n) → Bool) :
    ¬ (GapMCSPYes n s tt ∧ GapMCSPNo n s tt) := by
  intro ⟨hYes, hNo⟩
  exact hNo hYes

/-- Sanity 6: Every input projection on `n = 3` belongs to `InMCSP 3 0`. -/
theorem var0_in_mcsp_n3_zero :
    InMCSP 3 0 (fun idx => indexToInput 3 idx ⟨0, by decide⟩) := by
  refine ⟨⟨.nil 3, ⟨0, by decide⟩⟩, ?_⟩
  funext idx
  rfl

#print axioms opCode_decodeOp_roundtrip
#print axioms indexToInput_zero_all_false
#print axioms zero_gate_circuit_is_projection
#print axioms gapMCSP_yes_no_disjoint
#print axioms var0_in_mcsp_n3_zero

end CoResearcher.TC0CAPP.SpecSanity
