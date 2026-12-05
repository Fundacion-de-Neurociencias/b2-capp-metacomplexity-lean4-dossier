import tc0_capp.B2CircuitDAG
import tc0_capp.B2LinearCAPPSpec
import tc0_capp.F2AffineCountSpec
import tc0_capp.F2AffineCount

namespace B2Hybrid205

open CoResearcher.TC0CAPP
open B2CAPP
open F2Affine

/-- A `B_2` binary gate is non-affine (`AND`-type) iff `op(0,0) ⊕ op(0,1) ⊕ op(1,0) ⊕ op(1,1) = true`. -/
def isAndType (op : Bool → Bool → Bool) : Bool :=
  xor (xor (op false false) (op false true)) (xor (op true false) (op true true))

/-- Number of non-affine (`AND`-type) gates in `B2WireSeq`. -/
def andCountSeq {n : Nat} : ∀ {s : Nat}, B2WireSeq n s → Nat
  | 0, .nil _ => 0
  | _ + 1, .cons prev g => andCountSeq prev + (if isAndType g.op then 1 else 0)

/-- Number of affine (`XOR`/unary/const) gates in `B2WireSeq`. -/
def xorCountSeq {n : Nat} : ∀ {s : Nat}, B2WireSeq n s → Nat
  | 0, .nil _ => 0
  | _ + 1, .cons prev g => xorCountSeq prev + (if isAndType g.op then 0 else 1)

def andCount {n s : Nat} (C : B2Circuit n s) : Nat :=
  andCountSeq C.seq

def xorCount {n s : Nat} (C : B2Circuit n s) : Nat :=
  xorCountSeq C.seq

theorem andCount_add_xorCount_seq {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s), andCountSeq seq + xorCountSeq seq = s
  | 0, .nil _ => rfl
  | _ + 1, .cons prev g => by
    have ih := andCount_add_xorCount_seq prev
    cases h : isAndType g.op <;> simp [andCountSeq, xorCountSeq, h] <;> omega

theorem andCount_add_xorCount {n s : Nat} (C : B2Circuit n s) :
    andCount C + xorCount C = s :=
  andCount_add_xorCount_seq C.seq

/-- Weighted measure `μ = 8A + 9X + 2n` for Motor 2 (base `29/28`). -/
def measureMu (n a x : Nat) : Nat :=
  8 * a + 9 * x + 2 * n

/-! ### Exact `Nat` Arithmetic Step & Ceiling Gates for Base `29/28` -/

theorem arith_step_26 : 2 * 28 ^ 26 ≤ 29 ^ 26 := by decide
theorem arith_step_18_26 : 28 ^ 18 * 29 ^ 8 + 28 ^ 26 ≤ 29 ^ 26 := by decide
theorem arith_step_20_28 : 28 ^ 20 * 29 ^ 8 + 28 ^ 28 ≤ 29 ^ 28 := by decide
theorem arith_step_21 : 2 * 28 ^ 21 ≤ 29 ^ 21 := by decide
theorem arith_step_27 : 2 * 28 ^ 27 ≤ 29 ^ 27 := by decide
theorem arith_step_19_27 : 28 ^ 19 * 29 ^ 8 + 28 ^ 27 ≤ 29 ^ 27 := by decide
theorem arith_step_20 : 2 * 28 ^ 20 ≤ 29 ^ 20 := by decide

theorem arith_beats_2n : 29 ^ 96 ≤ 32 * 28 ^ 96 := by
  have h16 : 25 * 29 ^ 16 ≤ 44 * 28 ^ 16 := by decide
  have h96 := Nat.pow_le_pow_left h16 6
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h96
  have h44 : 44 ^ 6 ≤ 32 * 25 ^ 6 := by decide
  have hmul : 25 ^ 6 * 29 ^ 96 ≤ 25 ^ 6 * (32 * 28 ^ 96) := by
    calc
      25 ^ 6 * 29 ^ 96 ≤ 44 ^ 6 * 28 ^ 96 := h96
      _ ≤ (32 * 25 ^ 6) * 28 ^ 96 := Nat.mul_le_mul_right _ h44
      _ = 25 ^ 6 * (32 * 28 ^ 96) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm 32 (25 ^ 6) (28 ^ 96)]
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))

theorem arith_beats_205n : 29 ^ 393 ≤ 2 ^ 20 * 28 ^ 393 := by
  have h19 : 20 * 29 ^ 19 ≤ 39 * 28 ^ 19 := by decide
  have h95 := Nat.pow_le_pow_left h19 5
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h95
  have h39_5 : 5 * 39 ^ 5 ≤ 141 * 20 ^ 5 := by decide
  have h95' : 20 ^ 5 * (5 * 29 ^ 95) ≤ 20 ^ 5 * (141 * 28 ^ 95) := by
    calc
      20 ^ 5 * (5 * 29 ^ 95) = 5 * (20 ^ 5 * 29 ^ 95) := by rw [Nat.mul_left_comm]
      _ ≤ 5 * (39 ^ 5 * 28 ^ 95) := Nat.mul_le_mul_left 5 h95
      _ = (5 * 39 ^ 5) * 28 ^ 95 := by rw [Nat.mul_assoc]
      _ ≤ (141 * 20 ^ 5) * 28 ^ 95 := Nat.mul_le_mul_right _ h39_5
      _ = 20 ^ 5 * (141 * 28 ^ 95) := by rw [Nat.mul_left_comm]
  have h95'' : 5 * 29 ^ 95 ≤ 141 * 28 ^ 95 :=
    Nat.le_of_mul_le_mul_left h95' (Nat.pow_pos (by decide))
  have h380 := Nat.pow_le_pow_left h95'' 4
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h380
  have h13 : 50 * 29 ^ 13 ≤ 79 * 28 ^ 13 := by decide
  have h393 : (5 ^ 4 * 50) * 29 ^ 393 ≤ (141 ^ 4 * 79) * 28 ^ 393 := by
    have hm := Nat.mul_le_mul h380 h13
    calc
      (5 ^ 4 * 50) * 29 ^ 393
        = (5 ^ 4 * 50) * (29 ^ 380 * 29 ^ 13) := by
            rw [show (393 : Nat) = 380 + 13 by rfl, Nat.pow_add]
      _ = (5 ^ 4 * 29 ^ (95 * 4)) * (50 * 29 ^ 13) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm 50, ← Nat.mul_assoc]
      _ ≤ (141 ^ 4 * 28 ^ (95 * 4)) * (79 * 28 ^ 13) := hm
      _ = (141 ^ 4 * 79) * (28 ^ 380 * 28 ^ 13) := by
            rw [Nat.mul_assoc (141 ^ 4), Nat.mul_left_comm (28 ^ (95 * 4)) 79 (28 ^ 13), ← Nat.mul_assoc]
      _ = (141 ^ 4 * 79) * 28 ^ 393 := by
            rw [show (393 : Nat) = 380 + 13 by rfl, Nat.pow_add]
  have hfin : 141 ^ 4 * 79 ≤ 2 ^ 20 * (5 ^ 4 * 50) := by decide
  have hmul : (5 ^ 4 * 50) * 29 ^ 393 ≤ (5 ^ 4 * 50) * (2 ^ 20 * 28 ^ 393) := by
    calc
      (5 ^ 4 * 50) * 29 ^ 393 ≤ (141 ^ 4 * 79) * 28 ^ 393 := h393
      _ ≤ (2 ^ 20 * (5 ^ 4 * 50)) * 28 ^ 393 := Nat.mul_le_mul_right _ hfin
      _ = (5 ^ 4 * 50) * (2 ^ 20 * 28 ^ 393) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ 20) (5 ^ 4 * 50) (28 ^ 393)]
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

/-- Explicit hypothesis for the 6-case non-affine DAG degree-reduction leaf bound of Motor 2
    when `5 * andCount C > 4 * n`. -/
def WeightedLocal6CaseBound (run : ∀ {n s : Nat}, B2Circuit n s → CountResult) : Prop :=
  ∀ {n s : Nat} (C : B2Circuit n s),
    5 * andCount C > 4 * n →
    28 ^ (measureMu n (andCount C) (xorCount C)) * (run C).leaves ≤
      2 * 29 ^ (measureMu n (andCount C) (xorCount C))

end B2Hybrid205
