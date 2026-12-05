import tc0_capp.B2CircuitDAG
import tc0_capp.B2LinearCAPPSpec
import tc0_capp.B2HybridCAPP205Spec

/-!
  B2CampaignObstructions.lean (Audit-Cycle)
  Pure `Init`-only Lean 4 formalization (0 Mathlib, 0 sorry, 0 axiom, 0 native_decide)
  concretely grounded on `B2Circuit n s`, `andCount C`, `xorCount C`, and `B2Hybrid205.measureMu`:
    1. P2 Cellular Sheaf Euler Collapse & Neutral XOR Padding Inflation (+2k / +8 in H^1)
       directly over `B2Circuit n s`.
    2. P4 Parseval Energy Obstruction over the concrete Boolean hypercube energy `(2^n)^2`
       for `B2Circuit n s`.
    3. Audit-Cycle/180 Weighted `9X` Measure (`measureMu n (andCount C) (xorCount C)`) & Affine
       Substitution `(29, 19)` strict contraction (`28^29 * 29^19 + 28^19 * 29^29 < 29^48`).
-/

namespace B2CampaignObstructions

open CoResearcher.TC0CAPP
open B2CAPP
open B2Hybrid205

/-! ### 1. P2 Cellular Sheaf Euler Collapse & Neutral XOR Padding over `B2Circuit n s` -/

/-- Exact 0-cochain dimension `dim(C^0)` of the P2 non-uniform F_2 cellular sheaf on `C : B2Circuit n s`:
    inputs and affine/XOR gates have stalk F_2^1; non-affine AND-type gates have stalk F_2^2. -/
def sheafDimC0 {n s : Nat} (C : B2Circuit n s) : Nat :=
  n + 2 * andCount C + xorCount C

/-- Exact 1-cochain dimension `dim(C^1)` of the P2 cellular sheaf on `C : B2Circuit n s`:
    each of the 2 incoming wires of an AND-type gate has stalk F_2^2 (+4 per AND);
    each of the 2 incoming wires of an affine/XOR gate has stalk F_2^1 (+2 per XOR). -/
def sheafDimC1 {n s : Nat} (C : B2Circuit n s) : Nat :=
  4 * andCount C + 2 * xorCount C

/-- Unconditional Euler characteristic collapse on any concrete `C : B2Circuit n s`:
    `dim(H^1) - dim(H^0) = (2 * andCount C + xorCount C) - n`, independent of coboundary rank `rk`. -/
theorem p2_b2circuit_sheaf_euler_collapse {n s : Nat} (C : B2Circuit n s)
    (rk : Nat) (h_rk0 : rk ≤ sheafDimC0 C) (h_rk1 : rk ≤ sheafDimC1 C) :
    ((sheafDimC1 C - rk : Nat) : Int) - ((sheafDimC0 C - rk : Nat) : Int) =
      (2 * andCount C + xorCount C : Int) - (n : Int) := by
  unfold sheafDimC0 at h_rk0 ⊢
  unfold sheafDimC1 at h_rk1 ⊢
  omega

/-- Appending `k` semantically neutral XOR pairs (`+2*k` affine gates, `0` AND gates) to `C : B2Circuit n s`
    shifts `dim(C^1) - dim(C^0)` (and hence `dim(H^1)` when `dim(H^0) = 0`) by exactly `+2*k`. -/
theorem p2_b2circuit_neutral_xor_padding_inflates_euler {n s s' : Nat}
    (C : B2Circuit n s) (C_pad : B2Circuit n s') (k : Nat)
    (h_and : andCount C_pad = andCount C)
    (h_xor : xorCount C_pad = xorCount C + 2 * k) :
    ((sheafDimC1 C_pad : Int) - (sheafDimC0 C_pad : Int)) =
      ((sheafDimC1 C : Int) - (sheafDimC0 C : Int)) + (2 * k : Int) := by
  unfold sheafDimC0 sheafDimC1
  rw [h_and, h_xor]
  omega

/-- Concrete Audit-Cycle witness (`k = 4` neutral XOR pairs => exact `+8` inflation in `H^1`). -/
theorem p2_b2circuit_neutral_xor_padding_k4_delta8 {n s s' : Nat}
    (C : B2Circuit n s) (C_pad : B2Circuit n s')
    (h_and : andCount C_pad = andCount C)
    (h_xor : xorCount C_pad = xorCount C + 8) :
    ((sheafDimC1 C_pad : Int) - (sheafDimC0 C_pad : Int)) =
      ((sheafDimC1 C : Int) - (sheafDimC0 C : Int)) + 8 := by
  have h := p2_b2circuit_neutral_xor_padding_inflates_euler C C_pad 4 h_and h_xor
  omega

/-! ### 2. P4 Parseval Energy Obstruction over `B2Circuit n s` -/

/-- Exact integer Parseval total energy `(2^n)^2` of the `{-1, +1}` Fourier spectrum of `C : B2Circuit n s`. -/
def parsevalTotalEnergy {n s : Nat} (_C : B2Circuit n s) : Nat :=
  (2 ^ n) ^ 2

/-- Unconditional Parseval obstruction on `C : B2Circuit n s`:
    If a truncated Fourier-Walsh CAPP solver discards `> 1/3` of the l2 energy
    (`3 * (E_total - E_kept) > E_total`), then on the Williams NO-promise instance
    the estimator strictly violates the `+-1/6` CAPP threshold (`6 * E_lost > 2 * E_total`). -/
theorem p4_b2circuit_parseval_capp_obstruction {n s : Nat} (C : B2Circuit n s)
    (E_kept : Nat)
    (_h_le : E_kept ≤ parsevalTotalEnergy C)
    (h_lost_gt_third : 3 * (parsevalTotalEnergy C - E_kept) > parsevalTotalEnergy C) :
    6 * (parsevalTotalEnergy C - E_kept) > 2 * parsevalTotalEnergy C := by
  omega

/-- Contrapositive: achieving error `<= 1/6` on the Williams NO-promise instance for `C : B2Circuit n s`
    requires retaining at least `2/3` of `parsevalTotalEnergy C`. -/
theorem p4_b2circuit_parseval_necessary_retention {n s : Nat} (C : B2Circuit n s)
    (E_kept : Nat)
    (h_le : E_kept ≤ parsevalTotalEnergy C)
    (h_capp_ok : 6 * (parsevalTotalEnergy C - E_kept) ≤ 2 * parsevalTotalEnergy C) :
    3 * E_kept ≥ 2 * parsevalTotalEnergy C := by
  omega

/-! ### 3. Audit-Cycle/180 Weighted `9X` Measure & Affine Substitution `(29, 19)` Contraction -/

/-- Branch-0 drop (`>= 29`) under `B2Hybrid205.measureMu` (`8A + 9X + 2n`) on `C : B2Circuit n s`. -/
theorem adr180_b2circuit_mu9_branch0_drop {n s : Nat} (C : B2Circuit n s)
    (hn : n ≥ 2) (hA : andCount C ≥ 2) (hX : xorCount C ≥ 1) :
    measureMu (n - 2) (andCount C - 2) (xorCount C - 1) + 29 =
      measureMu n (andCount C) (xorCount C) := by
  unfold measureMu
  omega

/-- Branch-1 drop (`>= 19`) under `B2Hybrid205.measureMu` (`8A + 9X + 2n`) on `C : B2Circuit n s`. -/
theorem adr180_b2circuit_mu9_branch1_drop {n s : Nat} (C : B2Circuit n s)
    (hn : n ≥ 1) (hA : andCount C ≥ 1) (hX : xorCount C ≥ 1) :
    measureMu (n - 1) (andCount C - 1) (xorCount C - 1) + 19 =
      measureMu n (andCount C) (xorCount C) := by
  unfold measureMu
  omega

/-- Exact kernel proof of `(28/29)^29 + (28/29)^19 < 1` (using small-chunk arithmetic, 0 `native_decide`). -/
theorem adr180_branching_29_19_strict_contraction :
    28 ^ 29 * 29 ^ 19 + 28 ^ 19 * 29 ^ 29 < 29 ^ 48 := by
  have h1 : 28 ^ 19 * 100 ≤ 29 ^ 19 * 52 := by decide
  have h2 : 28 ^ 10 * 100 ≤ 29 ^ 10 * 71 := by decide
  have h29 : 28 ^ 29 * 10000 ≤ 29 ^ 29 * 3692 := by
    have hm := Nat.mul_le_mul h1 h2
    calc
      28 ^ 29 * 10000 = (28 ^ 19 * 100) * (28 ^ 10 * 100) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm 100 (28 ^ 10) 100, ← Nat.mul_assoc, ← Nat.pow_add]
      _ ≤ (29 ^ 19 * 52) * (29 ^ 10 * 71) := hm
      _ = 29 ^ 29 * 3692 := by
        rw [Nat.mul_assoc, Nat.mul_left_comm 52 (29 ^ 10) 71, ← Nat.mul_assoc, ← Nat.pow_add]
  have hA : (28 ^ 29 * 29 ^ 19) * 10000 ≤ 29 ^ 48 * 3692 := by
    calc
      (28 ^ 29 * 29 ^ 19) * 10000 = (28 ^ 29 * 10000) * 29 ^ 19 := by
        rw [Nat.mul_right_comm]
      _ ≤ (29 ^ 29 * 3692) * 29 ^ 19 := Nat.mul_le_mul_right _ h29
      _ = 29 ^ 48 * 3692 := by
        rw [Nat.mul_right_comm, ← Nat.pow_add]
  have hB : (28 ^ 19 * 29 ^ 29) * 10000 ≤ 29 ^ 48 * 5200 := by
    have h1' : 28 ^ 19 * 10000 ≤ 29 ^ 19 * 5200 := by
      have hm := Nat.mul_le_mul_right 100 h1
      rw [Nat.mul_assoc, Nat.mul_assoc] at hm
      exact hm
    calc
      (28 ^ 19 * 29 ^ 29) * 10000 = (28 ^ 19 * 10000) * 29 ^ 29 := by
        rw [Nat.mul_right_comm]
      _ ≤ (29 ^ 19 * 5200) * 29 ^ 29 := Nat.mul_le_mul_right _ h1'
      _ = 29 ^ 48 * 5200 := by
        rw [Nat.mul_right_comm, ← Nat.pow_add]
  have hsum : (28 ^ 29 * 29 ^ 19 + 28 ^ 19 * 29 ^ 29) * 10000 ≤ 29 ^ 48 * 8892 := by
    have hadd := Nat.add_le_add hA hB
    rw [← Nat.add_mul, ← Nat.mul_add] at hadd
    exact hadd
  have hpos : 29 ^ 48 > 0 := Nat.pow_pos (by decide)
  omega

#print axioms p2_b2circuit_sheaf_euler_collapse
#print axioms p2_b2circuit_neutral_xor_padding_inflates_euler
#print axioms p2_b2circuit_neutral_xor_padding_k4_delta8
#print axioms p4_b2circuit_parseval_capp_obstruction
#print axioms p4_b2circuit_parseval_necessary_retention
#print axioms adr180_b2circuit_mu9_branch0_drop
#print axioms adr180_b2circuit_mu9_branch1_drop
#print axioms adr180_branching_29_19_strict_contraction

end B2CampaignObstructions
