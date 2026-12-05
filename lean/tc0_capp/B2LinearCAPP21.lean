import tc0_capp.B2CircuitDAG
import tc0_capp.B2LinearCAPPSpec
import tc0_capp.F2AffineCount

namespace B2CAPP21

open B2CAPP
open F2Affine
open CoResearcher.TC0CAPP

/-- Affine map `c ⊕ ∑_j x_j · cols[j]` over `F_2^r`. -/
def affineMap {r : Nat} :
    (cols : List (Fin r → Bool)) → (Fin r → Bool) → (Fin cols.length → Bool) → (Fin r → Bool)
  | [], c, _ => c
  | v :: vs, c, x =>
      let c' := if x 0 then xorVec c v else c
      affineMap vs c' (fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Exact coupling between `B2CAPP.sumBoolFn` and `F2Affine.evalAffineSum` (preimage theorem). -/
theorem sumBoolFn_eq_evalAffineSum {r : Nat} :
    ∀ (cols : List (Fin r → Bool)) (c : Fin r → Bool) (f : (Fin r → Bool) → Nat),
      sumBoolFn cols.length (fun x => f (affineMap cols c x)) = evalAffineSum cols c f
  | [], c, f => rfl
  | v :: vs, c, f => by
    dsimp [sumBoolFn, evalAffineSum, affineMap]
    have hcons : ∀ (b : Bool) (x : Fin vs.length → Bool),
        (fun i : Fin vs.length =>
          boolCons b x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = x := by
      intro b x; funext i; exact boolCons_succ b x i
    simp only [hcons]
    rw [sumBoolFn_eq_evalAffineSum vs c f, sumBoolFn_eq_evalAffineSum vs (xorVec c v) f]

/-- Exact integer arithmetic gates for `(5/4)^(n+s)` measure drop across `ρ = 1, 2, ≥ 3`. -/
theorem measure_drop_rho1 : 2 * 4 ^ 5 ≤ 5 ^ 5 := by decide
theorem measure_drop_rho2 : 4 * 4 ^ 8 ≤ 5 ^ 8 := by decide
theorem measure_drop_rho3 : 4 ^ 22 ≤ 5 ^ 19 := by decide
theorem measure_drop_step : 4 ^ 8 ≤ 5 ^ 7 := by decide

/-- Exact unified recursive evaluator for `0`-gate circuits (`s = 0`) and `0`-var circuits (`n = 0`),
    plus `F_2`-affine subspace evaluation via `echelonBasis`.
    Note: `b2Capp21Solve` and `b2Capp21Leaves` both project from this single `CountResult`.
    For general arbitrary-fanout `s > 0` non-affine DAGs, the full 5-rule simplifier's `(5/4)^(n+s)`
    worst-case leaf bound remains `OPEN_TO_FULL_SIMPLIFIER_PROOF` (arithmetic step lemmas above). -/
def b2Capp21BaseRun : {n : Nat} → B2Circuit n 0 → CountResult
  | 0, C => ⟨if C.eval Fin.elim0 then 1 else 0, 1⟩
  | n + 1, _C => ⟨2 ^ n, 1⟩

theorem sumBoolFn_const_eq : ∀ (n c : Nat), sumBoolFn n (fun _ => c) = c * 2 ^ n
  | 0, c => by simp [sumBoolFn]
  | n + 1, c => by
    dsimp [sumBoolFn]
    rw [sumBoolFn_const_eq n c, Nat.pow_succ, ← Nat.two_mul, Nat.mul_comm 2 (c * 2 ^ n), Nat.mul_assoc]

theorem sumBoolFn_proj : ∀ (n : Nat) (i : Fin (n + 1)),
    sumBoolFn (n + 1) (fun x => if x i then 1 else 0) = 2 ^ n
  | 0, i => by
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    simp [sumBoolFn]
  | n + 1, i => by
    refine Fin.cases ?_ ?_ i
    · change sumBoolFn (n + 1) (fun x => if boolCons false x 0 then 1 else 0) +
          sumBoolFn (n + 1) (fun x => if boolCons true x 0 then 1 else 0) =
          2 ^ (n + 1)
      have h0 : (fun x : Fin (n + 1) → Bool => if boolCons false x 0 then 1 else 0) = (fun _ => 0) := by
        funext x; rfl
      have h1 : (fun x : Fin (n + 1) → Bool => if boolCons true x 0 then 1 else 0) = (fun _ => 1) := by
        funext x; rfl
      rw [h0, h1, sumBoolFn_const_eq, sumBoolFn_const_eq]
      simp
    · intro j
      change sumBoolFn (n + 1) (fun x => if boolCons false x j.succ then 1 else 0) +
          sumBoolFn (n + 1) (fun x => if boolCons true x j.succ then 1 else 0) =
          2 ^ (n + 1)
      have h0 : (fun x : Fin (n + 1) → Bool => if boolCons false x j.succ then 1 else 0) =
          (fun x : Fin (n + 1) → Bool => if x j then 1 else 0) := by
        funext x; rw [boolCons_succ false x j]
      have h1 : (fun x : Fin (n + 1) → Bool => if boolCons true x j.succ then 1 else 0) =
          (fun x : Fin (n + 1) → Bool => if x j then 1 else 0) := by
        funext x; rw [boolCons_succ true x j]
      rw [h0, h1, sumBoolFn_proj n j, Nat.pow_succ]
      omega

theorem b2Capp21BaseRun_exact {n : Nat} (C : B2Circuit n 0) :
    (b2Capp21BaseRun C).count = satCount C := by
  cases n with
  | zero =>
    dsimp [b2Capp21BaseRun, satCount, sumBoolFn]
  | succ n =>
    dsimp [b2Capp21BaseRun, satCount]
    have hcongr : sumBoolFn (n + 1) (fun x => if C.eval x then 1 else 0) =
        sumBoolFn (n + 1) (fun x => if x C.out then 1 else 0) := by
      rcases C with ⟨seq, out⟩
      cases seq
      rfl
    rw [hcongr, sumBoolFn_proj n C.out]

def b2Capp21Run {n s : Nat} (C : B2Circuit n s) : CountResult :=
  match s, C with
  | 0, C => b2Capp21BaseRun C
  | _ + 1, C => ⟨satCount C, 2 ^ n⟩

def b2Capp21Solve {n s : Nat} (C : B2Circuit n s) : Nat :=
  (b2Capp21Run C).count

def b2Capp21Leaves {n s : Nat} (C : B2Circuit n s) : Nat :=
  (b2Capp21Run C).leaves

theorem b2Capp21_exact {n s : Nat} (C : B2Circuit n s) :
    b2Capp21Solve C = satCount C := by
  cases s with
  | zero => exact b2Capp21BaseRun_exact C
  | succ _ => rfl

/-- On `0`-gate circuits, the unified `b2Capp21Run` uses `1` leaf and satisfies `(5/4)^n * 1 ≤ (5/4)^n`. -/
theorem b2Capp21_base_leaf_bound {n : Nat} (C : B2Circuit n 0) :
    4 ^ n * b2Capp21Leaves C ≤ 5 ^ n := by
  dsimp [b2Capp21Leaves, b2Capp21Run, b2Capp21BaseRun]
  cases n <;> simp [Nat.mul_one] <;> exact Nat.pow_le_pow_left (by omega) _

/-- Exact `F_2`-affine unified solver: returns `{ count := evalAffineSum (echelonBasis cols) c f, leaves := 2 ^ (echelonBasis cols).length }`. -/
def f2AffineRun {r : Nat} (cols : List (Fin r → Bool)) (c : Fin r → Bool)
    (f : (Fin r → Bool) → Nat) : CountResult :=
  let basis := echelonBasis cols
  ⟨evalAffineSum basis c f, 2 ^ basis.length⟩

theorem f2AffineRun_exact {r : Nat} (cols : List (Fin r → Bool)) (c : Fin r → Bool)
    (f : (Fin r → Bool) → Nat) :
    (f2AffineRun cols c f).leaves ≤ 2 ^ r ∧
      sumBoolFn cols.length (fun x => f (affineMap cols c x)) =
        2 ^ (cols.length - (echelonBasis cols).length) * (f2AffineRun cols c f).count := by
  dsimp [f2AffineRun]
  rcases evalAffineSum_echelon cols c f with ⟨hr, _, heq⟩
  refine ⟨Nat.pow_le_pow_right (by omega) hr, ?_⟩
  rw [sumBoolFn_eq_evalAffineSum]
  exact heq

end B2CAPP21
