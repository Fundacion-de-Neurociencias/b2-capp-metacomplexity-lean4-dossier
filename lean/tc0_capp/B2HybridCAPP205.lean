import tc0_capp.B2CircuitDAG
import tc0_capp.B2LinearCAPPSpec
import tc0_capp.F2AffineCountSpec
import tc0_capp.F2AffineCount
import tc0_capp.B2LinearCAPP21
import tc0_capp.B2HybridCAPP205Spec
import tc0_capp.B2WeightedLocal
import tc0_capp.B2WeightedLocal6Case
import tc0_capp.B2WeightedLocal6Bound

namespace B2Hybrid205

open CoResearcher.TC0CAPP
open B2CAPP
open F2Affine
open B2CAPP21
open B2Weighted
open B2Weighted6Case
open B2Weighted6Bound

/-! ### Affine Form Algebra over `F_2^n` -/

def dotBool {n : Nat} (a x : Fin n → Bool) : Bool :=
  let rec go : (k : Nat) → k ≤ n → Bool
    | 0, _ => false
    | k + 1, hk => xor (go k (by omega)) (a ⟨k, hk⟩ && x ⟨k, hk⟩)
  go n (Nat.le_refl n)

theorem dotBool_xorVec {n : Nat} (a u v : Fin n → Bool) :
    dotBool a (xorVec u v) = xor (dotBool a u) (dotBool a v) := by
  unfold dotBool
  suffices h : ∀ (k : Nat) (hk : k ≤ n),
      dotBool.go a (xorVec u v) k hk = xor (dotBool.go a u k hk) (dotBool.go a v k hk) from
    h n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [dotBool.go, xorVec]
    rw [ih (by omega)]
    cases dotBool.go a u k (by omega) <;> cases dotBool.go a v k (by omega) <;>
      cases a ⟨k, hk⟩ <;> cases u ⟨k, hk⟩ <;> cases v ⟨k, hk⟩ <;> rfl

theorem affine_op_decomp (op : Bool → Bool → Bool) (haff : isAndType op = false) (a b : Bool) :
    op a b =
      xor (op false false)
        (xor (if xor (op false false) (op true false) then a else false)
             (if xor (op false false) (op false true) then b else false)) := by
  cases a <;> cases b <;> cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    simp_all [isAndType]

/-- Extract affine form `(mask, c0)` for any wire `w` when all gates `< w` are affine. -/
def wireAffineForm {n : Nat} : ∀ {s : Nat}, B2WireSeq n s → Fin (n + s) → (Fin n → Bool) × Bool
  | 0, .nil _, w => (fun i => i == w, false)
  | s + 1, .cons prev g, w =>
    if h : w.val < n + s then
      wireAffineForm prev ⟨w.val, h⟩
    else
      let (mL, cL) := wireAffineForm prev g.left
      let (mR, cR) := wireAffineForm prev g.right
      let useL := xor (g.op false false) (g.op true false)
      let useR := xor (g.op false false) (g.op false true)
      (fun i => xor (if useL then mL i else false) (if useR then mR i else false),
       xor (g.op false false) (xor (if useL then cL else false) (if useR then cR else false)))

theorem dotBool_ite_xor {n : Nat} (useL useR : Bool) (mL mR x : Fin n → Bool) :
    dotBool (fun i => xor (if useL then mL i else false) (if useR then mR i else false)) x =
      xor (if useL then dotBool mL x else false) (if useR then dotBool mR x else false) := by
  unfold dotBool
  suffices h : ∀ (k : Nat) (hk : k ≤ n),
      dotBool.go (fun i => xor (if useL then mL i else false) (if useR then mR i else false)) x k hk =
        xor (if useL then dotBool.go mL x k hk else false) (if useR then dotBool.go mR x k hk else false) from
    h n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => cases useL <;> cases useR <;> rfl
  | succ k ih =>
    dsimp [dotBool.go]
    rw [ih (by omega)]
    cases useL <;> cases useR <;>
      cases dotBool.go mL x k (by omega) <;> cases dotBool.go mR x k (by omega) <;>
      cases mL ⟨k, hk⟩ <;> cases mR ⟨k, hk⟩ <;> cases x ⟨k, hk⟩ <;> rfl

theorem dotBool_eq_singleton {n : Nat} (w : Fin n) (x : Fin n → Bool) :
    dotBool (fun i => i == w) x = x w := by
  unfold dotBool
  suffices h : ∀ (k : Nat) (hk : k ≤ n),
      dotBool.go (fun i => i == w) x k hk = if w.val < k then x w else false by
    simpa [w.isLt] using h n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => simp [dotBool.go]
  | succ k ih =>
    dsimp [dotBool.go]
    rw [ih (by omega)]
    by_cases hwk : w.val < k
    · have hne : (⟨k, hk⟩ : Fin n) ≠ w := fun heq => by
        have hval : k = w.val := congrArg Fin.val heq
        omega
      have hlt : w.val < k + 1 := by omega
      simp [hwk, hlt, beq_false_of_ne hne]
    · by_cases heq : w.val = k
      · have hfin : (⟨k, hk⟩ : Fin n) = w := Fin.ext heq.symm
        have hlt : w.val < k + 1 := by omega
        subst hfin
        simp [hwk, hlt]
      · have hne : (⟨k, hk⟩ : Fin n) ≠ w := fun h => heq (congrArg Fin.val h).symm
        have hnot : ¬ (w.val < k + 1) := by omega
        simp [hwk, hnot, beq_false_of_ne hne]

theorem evalWireSeq_eq_affineForm {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s), andCountSeq seq = 0 →
      ∀ (x : Fin n → Bool) (w : Fin (n + s)),
        evalWireSeq seq x w =
          let (m, c0) := wireAffineForm seq w
          xor c0 (dotBool m x)
  | 0, .nil _, _, x, w => by
    dsimp [evalWireSeq, wireAffineForm]
    rw [dotBool_eq_singleton]
    simp
  | s + 1, .cons prev g, hzero, x, w => by
    simp only [andCountSeq] at hzero
    have hprev : andCountSeq prev = 0 := by omega
    have haff : isAndType g.op = false := by
      cases h : isAndType g.op <;> simp_all
    by_cases hlt : w.val < n + s
    · simp only [evalWireSeq, wireAffineForm, hlt, ↓reduceDIte]
      exact evalWireSeq_eq_affineForm prev hprev x ⟨w.val, hlt⟩
    · simp only [evalWireSeq, wireAffineForm, hlt, ↓reduceDIte]
      rw [evalWireSeq_eq_affineForm prev hprev x g.left,
          evalWireSeq_eq_affineForm prev hprev x g.right,
          affine_op_decomp g.op haff, dotBool_ite_xor]
      rcases wireAffineForm prev g.left with ⟨mL, cL⟩
      rcases wireAffineForm prev g.right with ⟨mR, cR⟩
      dsimp
      cases cL <;> cases cR <;>
        cases dotBool mL x <;> cases dotBool mR x <;>
        cases g.op false false <;> cases g.op true false <;> cases g.op false true <;> rfl

/-- Evaluate `evalAffineSum cols c (fun y => if xor c0 (dotBool m y) then 1 else 0)` in `1` leaf! -/
def evalAffineLinearForm {n : Nat} (cols : List (Fin n → Bool)) (c : Fin n → Bool)
    (m : Fin n → Bool) (c0 : Bool) : Nat :=
  match extractFirst (fun v => dotBool m v) cols with
  | none => if xor c0 (dotBool m c) then 2 ^ cols.length else 0
  | some _ => 2 ^ (cols.length - 1)

theorem evalAffineSum_linear_none {n : Nat} :
    ∀ (cols : List (Fin n → Bool)) (c m : Fin n → Bool) (c0 : Bool),
      (∀ v ∈ cols, dotBool m v = false) →
      evalAffineSum cols c (fun y => if xor c0 (dotBool m y) then 1 else 0) =
        if xor c0 (dotBool m c) then 2 ^ cols.length else 0
  | [], c, m, c0, _ => by simp [evalAffineSum]
  | v :: vs, c, m, c0, hnone => by
    dsimp [evalAffineSum]
    have hv : dotBool m v = false := hnone v List.mem_cons_self
    have hvs : ∀ u ∈ vs, dotBool m u = false := fun u hu => hnone u (List.mem_cons_of_mem _ hu)
    rw [evalAffineSum_linear_none vs c m c0 hvs]
    rw [evalAffineSum_linear_none vs (xorVec c v) m c0 hvs]
    have hdot : dotBool m (xorVec c v) = dotBool m c := by
      rw [dotBool_xorVec, hv]; cases dotBool m c <;> rfl
    rw [hdot]
    cases xor c0 (dotBool m c) <;> simp [Nat.pow_succ, Nat.mul_two]

theorem evalAffineSum_flip_const {n : Nat} :
    ∀ (cols : List (Fin n → Bool)) (c m : Fin n → Bool) (c0 : Bool),
      evalAffineSum cols c (fun y => if xor c0 (dotBool m y) then 1 else 0) +
      evalAffineSum cols c (fun y => if xor (!c0) (dotBool m y) then 1 else 0) =
        2 ^ cols.length
  | [], c, m, c0 => by
    dsimp [evalAffineSum]
    cases c0 <;> cases dotBool m c <;> simp
  | v :: vs, c, m, c0 => by
    dsimp [evalAffineSum]
    have h1 := evalAffineSum_flip_const vs c m c0
    have h2 := evalAffineSum_flip_const vs (xorVec c v) m c0
    rw [Nat.pow_succ]; omega

theorem xorVec_comm_assoc {n : Nat} (a b c : Fin n → Bool) :
    xorVec (xorVec a b) c = xorVec (xorVec a c) b := by
  funext i; dsimp [xorVec]
  cases a i <;> cases b i <;> cases c i <;> rfl

theorem evalAffineSum_translate {n : Nat} :
    ∀ (vs : List (Fin n → Bool)) (c piv : Fin n → Bool) (f : (Fin n → Bool) → Nat),
      evalAffineSum vs (xorVec c piv) f = evalAffineSum vs c (fun y => f (xorVec y piv))
  | [], _, _, _ => rfl
  | v :: vs, c, piv, f => by
    dsimp [evalAffineSum]
    rw [evalAffineSum_translate vs c piv f]
    rw [xorVec_comm_assoc c piv v, evalAffineSum_translate vs (xorVec c v) piv f]

theorem extractFirst_nonempty {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {piv : α} {rest : List α},
      extractFirst p xs = some (piv, rest) → xs.length ≥ 1
  | [], _, _, h => by simp [extractFirst] at h
  | _ :: _, _, _, _ => by simp

theorem evalAffineSum_linear_some {n : Nat} :
    ∀ (cols : List (Fin n → Bool)) (c m : Fin n → Bool) (c0 : Bool)
      (piv : Fin n → Bool) (rest : List (Fin n → Bool)),
      extractFirst (fun v => dotBool m v) cols = some (piv, rest) →
      evalAffineSum cols c (fun y => if xor c0 (dotBool m y) then 1 else 0) =
        2 ^ (cols.length - 1)
  | [], _, _, _, _, _, h => by simp [extractFirst] at h
  | v :: vs, c, m, c0, piv, rest, h => by
    dsimp [extractFirst] at h
    by_cases hv : dotBool m v = true
    · simp [hv] at h
      rcases h with ⟨hpiv, rfl⟩
      subst hpiv
      dsimp [evalAffineSum]
      rw [evalAffineSum_translate]
      have hsub : (fun y : Fin n → Bool => if xor c0 (dotBool m (xorVec y v)) then 1 else 0) =
          (fun y : Fin n → Bool => if xor (!c0) (dotBool m y) then 1 else 0) := by
        funext y
        rw [dotBool_xorVec, hv]
        cases c0 <;> cases dotBool m y <;> rfl
      rw [hsub, evalAffineSum_flip_const]
    · have hv_false : dotBool m v = false := by
        cases h0 : dotBool m v <;> simp_all
      simp [hv_false] at h
      cases hex : extractFirst (fun v => dotBool m v) vs with
      | none => simp [hex] at h
      | some p =>
        rcases p with ⟨piv', ys⟩
        have hlen := extractFirst_nonempty hex
        dsimp [evalAffineSum]
        rw [evalAffineSum_linear_some vs c m c0 piv' ys hex]
        rw [evalAffineSum_linear_some vs (xorVec c v) m c0 piv' ys hex]
        have hvs : vs.length = (vs.length - 1) + 1 := by omega
        rw [hvs, Nat.pow_succ, Nat.mul_two, Nat.add_sub_cancel]

theorem extractFirst_none_mem {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, extractFirst p xs = none → ∀ v ∈ xs, p v = false
  | [], _, _, hv => by simp at hv
  | x :: xs, h, v, hv => by
    dsimp [extractFirst] at h
    by_cases hx : p x = true
    · simp [hx] at h
    · have hxf : p x = false := by cases h0 : p x <;> simp_all
      simp [hxf] at h
      cases h2 : extractFirst p xs with
      | none =>
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact hxf
        · exact extractFirst_none_mem h2 v hmem
      | some p' => simp [h2] at h

theorem evalAffineLinearForm_eq {n : Nat} (cols : List (Fin n → Bool)) (c m : Fin n → Bool) (c0 : Bool) :
    evalAffineLinearForm cols c m c0 =
      evalAffineSum cols c (fun y => if xor c0 (dotBool m y) then 1 else 0) := by
  unfold evalAffineLinearForm
  cases hex : extractFirst (fun v => dotBool m v) cols with
  | none =>
    exact (evalAffineSum_linear_none cols c m c0 (extractFirst_none_mem hex)).symm
  | some p =>
    rcases p with ⟨piv, rest⟩
    exact (evalAffineSum_linear_some cols c m c0 piv rest hex).symm

/-! ### Motor 1 (`b2AffineAndRun`): First-AND-Gate Affine Pivoting -/

def firstAndLeftForm {n : Nat} : ∀ {s : Nat}, B2WireSeq n s → (Fin n → Bool) × Bool
  | 0, .nil _ => (fun _ => false, false)
  | _ + 1, .cons prev g =>
    if andCountSeq prev = 0 then wireAffineForm prev g.left else firstAndLeftForm prev

def fixFirstAndSeq {n : Nat} : ∀ {s : Nat}, B2WireSeq n s → Bool → B2WireSeq n s
  | 0, .nil _, _ => .nil n
  | _ + 1, .cons prev g, b =>
    if andCountSeq prev = 0 then
      .cons prev ⟨fun _ r => g.op b r, g.left, g.right⟩
    else
      .cons (fixFirstAndSeq prev b) g

theorem isAndType_fixLeft (op : Bool → Bool → Bool) (b : Bool) :
    isAndType (fun _ r => op b r) = false := by
  dsimp [isAndType]
  cases b <;> cases op false false <;> cases op false true <;>
    cases op true false <;> cases op true true <;> rfl

theorem andCountSeq_fixFirstAnd {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s) (b : Bool),
      andCountSeq seq ≥ 1 →
      andCountSeq (fixFirstAndSeq seq b) + 1 = andCountSeq seq
  | 0, .nil _, _, h => by simp [andCountSeq] at h
  | _ + 1, .cons prev g, b, h => by
    simp only [fixFirstAndSeq, andCountSeq]
    by_cases hp : andCountSeq prev = 0
    · simp only [hp, ↓reduceIte, andCountSeq, isAndType_fixLeft]
      simp only [andCountSeq] at h
      have hg : isAndType g.op = true := by
        cases hg0 : isAndType g.op <;> simp_all
      simp [hp, hg]
    · simp only [hp, ↓reduceIte, andCountSeq]
      have hp1 : andCountSeq prev ≥ 1 := by omega
      have ih := andCountSeq_fixFirstAnd prev b hp1
      omega

theorem evalWireSeq_fixFirstAnd {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s) (b : Bool) (x : Fin n → Bool),
      andCountSeq seq ≥ 1 →
      (let (m, c0) := firstAndLeftForm seq; xor c0 (dotBool m x) = b) →
      ∀ w : Fin (n + s), evalWireSeq (fixFirstAndSeq seq b) x w = evalWireSeq seq x w
  | 0, .nil _, _, _, h, _, _ => by simp [andCountSeq] at h
  | s + 1, .cons prev g, b, x, h, hform, w => by
    by_cases hp : andCountSeq prev = 0
    · simp only [firstAndLeftForm, hp, ↓reduceIte] at hform
      have hleft : evalWireSeq prev x g.left = b := by
        rw [evalWireSeq_eq_affineForm prev hp x g.left]
        exact hform
      simp only [fixFirstAndSeq, hp, ↓reduceIte]
      by_cases hlt : w.val < n + s
      · simp only [evalWireSeq, hlt, ↓reduceDIte]
      · simp only [evalWireSeq, hlt, ↓reduceDIte, hleft]
    · simp only [firstAndLeftForm, hp, ↓reduceIte] at hform
      have hp1 : andCountSeq prev ≥ 1 := by omega
      have ih := evalWireSeq_fixFirstAnd prev b x hp1 hform
      simp only [fixFirstAndSeq, hp, ↓reduceIte]
      by_cases hlt : w.val < n + s
      · simp only [evalWireSeq, hlt, ↓reduceDIte, ih ⟨w.val, hlt⟩]
      · simp only [evalWireSeq, hlt, ↓reduceDIte, ih g.left, ih g.right]

theorem evalAffineSum_extractFirst_dot {n : Nat} :
    ∀ (cols : List (Fin n → Bool)) (c m piv : Fin n → Bool) (rest : List (Fin n → Bool))
      (f : (Fin n → Bool) → Nat),
      extractFirst (fun v => dotBool m v) cols = some (piv, rest) →
      let tail := rest.map (fun v => if dotBool m v then xorVec v piv else v)
      evalAffineSum cols c f =
        evalAffineSum tail c f + evalAffineSum tail (xorVec c piv) f := by
  intro cols c m piv rest f h
  induction cols generalizing c piv rest with
  | nil => simp [extractFirst] at h
  | cons v vs ih =>
    dsimp [extractFirst] at h
    by_cases hv : dotBool m v = true
    · simp [hv] at h
      rcases h with ⟨rfl, rfl⟩
      dsimp [evalAffineSum]
      clear ih
      induction vs generalizing c with
      | nil => rfl
      | cons u us ihu =>
        dsimp [List.map, evalAffineSum]
        by_cases hu : dotBool m u = true
        · simp only [hu, ↓reduceIte]
          have h1 := ihu c
          have h2 := ihu (xorVec c u)
          have h3 : xorVec (xorVec c v) (xorVec u v) = xorVec c u := by
            funext i; dsimp [xorVec]
            cases c i <;> cases v i <;> cases u i <;> rfl
          have h4 : xorVec c (xorVec u v) = xorVec (xorVec c u) v := by
            funext i; dsimp [xorVec]
            cases c i <;> cases v i <;> cases u i <;> rfl
          rw [h3, h4, xorVec_comm_assoc c v u]
          omega
        · have huf : dotBool m u = false := by cases h0 : dotBool m u <;> simp_all
          simp only [huf, Bool.false_eq_true, ↓reduceIte]
          have h1 := ihu c
          have h2 := ihu (xorVec c u)
          rw [xorVec_comm_assoc c v u]
          omega
    · have hvf : dotBool m v = false := by cases h0 : dotBool m v <;> simp_all
      simp [hvf] at h
      cases hex : extractFirst (fun v => dotBool m v) vs with
      | none => simp [hex] at h
      | some p =>
        rcases p with ⟨piv', ys⟩
        simp [hex] at h
        rcases h with ⟨rfl, rfl⟩
        dsimp [List.map, evalAffineSum]
        simp only [hvf, Bool.false_eq_true, ↓reduceIte]
        rw [ih c piv' ys hex, ih (xorVec c v) piv' ys hex, xorVec_comm_assoc c v piv']
        omega

theorem tail_dotBool_false {n : Nat} (m piv : Fin n → Bool) (hpiv : dotBool m piv = true)
    (rest : List (Fin n → Bool)) :
    ∀ u ∈ rest.map (fun v => if dotBool m v then xorVec v piv else v), dotBool m u = false := by
  intro u hu
  rw [List.mem_map] at hu
  rcases hu with ⟨v, _, rfl⟩
  by_cases hv : dotBool m v = true
  · simp [hv, dotBool_xorVec, hpiv]
  · cases h0 : dotBool m v <;> simp_all

theorem extractFirst_some_true {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {piv : α} {rest : List α},
      extractFirst p xs = some (piv, rest) → p piv = true
  | [], _, _, h => by simp [extractFirst] at h
  | x :: xs, piv, rest, h => by
    dsimp [extractFirst] at h
    by_cases hx : p x = true
    · simp [hx] at h; rcases h with ⟨rfl, _⟩; exact hx
    · have hxf : p x = false := by cases h0 : p x <;> simp_all
      simp [hxf] at h
      cases hex : extractFirst p xs with
      | none => simp [hex] at h
      | some q =>
        rcases q with ⟨piv', ys⟩
        simp [hex] at h
        rcases h with ⟨rfl, _⟩
        exact extractFirst_some_true hex

theorem evalAffineSum_subspace_const_congr {n : Nat} :
    ∀ (cols : List (Fin n → Bool)) (c m : Fin n → Bool) (c0 b : Bool)
      (f g : (Fin n → Bool) → Nat),
      (∀ v ∈ cols, dotBool m v = false) →
      xor c0 (dotBool m c) = b →
      (∀ y, xor c0 (dotBool m y) = b → f y = g y) →
      evalAffineSum cols c f = evalAffineSum cols c g
  | [], c, m, c0, b, f, g, _, hc, hfg => hfg c hc
  | v :: vs, c, m, c0, b, f, g, hcols, hc, hfg => by
    dsimp [evalAffineSum]
    have hv := hcols v List.mem_cons_self
    have hvs : ∀ u ∈ vs, dotBool m u = false := fun u hu => hcols u (List.mem_cons_of_mem _ hu)
    have hc' : xor c0 (dotBool m (xorVec c v)) = b := by
      rw [dotBool_xorVec, hv]; simpa [Bool.xor_false] using hc
    rw [evalAffineSum_subspace_const_congr vs c m c0 b f g hvs hc hfg]
    rw [evalAffineSum_subspace_const_congr vs (xorVec c v) m c0 b f g hvs hc' hfg]

/-- Motor 1 recursive affine-AND runner returning a single unified `CountResult`. -/
def b2AffineAndAux {n s : Nat} (fuel : Nat) (cols : List (Fin n → Bool)) (c : Fin n → Bool)
    (C : B2Circuit n s) : CountResult :=
  match fuel with
  | 0 => ⟨evalAffineSum cols c (fun y => if C.eval y then 1 else 0), 1⟩
  | fuel' + 1 =>
    if _h : andCount C = 0 then
      let (m, c0) := wireAffineForm C.seq C.out
      ⟨evalAffineLinearForm cols c m c0, 1⟩
    else
      let (m, c0) := firstAndLeftForm C.seq
      let b0 := xor c0 (dotBool m c)
      match extractFirst (fun v => dotBool m v) cols with
      | none =>
        let C0 : B2Circuit n s := ⟨fixFirstAndSeq C.seq b0, C.out⟩
        b2AffineAndAux fuel' cols c C0
      | some (piv, rest) =>
        let tail := rest.map (fun v => if dotBool m v then xorVec v piv else v)
        let C0 : B2Circuit n s := ⟨fixFirstAndSeq C.seq b0, C.out⟩
        let C1 : B2Circuit n s := ⟨fixFirstAndSeq C.seq (!b0), C.out⟩
        let r0 := b2AffineAndAux fuel' tail c C0
        let r1 := b2AffineAndAux fuel' tail (xorVec c piv) C1
        ⟨r0.count + r1.count, r0.leaves + r1.leaves⟩

theorem b2AffineAndAux_sound_and_leaves {n s : Nat} :
    ∀ (fuel : Nat) (cols : List (Fin n → Bool)) (c : Fin n → Bool) (C : B2Circuit n s),
      andCount C ≤ fuel →
      (b2AffineAndAux fuel cols c C).count =
        evalAffineSum cols c (fun y => if C.eval y then 1 else 0) ∧
      (b2AffineAndAux fuel cols c C).leaves ≤ 2 ^ (andCount C)
  | 0, cols, c, C, hfuel => by
    have h0 : andCount C = 0 := by omega
    refine ⟨rfl, Nat.one_le_pow _ _ (by omega)⟩
  | fuel' + 1, cols, c, C, hfuel => by
    dsimp [b2AffineAndAux]
    by_cases hz : andCount C = 0
    · simp only [hz, ↓reduceIte]
      refine ⟨?_, by simp [hz]⟩
      rw [evalAffineLinearForm_eq]
      congr 1; funext y
      have hev := evalWireSeq_eq_affineForm C.seq hz y C.out
      simp [B2Circuit.eval, hev]
    · simp only [hz, ↓reduceIte]
      have hpos : andCountSeq C.seq ≥ 1 := by dsimp [andCount] at hz; omega
      cases hex : extractFirst (fun v => dotBool (firstAndLeftForm C.seq).1 v) cols with
      | none =>
        simp only []
        have hnone := extractFirst_none_mem hex
        have hdrop : andCount ⟨fixFirstAndSeq C.seq (xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c)), C.out⟩ + 1 = andCount C :=
          andCountSeq_fixFirstAnd C.seq _ hpos
        have hfuel' : andCount ⟨fixFirstAndSeq C.seq (xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c)), C.out⟩ ≤ fuel' := by omega
        have ih := b2AffineAndAux_sound_and_leaves fuel' cols c _ hfuel'
        refine ⟨?_, ?_⟩
        · rw [ih.1]
          refine evalAffineSum_subspace_const_congr cols c (firstAndLeftForm C.seq).1 (firstAndLeftForm C.seq).2
            (xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c)) _ _ hnone rfl ?_
          intro y hy
          have hev := evalWireSeq_fixFirstAnd C.seq _ y hpos hy C.out
          simp [B2Circuit.eval, hev]
          rfl
        · have hle : 2 ^ (andCount C - 1) ≤ 2 ^ (andCount C) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hsub : andCount ⟨fixFirstAndSeq C.seq (xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c)), C.out⟩ = andCount C - 1 := by omega
          exact Nat.le_trans ih.2 (by rw [hsub]; exact hle)
      | some p =>
        rcases p with ⟨piv, rest⟩
        simp only []
        have hpiv : dotBool (firstAndLeftForm C.seq).1 piv = true := extractFirst_some_true hex
        have htail := tail_dotBool_false (firstAndLeftForm C.seq).1 piv hpiv rest
        have hdrop0 := andCountSeq_fixFirstAnd C.seq (xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c)) hpos
        have hdrop1 := andCountSeq_fixFirstAnd C.seq (!(xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c))) hpos
        have hfuel0 : andCount ⟨fixFirstAndSeq C.seq (xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c)), C.out⟩ ≤ fuel' := by
          dsimp [andCount] at *; omega
        have hfuel1 : andCount ⟨fixFirstAndSeq C.seq (!(xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c))), C.out⟩ ≤ fuel' := by
          dsimp [andCount] at *; omega
        have ih0 := b2AffineAndAux_sound_and_leaves fuel'
          (rest.map fun v => if dotBool (firstAndLeftForm C.seq).1 v then xorVec v piv else v) c
          ⟨fixFirstAndSeq C.seq (xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c)), C.out⟩ hfuel0
        have ih1 := b2AffineAndAux_sound_and_leaves fuel'
          (rest.map fun v => if dotBool (firstAndLeftForm C.seq).1 v then xorVec v piv else v) (xorVec c piv)
          ⟨fixFirstAndSeq C.seq (!(xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c))), C.out⟩ hfuel1
        refine ⟨?_, ?_⟩
        · rw [ih0.1, ih1.1]
          have hc0 : evalAffineSum (rest.map fun v => if dotBool (firstAndLeftForm C.seq).1 v then xorVec v piv else v) c
              (fun y => if (⟨fixFirstAndSeq C.seq (xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c)), C.out⟩ : B2Circuit n s).eval y then 1 else 0) =
              evalAffineSum (rest.map fun v => if dotBool (firstAndLeftForm C.seq).1 v then xorVec v piv else v) c
              (fun y => if C.eval y then 1 else 0) := by
            refine evalAffineSum_subspace_const_congr _ c (firstAndLeftForm C.seq).1 (firstAndLeftForm C.seq).2 _ _ _ htail rfl ?_
            intro y hy
            have hev := evalWireSeq_fixFirstAnd C.seq _ y hpos hy C.out
            simp [B2Circuit.eval, hev]
            rfl
          have hdot1 : xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 (xorVec c piv)) =
              !(xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c)) := by
            rw [dotBool_xorVec, hpiv]
            cases (firstAndLeftForm C.seq).2 <;> cases dotBool (firstAndLeftForm C.seq).1 c <;> rfl
          have hc1 : evalAffineSum (rest.map fun v => if dotBool (firstAndLeftForm C.seq).1 v then xorVec v piv else v) (xorVec c piv)
              (fun y => if (⟨fixFirstAndSeq C.seq (!(xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c))), C.out⟩ : B2Circuit n s).eval y then 1 else 0) =
              evalAffineSum (rest.map fun v => if dotBool (firstAndLeftForm C.seq).1 v then xorVec v piv else v) (xorVec c piv)
              (fun y => if C.eval y then 1 else 0) := by
            refine evalAffineSum_subspace_const_congr _ (xorVec c piv) (firstAndLeftForm C.seq).1 (firstAndLeftForm C.seq).2 _ _ _ htail hdot1 ?_
            intro y hy
            have hev := evalWireSeq_fixFirstAnd C.seq _ y hpos hy C.out
            simp [B2Circuit.eval, hev]
            rfl
          rw [hc0, hc1, ← evalAffineSum_extractFirst_dot cols c (firstAndLeftForm C.seq).1 piv rest _ hex]
        · have hA : andCount C = (andCount C - 1) + 1 := by omega
          have hl0 : (b2AffineAndAux fuel' (rest.map fun v => if dotBool (firstAndLeftForm C.seq).1 v then xorVec v piv else v) c
              ⟨fixFirstAndSeq C.seq (xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c)), C.out⟩).leaves ≤ 2 ^ (andCount C - 1) := by
            have heq : andCount ⟨fixFirstAndSeq C.seq (xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c)), C.out⟩ = andCount C - 1 := by
              dsimp [andCount] at *; omega
            rw [← heq]; exact ih0.2
          have hl1 : (b2AffineAndAux fuel' (rest.map fun v => if dotBool (firstAndLeftForm C.seq).1 v then xorVec v piv else v) (xorVec c piv)
              ⟨fixFirstAndSeq C.seq (!(xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c))), C.out⟩).leaves ≤ 2 ^ (andCount C - 1) := by
            have heq : andCount ⟨fixFirstAndSeq C.seq (!(xor (firstAndLeftForm C.seq).2 (dotBool (firstAndLeftForm C.seq).1 c))), C.out⟩ = andCount C - 1 := by
              dsimp [andCount] at *; omega
            rw [← heq]; exact ih1.2
          calc
            _ ≤ 2 ^ (andCount C - 1) + 2 ^ (andCount C - 1) := Nat.add_le_add hl0 hl1
            _ = 2 ^ ((andCount C - 1) + 1) := by rw [Nat.pow_succ]; omega
            _ = 2 ^ andCount C := by rw [← hA]

/-- Standard basis vector `e_i` over `Fin n → Bool`. -/
def stdBasisVec (n : Nat) (i : Fin n) : Fin n → Bool :=
  fun j => j == i

def shiftBasisVec {n : Nat} (v : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun j => if _h : j.val = 0 then false else v ⟨j.val - 1, by have := j.isLt; omega⟩

def stdBasisCols : (n : Nat) → List (Fin n → Bool)
  | 0 => []
  | n + 1 => (fun j => j.val == 0) :: (stdBasisCols n).map shiftBasisVec

theorem evalAffineSum_map_shift {n : Nat} :
    ∀ (cols : List (Fin n → Bool)) (c : Fin (n + 1) → Bool) (f : (Fin (n + 1) → Bool) → Nat),
      evalAffineSum (cols.map shiftBasisVec) c f =
        evalAffineSum cols (fun i => c i.succ) (fun y => f (boolCons (c 0) y))
  | [], c, f => by
    dsimp [List.map, evalAffineSum]
    congr 1; funext j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro i; rw [boolCons_succ (c 0) (fun k => c k.succ) i]
  | v :: vs, c, f => by
    dsimp [List.map, evalAffineSum]
    rw [evalAffineSum_map_shift vs c f]
    have h0 : (xorVec c (shiftBasisVec v)) 0 = c 0 := by
      simp [xorVec, shiftBasisVec]
    have hsucc : (fun i : Fin n => (xorVec c (shiftBasisVec v)) i.succ) =
        xorVec (fun i => c i.succ) v := by
      funext i; simp [xorVec, shiftBasisVec]
    rw [evalAffineSum_map_shift vs (xorVec c (shiftBasisVec v)) f]
    have hcongr : (fun y => f (boolCons ((xorVec c (shiftBasisVec v)) 0) y)) =
        (fun y => f (boolCons (c 0) y)) := by
      funext y; rw [h0]
    rw [hcongr, hsucc]

theorem evalAffineSum_stdBasisCols :
    ∀ (n : Nat) (f : (Fin n → Bool) → Nat),
      evalAffineSum (stdBasisCols n) (fun _ => false) f = sumBoolFn n f
  | 0, f => by
    dsimp [stdBasisCols, evalAffineSum, sumBoolFn]
    congr 1; funext i; exact Fin.elim0 i
  | n + 1, f => by
    dsimp [stdBasisCols, evalAffineSum]
    rw [evalAffineSum_map_shift, evalAffineSum_map_shift]
    have hc0 : (fun i : Fin n => (xorVec (fun _ => false) (fun j : Fin (n + 1) => j.val == 0)) i.succ) =
        fun _ => false := by
      funext i; simp [xorVec]
    have hb1 : (xorVec (fun _ => false) (fun j : Fin (n + 1) => j.val == 0)) 0 = true := by
      simp [xorVec]
    rw [hc0, hb1]
    rw [evalAffineSum_stdBasisCols n, evalAffineSum_stdBasisCols n]
    rfl

/-- Motor 1 unified entry point: exact `#SAT` and `leaves ≤ 2 ^ (andCount C)`. -/
def b2AffineAndRun {n s : Nat} (C : B2Circuit n s) : CountResult :=
  b2AffineAndAux (andCount C) (stdBasisCols n) (fun _ => false) C

theorem b2AffineAndRun_exact {n s : Nat} (C : B2Circuit n s) :
    (b2AffineAndRun C).count = satCount C := by
  dsimp [b2AffineAndRun, satCount]
  rw [(b2AffineAndAux_sound_and_leaves (andCount C) (stdBasisCols n) (fun _ => false) C (Nat.le_refl _)).1]
  exact evalAffineSum_stdBasisCols n _

theorem b2AffineAndRun_leaves_le {n s : Nat} (C : B2Circuit n s) :
    (b2AffineAndRun C).leaves ≤ 2 ^ (andCount C) :=
  (b2AffineAndAux_sound_and_leaves (andCount C) (stdBasisCols n) (fun _ => false) C (Nat.le_refl _)).2

/-- Unconditional: whenever `5 * andCount C ≤ 4 * n`, Motor 1 beats `2^n` for ANY circuit size `s`! -/
theorem b2AffineAndRun_beats_2n {n s : Nat} (C : B2Circuit n s)
    (hand : 5 * andCount C ≤ 4 * n) :
    (b2AffineAndRun C).leaves ^ 5 ≤ 2 ^ (4 * n) := by
  have h1 := Nat.pow_le_pow_left (b2AffineAndRun_leaves_le C) 5
  have h2 : (2 ^ andCount C) ^ 5 = 2 ^ (5 * andCount C) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) hand)

/-! ### Motor 2 (`b2WeightedLocalRun`) & Unified Hybrid Selector (`b2HybridCapp205Run`) -/

def b2WeightedLocalRun {n s : Nat} (C : B2Circuit n s) : CountResult :=
  match s, C with
  | 0, C => b2Capp21BaseRun C
  | _ + 1, C => b2WeightedLocal6UncondRun C

theorem b2WeightedLocalRun_bound : WeightedLocal6CaseBound (@b2WeightedLocalRun) := by
  intro n s C h5a
  cases s with
  | zero =>
    have hsum := andCount_add_xorCount C
    omega
  | succ s' =>
    exact b2WeightedLocal6UncondRun_bound C h5a

def b2HybridCapp205Run {n s : Nat} (C : B2Circuit n s) : CountResult :=
  if 5 * andCount C ≤ 4 * n then b2AffineAndRun C else b2WeightedLocalRun C

def b2HybridCapp205Solve {n s : Nat} (C : B2Circuit n s) : Nat :=
  (b2HybridCapp205Run C).count

def b2HybridCapp205Leaves {n s : Nat} (C : B2Circuit n s) : Nat :=
  (b2HybridCapp205Run C).leaves

theorem b2HybridCapp205_exact {n s : Nat} (C : B2Circuit n s) :
    b2HybridCapp205Solve C = satCount C := by
  dsimp [b2HybridCapp205Solve, b2HybridCapp205Run]
  by_cases h : 5 * andCount C ≤ 4 * n
  · simp only [h, ↓reduceIte]; exact b2AffineAndRun_exact C
  · simp only [h, ↓reduceIte]
    cases s with
    | zero => exact b2Capp21BaseRun_exact C
    | succ _ => exact b2WeightedLocal6UncondRun_exact C

theorem b2HybridCapp205_beats_2n {n s : Nat} (C : B2Circuit n s)
    (hsize : s ≤ 2 * n) :
    28 ^ (96 * n) * (b2HybridCapp205Leaves C) ^ 5 ≤ 32 * 29 ^ (96 * n) := by
  dsimp [b2HybridCapp205Leaves, b2HybridCapp205Run]
  by_cases hand : 5 * andCount C ≤ 4 * n
  · simp only [hand, ↓reduceIte]
    have hb := b2AffineAndRun_beats_2n C hand
    have hbase : 28 ^ 96 * 16 ≤ 29 ^ 96 := by
      have h16 : 7 * 28 ^ 16 ≤ 4 * 29 ^ 16 := by decide
      have h96 := Nat.pow_le_pow_left h16 6
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h96
      have hpow4 : 16 * 4 ^ 6 ≤ 7 ^ 6 := by decide
      have hmul : 4 ^ 6 * (28 ^ 96 * 16) ≤ 4 ^ 6 * 29 ^ 96 := by
        calc
          4 ^ 6 * (28 ^ 96 * 16) = (16 * 4 ^ 6) * 28 ^ 96 := by
              rw [Nat.mul_comm (28 ^ 96) 16, Nat.mul_left_comm]
          _ ≤ 7 ^ 6 * 28 ^ 96 := Nat.mul_le_mul_right _ hpow4
          _ ≤ 4 ^ 6 * 29 ^ 96 := h96
      exact Nat.le_of_mul_le_mul_left hmul (by decide)
    have hpow_n := Nat.pow_le_pow_left hbase n
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow_n
    have h4 : (16 : Nat) ^ n = 2 ^ (4 * n) := by
      have : (16 : Nat) = 2 ^ 4 := by decide
      rw [this, ← Nat.pow_mul]
    rw [h4, Nat.mul_comm 96 n] at hpow_n
    calc
      28 ^ (96 * n) * (b2AffineAndRun C).leaves ^ 5
        ≤ 28 ^ (96 * n) * 2 ^ (4 * n) := Nat.mul_le_mul_left _ hb
      _ ≤ 29 ^ (96 * n) := by simpa [Nat.mul_comm 96 n] using hpow_n
      _ ≤ 32 * 29 ^ (96 * n) := by omega
  · simp only [hand, ↓reduceIte]
    have h5a : 5 * andCount C > 4 * n := by omega
    have hm := b2WeightedLocalRun_bound C h5a
    have hsum := andCount_add_xorCount C
    have hmu : 5 * measureMu n (andCount C) (xorCount C) ≤ 96 * n := by
      dsimp [measureMu]; omega
    have hm5 := Nat.pow_le_pow_left hm 5
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul] at hm5
    have hmono1 : 28 ^ (96 * n) * (b2WeightedLocalRun C).leaves ^ 5 ≤
        2 ^ 5 * 29 ^ (96 * n) := by
      have hd : 96 * n = measureMu n (andCount C) (xorCount C) * 5 + (96 * n - measureMu n (andCount C) (xorCount C) * 5) := by omega
      have hsplit : 28 ^ (96 * n) =
          28 ^ (96 * n - measureMu n (andCount C) (xorCount C) * 5) *
            28 ^ (measureMu n (andCount C) (xorCount C) * 5) := by
        rw [← Nat.pow_add, Nat.add_comm]; exact congrArg (28 ^ ·) hd
      calc
        28 ^ (96 * n) * (b2WeightedLocalRun C).leaves ^ 5
          = 28 ^ (96 * n - measureMu n (andCount C) (xorCount C) * 5) *
              (28 ^ (measureMu n (andCount C) (xorCount C) * 5) * (b2WeightedLocalRun C).leaves ^ 5) := by
            rw [hsplit, Nat.mul_assoc]
        _ ≤ 28 ^ (96 * n - measureMu n (andCount C) (xorCount C) * 5) *
              (2 ^ 5 * 29 ^ (measureMu n (andCount C) (xorCount C) * 5)) :=
            Nat.mul_le_mul_left _ hm5
        _ = 2 ^ 5 * (28 ^ (96 * n - measureMu n (andCount C) (xorCount C) * 5) *
              29 ^ (measureMu n (andCount C) (xorCount C) * 5)) := by
            rw [Nat.mul_left_comm]
        _ ≤ 2 ^ 5 * (29 ^ (96 * n - measureMu n (andCount C) (xorCount C) * 5) *
              29 ^ (measureMu n (andCount C) (xorCount C) * 5)) := by
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_right
            exact Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ 5 * 29 ^ (96 * n) := by
            rw [← Nat.pow_add, Nat.add_comm, ← hd]
    simpa [show (2 : Nat) ^ 5 = 32 by rfl] using hmono1

theorem b2HybridCapp205_beats_205n {n s : Nat} (C : B2Circuit n s)
    (hsize : 20 * s ≤ 41 * n) :
    28 ^ (393 * n) * (b2HybridCapp205Leaves C) ^ 20 ≤ 2 ^ 20 * 29 ^ (393 * n) := by
  dsimp [b2HybridCapp205Leaves, b2HybridCapp205Run]
  by_cases hand : 5 * andCount C ≤ 4 * n
  · simp only [hand, ↓reduceIte]
    have hb := b2AffineAndRun_beats_2n C hand
    have hb20 := Nat.pow_le_pow_left hb 4
    rw [← Nat.pow_mul, ← Nat.pow_mul] at hb20
    have hb20' : (b2AffineAndRun C).leaves ^ 20 ≤ 2 ^ (16 * n) := by
      rw [show 16 * n = 4 * n * 4 by omega]
      exact hb20
    have hbase : 28 ^ 393 * 2 ^ 16 ≤ 29 ^ 393 := by
      have h19 : 97 * 28 ^ 19 ≤ 50 * 29 ^ 19 := by decide
      have h95 := Nat.pow_le_pow_left h19 5
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h95
      have h97_5 : 137 * 50 ^ 5 ≤ 5 * 97 ^ 5 := by decide
      have h95' : 50 ^ 5 * (137 * 28 ^ 95) ≤ 50 ^ 5 * (5 * 29 ^ 95) := by
        calc
          50 ^ 5 * (137 * 28 ^ 95) = (137 * 50 ^ 5) * 28 ^ 95 := by rw [Nat.mul_left_comm]
          _ ≤ (5 * 97 ^ 5) * 28 ^ 95 := Nat.mul_le_mul_right _ h97_5
          _ = 5 * (97 ^ 5 * 28 ^ 95) := by rw [Nat.mul_assoc]
          _ ≤ 5 * (50 ^ 5 * 29 ^ 95) := Nat.mul_le_mul_left 5 h95
          _ = 50 ^ 5 * (5 * 29 ^ 95) := by rw [Nat.mul_left_comm]
      have h95'' : 137 * 28 ^ 95 ≤ 5 * 29 ^ 95 :=
        Nat.le_of_mul_le_mul_left h95' (by decide)
      have h380 := Nat.pow_le_pow_left h95'' 4
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h380
      have h13 : 157 * 28 ^ 13 ≤ 100 * 29 ^ 13 := by decide
      have h393 : (137 ^ 4 * 157) * 28 ^ 393 ≤ (5 ^ 4 * 100) * 29 ^ 393 := by
        have hm := Nat.mul_le_mul h380 h13
        calc
          (137 ^ 4 * 157) * 28 ^ 393
            = (137 ^ 4 * 157) * (28 ^ 380 * 28 ^ 13) := by
                rw [show (393 : Nat) = 380 + 13 by rfl, Nat.pow_add]
          _ = (137 ^ 4 * 28 ^ (95 * 4)) * (157 * 28 ^ 13) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm 157, ← Nat.mul_assoc]
          _ ≤ (5 ^ 4 * 29 ^ (95 * 4)) * (100 * 29 ^ 13) := hm
          _ = (5 ^ 4 * 100) * (29 ^ 380 * 29 ^ 13) := by
                rw [Nat.mul_assoc (5 ^ 4), Nat.mul_left_comm (29 ^ (95 * 4)) 100 (29 ^ 13), ← Nat.mul_assoc]
          _ = (5 ^ 4 * 100) * 29 ^ 393 := by
                rw [show (393 : Nat) = 380 + 13 by rfl, Nat.pow_add]
      have hfin : (5 ^ 4 * 100) * 2 ^ 16 ≤ 137 ^ 4 * 157 := by decide
      have hmul : (5 ^ 4 * 100) * (28 ^ 393 * 2 ^ 16) ≤ (5 ^ 4 * 100) * 29 ^ 393 := by
        calc
          (5 ^ 4 * 100) * (28 ^ 393 * 2 ^ 16) = ((5 ^ 4 * 100) * 2 ^ 16) * 28 ^ 393 := by
              rw [Nat.mul_comm (28 ^ 393) (2 ^ 16), ← Nat.mul_assoc]
          _ ≤ (137 ^ 4 * 157) * 28 ^ 393 := Nat.mul_le_mul_right _ hfin
          _ ≤ (5 ^ 4 * 100) * 29 ^ 393 := h393
      exact Nat.le_of_mul_le_mul_left hmul (by decide)
    have hpow_n := Nat.pow_le_pow_left hbase n
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpow_n
    calc
      28 ^ (393 * n) * (b2AffineAndRun C).leaves ^ 20
        ≤ 28 ^ (393 * n) * 2 ^ (16 * n) := Nat.mul_le_mul_left _ hb20'
      _ ≤ 29 ^ (393 * n) := hpow_n
      _ ≤ 2 ^ 20 * 29 ^ (393 * n) := Nat.le_mul_of_pos_left _ (by decide)
  · simp only [hand, ↓reduceIte]
    have h5a : 5 * andCount C > 4 * n := by omega
    have hm := b2WeightedLocalRun_bound C h5a
    have hsum := andCount_add_xorCount C
    have hmu : 20 * measureMu n (andCount C) (xorCount C) ≤ 393 * n := by
      dsimp [measureMu]; omega
    have hm20 := Nat.pow_le_pow_left hm 20
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul] at hm20
    have hd : 393 * n = measureMu n (andCount C) (xorCount C) * 20 + (393 * n - measureMu n (andCount C) (xorCount C) * 20) := by omega
    have hsplit : 28 ^ (393 * n) =
        28 ^ (393 * n - measureMu n (andCount C) (xorCount C) * 20) *
          28 ^ (measureMu n (andCount C) (xorCount C) * 20) := by
      rw [← Nat.pow_add, Nat.add_comm]; exact congrArg (28 ^ ·) hd
    calc
      28 ^ (393 * n) * (b2WeightedLocalRun C).leaves ^ 20
        = 28 ^ (393 * n - measureMu n (andCount C) (xorCount C) * 20) *
            (28 ^ (measureMu n (andCount C) (xorCount C) * 20) * (b2WeightedLocalRun C).leaves ^ 20) := by
          rw [hsplit, Nat.mul_assoc]
      _ ≤ 28 ^ (393 * n - measureMu n (andCount C) (xorCount C) * 20) *
            (2 ^ 20 * 29 ^ (measureMu n (andCount C) (xorCount C) * 20)) :=
          Nat.mul_le_mul_left _ hm20
      _ = 2 ^ 20 * (28 ^ (393 * n - measureMu n (andCount C) (xorCount C) * 20) *
            29 ^ (measureMu n (andCount C) (xorCount C) * 20)) := by rw [Nat.mul_left_comm]
      _ ≤ 2 ^ 20 * (29 ^ (393 * n - measureMu n (andCount C) (xorCount C) * 20) *
            29 ^ (measureMu n (andCount C) (xorCount C) * 20)) := by
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_right
          exact Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ 20 * 29 ^ (393 * n) := by
          rw [← Nat.pow_add, Nat.add_comm, ← hd]

#print axioms b2WeightedLocalRun_bound
#print axioms b2HybridCapp205_exact
#print axioms b2HybridCapp205_beats_2n
#print axioms b2HybridCapp205_beats_205n

end B2Hybrid205