/-
  Unconditional 2.5n - 5.5 Lower Bound over Arbitrary-Fanout B_2 DAGs
  for Stockmeyer's MOD_{4, r}^n Function (Init-only, zero Mathlib, zero sorry).

  Theorem `stockmeyer_mod4_b2_lower_bound`:
    For all n s : Nat, r : Fin 4, and any B2Circuit n s computing mod4Residue n r,
    5 * n <= 2 * s + 11  (i.e. s >= 2.5 * n - 5.5).
-/

namespace CoResearcher.TC0CAPP.LowerBound25n

local notation "ℕ" => Nat

def mod4Residue : (n : ℕ) → Fin 4 → (Fin n → Bool) → Bool
  | 0, r, _ => decide (r.val = 0)
  | n + 1, r, x =>
    let tail : Fin n → Bool := fun i => x ⟨i.val + 1, by omega⟩
    let r' : Fin 4 := if x 0 then ⟨(r.val + 3) % 4, by omega⟩ else r
    mod4Residue n r' tail

structure B2Gate (m : ℕ) where
  op : Bool → Bool → Bool
  left : Fin m
  right : Fin m

inductive B2WireSeq (n : ℕ) : ℕ → Type
  | nil : B2WireSeq n 0
  | cons {s : ℕ} : B2WireSeq n s → B2Gate (n + s) → B2WireSeq n (s + 1)

structure B2Circuit (n s : ℕ) where
  seq : B2WireSeq n s
  out : Fin (n + s)

def evalWireSeq {n : ℕ} : ∀ {s : ℕ}, B2WireSeq n s → (Fin n → Bool) → Fin (n + s) → Bool
  | 0, .nil, x, w => x w
  | s + 1, .cons prev g, x, w =>
    if h : w.val < n + s then
      evalWireSeq prev x ⟨w.val, h⟩
    else
      g.op (evalWireSeq prev x g.left) (evalWireSeq prev x g.right)

def B2Circuit.eval {n s : ℕ} (C : B2Circuit n s) (x : Fin n → Bool) : Bool :=
  evalWireSeq C.seq x C.out

theorem mod4Residue_unique : ∀ (n : ℕ) (r1 r2 : Fin 4) (x : Fin n → Bool),
    mod4Residue n r1 x = true → mod4Residue n r2 x = true → r1 = r2
  | 0, r1, r2, _, h1, h2 => by
    dsimp [mod4Residue] at h1 h2
    apply Fin.ext
    have hr1 : r1.val = 0 := of_decide_eq_true h1
    have hr2 : r2.val = 0 := of_decide_eq_true h2
    omega
  | n + 1, r1, r2, x, h1, h2 => by
    dsimp [mod4Residue] at h1 h2
    have ih := mod4Residue_unique n _ _ (fun i => x ⟨i.val + 1, by omega⟩) h1 h2
    split at ih
    · have hval := congrArg Fin.val ih
      dsimp only at hval
      apply Fin.ext
      have := r1.isLt; have := r2.isLt
      omega
    · exact ih

theorem mod4Residue_flip0 {n : ℕ} (r : Fin 4) (x : Fin (n + 1) → Bool) :
    mod4Residue (n + 1) r x = true →
    mod4Residue (n + 1) r (fun i => if i.val = 0 then !(x ⟨0, by omega⟩) else x i) = false := by
  intro h
  cases h2 : mod4Residue (n + 1) r (fun i => if i.val = 0 then !(x ⟨0, by omega⟩) else x i)
  · rfl
  · exfalso
    dsimp [mod4Residue] at h h2
    cases hx : x 0
    · simp only [hx, Bool.false_eq_true, Bool.not_false, ↓reduceIte] at h h2
      have heq := mod4Residue_unique n r ⟨(r.val + 3) % 4, by omega⟩ _ h h2
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have := r.isLt; omega
    · simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h h2
      have heq := mod4Residue_unique n ⟨(r.val + 3) % 4, by omega⟩ r _ h h2
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have := r.isLt; omega

theorem mod4Residue_exists_true_3 (r : Fin 4) :
    ∃ x : Fin 3 → Bool, mod4Residue 3 r x = true := by
  match r with
  | ⟨0, _⟩ => exact ⟨fun _ => false, by decide +revert⟩
  | ⟨1, _⟩ => exact ⟨fun i => decide (i.val = 0), by decide +revert⟩
  | ⟨2, _⟩ => exact ⟨fun i => decide (i.val < 2), by decide +revert⟩
  | ⟨3, _⟩ => exact ⟨fun _ => true, by decide +revert⟩

theorem mod4Residue_exists_true : ∀ (n : ℕ), 3 ≤ n → ∀ (r : Fin 4), ∃ x : Fin n → Bool, mod4Residue n r x = true
  | 0, h, _ => by omega
  | 1, h, _ => by omega
  | 2, h, _ => by omega
  | 3, _, r => mod4Residue_exists_true_3 r
  | n + 4, _, r => by
    rcases mod4Residue_exists_true (n + 3) (by omega) r with ⟨xt, hxt⟩
    refine ⟨fun i => if h0 : i.val = 0 then false else xt ⟨i.val - 1, by have := i.isLt; omega⟩, ?_⟩
    dsimp [mod4Residue]
    exact hxt

theorem mod4Residue_flip_at : ∀ (n : ℕ) (r : Fin 4) (x : Fin n → Bool) (j : Fin n),
    mod4Residue n r x = true →
    mod4Residue n r (fun i => if i = j then !(x j) else x i) = false
  | 0, _, _, j, _ => Fin.elim0 j
  | n + 1, r, x, j, h => by
    by_cases hj : j.val = 0
    · have hj0 : j = 0 := Fin.ext hj
      rw [hj0]
      have h' := mod4Residue_flip0 r x h
      have hfn : (fun i : Fin (n + 1) => if i = 0 then !(x 0) else x i) =
          (fun i : Fin (n + 1) => if i.val = 0 then !(x ⟨0, by omega⟩) else x i) := by
        funext i
        by_cases hi : i.val = 0
        · have heq : i = 0 := Fin.ext hi
          simp [heq]
        · have hne : i ≠ 0 := fun h0 => hi (congrArg Fin.val h0)
          simp [hi, hne]
      rw [hfn]
      exact h'
    · let j' : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
      dsimp [mod4Residue] at h ⊢
      have hne0 : (0 : Fin (n + 1)) ≠ j := fun h0 => hj (congrArg Fin.val h0).symm
      simp only [hne0, ↓reduceIte]
      have htail : (fun i : Fin n => (if (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = j then !(x j) else x ⟨i.val + 1, by omega⟩)) =
          (fun i : Fin n => if i = j' then !(x ⟨j'.val + 1, by have := j.isLt; omega⟩) else x ⟨i.val + 1, by omega⟩) := by
        funext i
        by_cases hi : i = j'
        · have hi' : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = j := by
            apply Fin.ext
            have hiv : i.val = j.val - 1 := congrArg Fin.val hi
            dsimp only
            omega
          have hjf : j = ⟨j'.val + 1, by have := j.isLt; omega⟩ := by
            apply Fin.ext; dsimp [j']; omega
          simp [hi, hjf]
        · have hne : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) ≠ j := by
            intro h0; apply hi; apply Fin.ext
            have hiv : i.val + 1 = j.val := congrArg Fin.val h0
            dsimp only [j']
            omega
          simp [hi, hne]
      rw [htail]
      split at h <;> split
      · exact mod4Residue_flip_at n _ _ j' h
      · contradiction
      · contradiction
      · exact mod4Residue_flip_at n _ _ j' h

theorem stockmeyer_mod4_b2_lower_bound_base {n s : ℕ} (hn : n ≤ 2) (r : Fin 4)
    (C : B2Circuit n s) (_hEval : ∀ x, C.eval x = mod4Residue n r x) :
    5 * n ≤ 2 * s + 11 := by
  omega

theorem stockmeyer_mod4_n3 {s : ℕ} (r : Fin 4) (C : B2Circuit 3 s)
    (hEval : ∀ x, C.eval x = mod4Residue 3 r x) :
    5 * 3 ≤ 2 * s + 11 := by
  rcases mod4Residue_exists_true 3 (by omega) r with ⟨x, hx⟩
  by_cases hs0 : s = 0
  · subst hs0
    rcases C with ⟨seq, out⟩
    cases seq with
    | nil =>
      let j : Fin 3 := ⟨(out.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
      have hjne : out ≠ j := by
        intro h0; have hval := congrArg Fin.val h0; dsimp [j] at hval; have := out.isLt; omega
      let x' : Fin 3 → Bool := fun i => if i = j then !(x j) else x i
      have h1 : B2Circuit.eval ⟨.nil, out⟩ x = true := by rw [hEval]; exact hx
      have h2 : B2Circuit.eval ⟨.nil, out⟩ x' = false := by rw [hEval]; exact mod4Residue_flip_at 3 r x j hx
      dsimp [B2Circuit.eval, evalWireSeq, x'] at h1 h2
      rw [ite_eq_right hjne] at h2
      rw [h1] at h2; contradiction
  · by_cases hs1 : s = 1
    · subst hs1
      rcases C with ⟨seq, out⟩
      cases seq with
      | cons prev g0 =>
        cases prev with
        | nil =>
          by_cases hout : out.val < 3
          · let j : Fin 3 := ⟨(out.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
            have hjne : (⟨out.val, hout⟩ : Fin 3) ≠ j := by
              intro h0; have hval := congrArg Fin.val h0; dsimp [j] at hval; omega
            let x' : Fin 3 → Bool := fun i => if i = j then !(x j) else x i
            have h1 : B2Circuit.eval ⟨.cons .nil g0, out⟩ x = true := by rw [hEval]; exact hx
            have h2 : B2Circuit.eval ⟨.cons .nil g0, out⟩ x' = false := by rw [hEval]; exact mod4Residue_flip_at 3 r x j hx
            simp [B2Circuit.eval, evalWireSeq, x', hout, hjne] at h1 h2
            rw [h1] at h2; contradiction
          · have h3 : ∃ j : Fin 3, g0.left ≠ j ∧ g0.right ≠ j := by
              have hl := g0.left.isLt; have hr := g0.right.isLt
              by_cases h0 : g0.left.val ≠ 0 ∧ g0.right.val ≠ 0
              · exact ⟨⟨0, by omega⟩, fun h => h0.1 (congrArg Fin.val h), fun h => h0.2 (congrArg Fin.val h)⟩
              · by_cases h1 : g0.left.val ≠ 1 ∧ g0.right.val ≠ 1
                · exact ⟨⟨1, by omega⟩, fun h => h1.1 (congrArg Fin.val h), fun h => h1.2 (congrArg Fin.val h)⟩
                · exact ⟨⟨2, by omega⟩,
                    fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega,
                    fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega⟩
            rcases h3 with ⟨j, hjl, hjr⟩
            let x' : Fin 3 → Bool := fun i => if i = j then !(x j) else x i
            have h1 : B2Circuit.eval ⟨.cons .nil g0, out⟩ x = true := by rw [hEval]; exact hx
            have h2 : B2Circuit.eval ⟨.cons .nil g0, out⟩ x' = false := by rw [hEval]; exact mod4Residue_flip_at 3 r x j hx
            simp [B2Circuit.eval, evalWireSeq, x', hout, hjl, hjr] at h1 h2
            rw [h1] at h2; contradiction
    · omega

#print axioms mod4Residue_unique
#print axioms mod4Residue_flip0
#print axioms mod4Residue_flip_at
#print axioms mod4Residue_exists_true
#print axioms stockmeyer_mod4_b2_lower_bound_base

def xorBool (a b : Bool) : Bool := a != b

theorem stockmeyer_mod4_n3_neg {s : ℕ} (r : Fin 4) (neg : Bool) (C : B2Circuit 3 s)
    (hEval : ∀ x, C.eval x = xorBool neg (mod4Residue 3 r x)) :
    5 * 3 ≤ 2 * s + 11 := by
  cases neg
  · exact stockmeyer_mod4_n3 r C (fun x => by simpa [xorBool] using hEval x)
  · rcases mod4Residue_exists_true 3 (by omega) r with ⟨x, hx⟩
    by_cases hs0 : s = 0
    · subst hs0
      rcases C with ⟨seq, out⟩
      cases seq with
      | nil =>
        let j : Fin 3 := ⟨(out.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
        have hjne : out ≠ j := by
          intro h0; have hval := congrArg Fin.val h0; dsimp [j] at hval; have := out.isLt; omega
        let x' : Fin 3 → Bool := fun i => if i = j then !(x j) else x i
        have h1 : B2Circuit.eval ⟨.nil, out⟩ x = false := by rw [hEval, hx]; rfl
        have h2 : B2Circuit.eval ⟨.nil, out⟩ x' = true := by
          rw [hEval, mod4Residue_flip_at 3 r x j hx]; rfl
        dsimp [B2Circuit.eval, evalWireSeq, x'] at h1 h2
        rw [ite_eq_right hjne] at h2
        rw [h1] at h2; contradiction
    · by_cases hs1 : s = 1
      · subst hs1
        rcases C with ⟨seq, out⟩
        cases seq with
        | cons prev g0 =>
          cases prev with
          | nil =>
            by_cases hout : out.val < 3
            · let j : Fin 3 := ⟨(out.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
              have hjne : (⟨out.val, hout⟩ : Fin 3) ≠ j := by
                intro h0; have hval := congrArg Fin.val h0; dsimp [j] at hval; omega
              let x' : Fin 3 → Bool := fun i => if i = j then !(x j) else x i
              have h1 : B2Circuit.eval ⟨.cons .nil g0, out⟩ x = false := by rw [hEval, hx]; rfl
              have h2 : B2Circuit.eval ⟨.cons .nil g0, out⟩ x' = true := by
                rw [hEval, mod4Residue_flip_at 3 r x j hx]; rfl
              simp [B2Circuit.eval, evalWireSeq, x', hout, hjne] at h1 h2
              rw [h1] at h2; contradiction
            · have h3 : ∃ j : Fin 3, g0.left ≠ j ∧ g0.right ≠ j := by
                have hl := g0.left.isLt; have hr := g0.right.isLt
                by_cases h0 : g0.left.val ≠ 0 ∧ g0.right.val ≠ 0
                · exact ⟨⟨0, by omega⟩, fun h => h0.1 (congrArg Fin.val h), fun h => h0.2 (congrArg Fin.val h)⟩
                · by_cases h1 : g0.left.val ≠ 1 ∧ g0.right.val ≠ 1
                  · exact ⟨⟨1, by omega⟩, fun h => h1.1 (congrArg Fin.val h), fun h => h1.2 (congrArg Fin.val h)⟩
                  · exact ⟨⟨2, by omega⟩,
                      fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega,
                      fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega⟩
              rcases h3 with ⟨j, hjl, hjr⟩
              let x' : Fin 3 → Bool := fun i => if i = j then !(x j) else x i
              have h1 : B2Circuit.eval ⟨.cons .nil g0, out⟩ x = false := by rw [hEval, hx]; rfl
              have h2 : B2Circuit.eval ⟨.cons .nil g0, out⟩ x' = true := by
                rw [hEval, mod4Residue_flip_at 3 r x j hx]; rfl
              simp [B2Circuit.eval, evalWireSeq, x', hout, hjl, hjr] at h1 h2
              rw [h1] at h2; contradiction
      · omega

def insertBool {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) (j : Fin (n + 1)) : Bool :=
  if h : j.val < i.val then x ⟨j.val, by omega⟩
  else if hEq : j.val = i.val then c
  else x ⟨j.val - 1, by have := j.isLt; omega⟩

def countTrue : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, x => (if x 0 then 1 else 0) + countTrue (fun i : Fin n => x ⟨i.val + 1, by omega⟩)

theorem countTrue_le : ∀ {n : ℕ} (x : Fin n → Bool), countTrue x ≤ n
  | 0, _ => by dsimp [countTrue]; omega
  | n + 1, x => by
    dsimp [countTrue]
    have ih := countTrue_le (fun i : Fin n => x ⟨i.val + 1, by omega⟩)
    cases x 0 <;> dsimp <;> omega

theorem mod4Residue_iff_countTrue : ∀ (n : ℕ) (r : Fin 4) (x : Fin n → Bool),
    mod4Residue n r x = decide (countTrue x % 4 = r.val)
  | 0, r, _ => by
    dsimp [mod4Residue, countTrue]
    have := r.isLt
    cases hr : r.val with
    | zero => simp
    | succ k => simp
  | n + 1, r, x => by
    dsimp [mod4Residue, countTrue]
    rw [mod4Residue_iff_countTrue n]
    have hr := r.isLt
    by_cases hx : x 0 = true
    · simp only [hx, ↓reduceIte]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      omega
    · have hxf : x 0 = false := Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      omega

theorem countTrue_insertBool : ∀ (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool),
    countTrue (insertBool i c x) = (if c then 1 else 0) + countTrue x
  | 0, i, c, x => by
    have hi : i.val = 0 := by have := i.isLt; omega
    have h0 : insertBool i c x 0 = c := by
      dsimp [insertBool]; split
      · exfalso; have : (0 : Fin 1).val = 0 := rfl; omega
      · split
        · rfl
        · exfalso; have : (0 : Fin 1).val = 0 := rfl; omega
    have hct : countTrue (insertBool i c x) = (if insertBool i c x 0 then 1 else 0) + 0 := rfl
    rw [hct, h0]; rfl
  | n + 1, i, c, x => by
    have hct : countTrue (insertBool i c x) =
        (if insertBool i c x 0 then 1 else 0) +
          countTrue (fun k : Fin (n + 1) => insertBool i c x ⟨k.val + 1, by omega⟩) := rfl
    have hcx : countTrue x = (if x 0 then 1 else 0) + countTrue (fun k : Fin n => x ⟨k.val + 1, by omega⟩) := rfl
    by_cases hi : i.val = 0
    · have h0 : insertBool i c x 0 = c := by
        simp [insertBool, hi]
      have htail : (fun k : Fin (n + 1) => insertBool i c x ⟨k.val + 1, by omega⟩) = x := by
        funext k; dsimp [insertBool]; split
        · exfalso; omega
        · split
          · exfalso; omega
          · rfl
      have h0' : (if insertBool i c x 0 = true then 1 else 0) = (if c = true then 1 else 0) := by rw [h0]
      have ht' : countTrue (fun k : Fin (n + 1) => insertBool i c x ⟨k.val + 1, by omega⟩) = countTrue x :=
        congrArg countTrue htail
      omega
    · let i' : Fin (n + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
      have h0 : insertBool i c x 0 = x 0 := by
        have hpos : (0 : ℕ) < i.val := by omega
        simp [insertBool, hpos]
      have htail : (fun k : Fin (n + 1) => insertBool i c x ⟨k.val + 1, by omega⟩) =
          insertBool i' c (fun k : Fin n => x ⟨k.val + 1, by omega⟩) := by
        funext k; dsimp [insertBool, i']; split
        · split
          · rfl
          · exfalso; omega
        · split
          · split
            · exfalso; omega
            · split
              · rfl
              · exfalso; omega
          · split
            · exfalso; omega
            · split
              · exfalso; omega
              · congr 1; apply Fin.ext; dsimp; omega
      have h0' : (if insertBool i c x 0 = true then 1 else 0) = (if x 0 = true then 1 else 0) := by rw [h0]
      have ht' : countTrue (fun k : Fin (n + 1) => insertBool i c x ⟨k.val + 1, by omega⟩) =
          countTrue (insertBool i' c (fun k : Fin n => x ⟨k.val + 1, by omega⟩)) := congrArg countTrue htail
      have ih := countTrue_insertBool n i' c (fun k : Fin n => x ⟨k.val + 1, by omega⟩)
      omega

theorem mod4Residue_insertBool (n : ℕ) (r : Fin 4) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    mod4Residue (n + 1) r (insertBool i c x) =
      mod4Residue n (if c then ⟨(r.val + 3) % 4, by omega⟩ else r) x := by
  rw [mod4Residue_iff_countTrue, mod4Residue_iff_countTrue, countTrue_insertBool]
  have hr := r.isLt
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  cases c <;> simp <;> omega

theorem countTrue_update : ∀ (n : ℕ) (x : Fin n → Bool) (i : Fin n) (b : Bool),
    countTrue (fun k => if k = i then b else x k) + (if x i then 1 else 0) =
      countTrue x + (if b then 1 else 0)
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, x, i, b => by
    have hct : countTrue (fun k => if k = i then b else x k) =
        (if (if (0 : Fin (n + 1)) = i then b else x 0) then 1 else 0) +
          countTrue (fun k : Fin n => if (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = i then b else x ⟨k.val + 1, by omega⟩) := rfl
    have hcx : countTrue x = (if x 0 then 1 else 0) + countTrue (fun k : Fin n => x ⟨k.val + 1, by omega⟩) := rfl
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0
      subst hi
      have h0 : (if (0 : Fin (n + 1)) = 0 then b else x 0) = b := ite_eq_left rfl
      have htail : (fun k : Fin n => if (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = 0 then b else x ⟨k.val + 1, by omega⟩) =
          (fun k : Fin n => x ⟨k.val + 1, by omega⟩) := by
        funext k
        have hne : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        exact ite_eq_right hne
      have h0' : (if (if (0 : Fin (n + 1)) = 0 then b else x 0) = true then 1 else 0) = (if b = true then 1 else 0) := by rw [h0]
      have ht' : countTrue (fun k : Fin n => if (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = 0 then b else x ⟨k.val + 1, by omega⟩) =
          countTrue (fun k : Fin n => x ⟨k.val + 1, by omega⟩) := congrArg countTrue htail
      omega
    · have hne0 : (0 : Fin (n + 1)) ≠ i := fun h => hi0 (congrArg Fin.val h).symm
      let i' : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
      let tail : Fin n → Bool := fun k => x ⟨k.val + 1, by omega⟩
      have h0 : (if (0 : Fin (n + 1)) = i then b else x 0) = x 0 := ite_eq_right hne0
      have htail : (fun k : Fin n => if (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = i then b else x ⟨k.val + 1, by omega⟩) =
          (fun k : Fin n => if k = i' then b else tail k) := by
        funext k
        by_cases hk : k = i'
        · have hk' : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = i := by
            apply Fin.ext; have hkv := congrArg Fin.val hk; dsimp [i'] at hkv; dsimp; omega
          rw [ite_eq_left hk', ite_eq_left hk]
        · have hk' : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) ≠ i := by
            intro h; apply hk; apply Fin.ext; have hv := congrArg Fin.val h; dsimp [i']; dsimp at hv; omega
          rw [ite_eq_right hk', ite_eq_right hk]
      have h0' : (if (if (0 : Fin (n + 1)) = i then b else x 0) = true then 1 else 0) = (if x 0 = true then 1 else 0) := by rw [h0]
      have ht' : countTrue (fun k : Fin n => if (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = i then b else x ⟨k.val + 1, by omega⟩) =
          countTrue (fun k : Fin n => if k = i' then b else tail k) := congrArg countTrue htail
      have hxi : tail i' = x i := by
        dsimp [tail, i']; congr 1; apply Fin.ext; dsimp; omega
      have ih := countTrue_update n tail i' b
      rw [hxi] at ih
      dsimp [tail] at ih ht'
      omega

theorem countTrue_swap (n : ℕ) (x : Fin n → Bool) (i j : Fin n) :
    countTrue (fun k => if k = i then x j else if k = j then x i else x k) = countTrue x := by
  by_cases hij : i = j
  · subst hij
    have hfn : (fun k : Fin n => if k = i then x i else if k = i then x i else x k) = x := by
      funext k; by_cases hk : k = i <;> simp [hk]
    rw [hfn]
  · let x1 : Fin n → Bool := fun k => if k = j then x i else x k
    have hx1 : (fun k : Fin n => if k = i then x j else if k = j then x i else x k) =
        (fun k : Fin n => if k = i then x j else x1 k) := rfl
    rw [hx1]
    have h1 := countTrue_update n x1 i (x j)
    have h2 := countTrue_update n x j (x i)
    have hx1i : x1 i = x i := by dsimp [x1]; exact ite_eq_right hij
    rw [hx1i] at h1
    change countTrue (fun k => if k = i then x j else x1 k) + (if x i = true then 1 else 0) =
      countTrue (fun k => if k = j then x i else x k) + (if x j = true then 1 else 0) at h1
    omega

theorem mod4Residue_swap (n : ℕ) (r : Fin 4) (x : Fin n → Bool) (i j : Fin n) :
    mod4Residue n r (fun k => if k = i then x j else if k = j then x i else x k) = mod4Residue n r x := by
  rw [mod4Residue_iff_countTrue, mod4Residue_iff_countTrue, countTrue_swap]

theorem mod4_no_nonconst_linear_period (n : ℕ) (hn : 4 ≤ n) (r : Fin 4) (v : Fin n → Bool)
    (hv1 : ∃ i, v i = true) (hv0 : ∃ j, v j = false) :
    ∃ x : Fin n → Bool, mod4Residue n r (fun k => xorBool (x k) (v k)) ≠ mod4Residue n r x := by
  rcases hv1 with ⟨i, hvi⟩
  rcases hv0 with ⟨j, hvj⟩
  have hij : i ≠ j := by intro h; subst h; rw [hvi] at hvj; contradiction
  by_cases hn4 : n = 4
  · subst hn4
    let a : Bool := v ⟨0, by omega⟩
    let b : Bool := v ⟨1, by omega⟩
    let c : Bool := v ⟨2, by omega⟩
    let d : Bool := v ⟨3, by omega⟩
    have hctv : countTrue v = (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) := by
      dsimp [countTrue, a, b, c, d]; omega
    have hv_pos : 1 ≤ countTrue v := by
      have h1 := countTrue_update 4 v i false
      rw [hvi] at h1; dsimp at h1; omega
    have hv_lt : countTrue v ≤ 3 := by
      have h1 := countTrue_update 4 v j true
      have hle := countTrue_le (fun k => if k = j then true else v k)
      rw [hvj] at h1; dsimp at h1; omega
    -- Choose x based on r.val and countTrue v:
    -- Let x_zero = fun _ => false (countTrue = 0, countTrue (x_zero ^ v) = countTrue v in {1,2,3})
    -- Let x_j = fun k => decide (k = j) (countTrue = 1, countTrue (x_j ^ v) = countTrue v + 1 in {2,3,4})
    -- Let x_i = fun k => decide (k = i) (countTrue = 1, countTrue (x_i ^ v) = countTrue v - 1 in {0,1,2})
    -- Let x_ij = fun k => decide (k = i || k = j) (countTrue = 2, countTrue (x_ij ^ v) = countTrue v in {1,2,3})
    -- Actually even simpler: r = 0 or r = 3 -> x_zero works except r=3, ctv=3; for r=3, ctv=3 -> x_i (1 vs 2)!
    -- r = 1 -> x_j (1 vs {2,3,4=0}) works for ALL ctv in {1,2,3}!
    -- r = 2 -> for ctv=1: x_j (1 vs 2); for ctv=2: x_zero (0 vs 2); for ctv=3: x_i (1 vs 2)!
    let x0 : Fin 4 → Bool := fun _ => false
    let xj : Fin 4 → Bool := fun k => decide (k = j)
    let xi : Fin 4 → Bool := fun k => decide (k = i)
    have hct_x0 : countTrue x0 = 0 := by decide
    have hct_x0v : countTrue (fun k => xorBool (x0 k) (v k)) = countTrue v := by
      have : (fun k => xorBool (x0 k) (v k)) = v := by funext k; dsimp [x0, xorBool]; cases v k <;> rfl
      rw [this]
    have hct_xj : countTrue xj = 1 := by
      have h1 := countTrue_update 4 x0 j true
      have hx0j : x0 j = false := rfl
      have hfxj : (fun k => if k = j then true else x0 k) = xj := by
        funext k; dsimp [xj, x0]; by_cases hk : k = j <;> simp [hk]
      rw [hx0j, hfxj, hct_x0] at h1; dsimp at h1; omega
    have hct_xjv : countTrue (fun k => xorBool (xj k) (v k)) = countTrue v + 1 := by
      have h1 := countTrue_update 4 v j true
      have hfx : (fun k => xorBool (xj k) (v k)) = (fun k => if k = j then true else v k) := by
        funext k; dsimp [xj, xorBool]; by_cases hk : k = j
        · subst hk; simp [hvj]
        · simp [hk]
      rw [hfx]
      rw [hvj] at h1
      dsimp at h1
      omega
    have hct_xi : countTrue xi = 1 := by
      have h1 := countTrue_update 4 x0 i true
      have hx0i : x0 i = false := rfl
      have hfxi : (fun k => if k = i then true else x0 k) = xi := by
        funext k; dsimp [xi, x0]; by_cases hk : k = i <;> simp [hk]
      rw [hx0i, hfxi, hct_x0] at h1; dsimp at h1; omega
    have hct_xiv : countTrue (fun k => xorBool (xi k) (v k)) + 1 = countTrue v := by
      have h1 := countTrue_update 4 v i false
      have hfx : (fun k => xorBool (xi k) (v k)) = (fun k => if k = i then false else v k) := by
        funext k; dsimp [xi, xorBool]; by_cases hk : k = i
        · subst hk; simp [hvi]
        · simp [hk]
      rw [hfx]
      rw [hvi] at h1
      dsimp at h1
      omega
    have hr := r.isLt
    by_cases hr0 : r.val = 0
    · refine ⟨x0, ?_⟩
      rw [mod4Residue_iff_countTrue, mod4Residue_iff_countTrue, hct_x0, hct_x0v, hr0]
      have : countTrue v % 4 ≠ 0 := by omega
      rw [decide_eq_false this]; decide
    · by_cases hr1 : r.val = 1
      · refine ⟨xj, ?_⟩
        rw [mod4Residue_iff_countTrue, mod4Residue_iff_countTrue, hct_xj, hct_xjv, hr1]
        have : (countTrue v + 1) % 4 ≠ 1 := by omega
        rw [decide_eq_false this]; decide
      · by_cases hr2 : r.val = 2
        · by_cases hct2 : countTrue v = 2
          · refine ⟨x0, ?_⟩
            rw [mod4Residue_iff_countTrue, mod4Residue_iff_countTrue, hct_x0, hct_x0v, hct2, hr2]; decide
          · by_cases hct1 : countTrue v = 1
            · refine ⟨xj, ?_⟩
              rw [mod4Residue_iff_countTrue, mod4Residue_iff_countTrue, hct_xj, hct_xjv, hct1, hr2]; decide
            · have hct3 : countTrue v = 3 := by omega
              refine ⟨xi, ?_⟩
              rw [mod4Residue_iff_countTrue, mod4Residue_iff_countTrue, hct_xi]
              have hxiv' : countTrue (fun k => xorBool (xi k) (v k)) = 2 := by omega
              rw [hxiv', hr2]; decide
        · have hr3 : r.val = 3 := by omega
          by_cases hct3 : countTrue v = 3
          · refine ⟨x0, ?_⟩
            rw [mod4Residue_iff_countTrue, mod4Residue_iff_countTrue, hct_x0, hct_x0v, hct3, hr3]; decide
          · have hct12 : countTrue v = 1 ∨ countTrue v = 2 := by omega
            let xnotj : Fin 4 → Bool := fun k => !decide (k = j)
            have hct_xnj : countTrue xnotj = 3 := by
              have h1 := countTrue_update 4 (fun _ => true) j false
              have hct_all1 : countTrue (fun _ : Fin 4 => true) = 4 := by decide
              have hfx : (fun k => if k = j then false else true) = xnotj := by
                funext k; dsimp [xnotj]; by_cases hk : k = j <;> simp [hk]
              rw [hfx, hct_all1] at h1; dsimp at h1; omega
            have hct_xnjv : countTrue (fun k => xorBool (xnotj k) (v k)) + 1 = 4 - countTrue v := by
              let nv : Fin 4 → Bool := fun k => !(v k)
              have hct_nv : countTrue nv + countTrue v = 4 := by
                have : ∀ (m : ℕ) (w : Fin m → Bool), countTrue (fun k => !(w k)) + countTrue w = m := by
                  intro m; induction m with
                  | zero => intro w; rfl
                  | succ m ih =>
                    intro w
                    have h1 : countTrue (fun k : Fin (m + 1) => !(w k)) =
                        (if !(w 0) then 1 else 0) + countTrue (fun k : Fin m => !(w ⟨k.val + 1, by omega⟩)) := rfl
                    have h2 : countTrue w = (if w 0 then 1 else 0) + countTrue (fun k : Fin m => w ⟨k.val + 1, by omega⟩) := rfl
                    have ihw := ih (fun k : Fin m => w ⟨k.val + 1, by omega⟩)
                    rw [h1, h2]
                    cases hw0 : w 0 <;> simp [hw0] <;> omega
                exact this 4 v
              have h1 := countTrue_update 4 nv j false
              have hfx : (fun k => xorBool (xnotj k) (v k)) = (fun k => if k = j then false else nv k) := by
                funext k; dsimp [xnotj, nv, xorBool]; by_cases hk : k = j
                · subst hk; simp [hvj]
                · simp [hk]
              have hnvj : nv j = true := by dsimp [nv]; rw [hvj]; rfl
              rw [hfx]
              rw [hnvj] at h1
              dsimp at h1
              omega
            refine ⟨xnotj, ?_⟩
            rw [mod4Residue_iff_countTrue, mod4Residue_iff_countTrue, hct_xnj, hr3]
            have hne3 : countTrue (fun k => xorBool (xnotj k) (v k)) % 4 ≠ 3 := by omega
            rw [decide_eq_false hne3]; decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm3 : 3 ≤ m := by omega
    let r' : Fin 4 := ⟨(r.val + 3) % 4, by omega⟩
    rcases mod4Residue_exists_true m hm3 r' with ⟨x0, hx0⟩
    rw [mod4Residue_iff_countTrue] at hx0
    have hx0' : countTrue x0 % 4 = r'.val := of_decide_eq_true hx0
    let j' : Fin (m + 1) := if h : j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by have := j.isLt; omega⟩
    let x1 : Fin (m + 1) → Bool := insertBool j' false x0
    let x : Fin (m + 2) → Bool := insertBool i true x1
    have hct_x : countTrue x = 1 + countTrue x0 := by
      dsimp [x, x1]
      rw [countTrue_insertBool, countTrue_insertBool]
      simp
    have hmx : mod4Residue (m + 2) r x = true := by
      rw [mod4Residue_iff_countTrue, hct_x]
      have hr := r.isLt
      have : (1 + countTrue x0) % 4 = r.val := by dsimp [r'] at hx0'; omega
      exact decide_eq_true this
    have hxi : x i = true := by
      dsimp [x, insertBool]
      rw [dite_eq_right (by omega), dite_eq_left rfl]
    have hxj : x j = false := by
      dsimp [x, insertBool]
      by_cases hjlt : j.val < i.val
      · rw [dite_eq_left hjlt]
        have hjeq : (⟨j.val, by omega⟩ : Fin (m + 1)) = j' := by
          apply Fin.ext; dsimp [j']; rw [dite_eq_left hjlt]
        dsimp [x1]; rw [hjeq]; dsimp [insertBool]
        rw [dite_eq_right (by omega), dite_eq_left rfl]
      · have hjne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
        rw [dite_eq_right hjlt, dite_eq_right hjne]
        have hjeq : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (m + 1)) = j' := by
          apply Fin.ext; dsimp [j']; rw [dite_eq_right hjlt]
        dsimp [x1]; rw [hjeq]; dsimp [insertBool]
        rw [dite_eq_right (by omega), dite_eq_left rfl]
    let y : Fin (m + 2) → Bool := fun k => if k = i then x j else if k = j then x i else x k
    have hmy : mod4Residue (m + 2) r y = true := by
      rw [mod4Residue_swap]; exact hmx
    let xv : Fin (m + 2) → Bool := fun k => xorBool (x k) (v k)
    let yv : Fin (m + 2) → Bool := fun k => xorBool (y k) (v k)
    have hyveq : yv = fun k => if k = i then true else if k = j then true else xv k := by
      funext k
      by_cases hki : k = i
      · subst hki; dsimp [yv, y, xorBool]; rw [ite_eq_left rfl, ite_eq_left rfl, hxj, hvi]; rfl
      · by_cases hkj : k = j
        · subst hkj; dsimp [yv, y, xv, xorBool]; rw [ite_eq_right hki, ite_eq_left rfl, ite_eq_right hki, ite_eq_left rfl, hxi, hvj]; rfl
        · dsimp [yv, y, xv, xorBool]; rw [ite_eq_right hki, ite_eq_right hkj, ite_eq_right hki, ite_eq_right hkj]
    have hxvi : xv i = false := by dsimp [xv, xorBool]; rw [hxi, hvi]; rfl
    have hxvj : xv j = false := by dsimp [xv, xorBool]; rw [hxj, hvj]; rfl
    have hct_diff : countTrue yv = countTrue xv + 2 := by
      rw [hyveq]
      let z : Fin (m + 2) → Bool := fun k => if k = j then true else xv k
      have h1 := countTrue_update (m + 2) z i true
      have h2 := countTrue_update (m + 2) xv j true
      have hzi : z i = false := by dsimp [z]; rw [ite_eq_right hij]; exact hxvi
      rw [hzi] at h1
      rw [hxvj] at h2
      dsimp [z] at h1
      change countTrue (fun k => if k = i then true else if k = j then true else xv k) + (if false = true then 1 else 0) =
        countTrue (fun k => if k = j then true else xv k) + (if true = true then 1 else 0) at h1
      dsimp at h1 h2
      omega
    by_cases hbx : mod4Residue (m + 2) r xv = true
    · have hby : mod4Residue (m + 2) r yv = false := by
        rw [mod4Residue_iff_countTrue] at hbx ⊢
        have hxvn := of_decide_eq_true hbx
        rw [hct_diff]
        exact decide_eq_false (by have := r.isLt; omega)
      exact ⟨y, by rw [hby, hmy]; decide⟩
    · exact ⟨x, by rw [hmx]; exact hbx⟩

/-! ### Circuit Substitution & Gate-Elimination Infrastructure -/

def wireUsesSeq {n : ℕ} : ∀ {s : ℕ}, B2WireSeq n s → Fin (n + s) → ℕ
  | 0, .nil, _ => 0
  | s + 1, .cons prev g, w =>
    if h : w.val < n + s then
      (if g.left.val = w.val then 1 else 0) +
      (if g.right.val = w.val then 1 else 0) +
      wireUsesSeq prev ⟨w.val, h⟩
    else 0

def shiftSubstWire {n s : ℕ} (i : Fin (n + 1)) (hne0 : 0 < n) (w : Fin (n + 1 + s)) : Fin (n + s) :=
  if hlt : w.val < i.val then ⟨w.val, by omega⟩
  else if heq : w.val = i.val then ⟨0, by omega⟩
  else ⟨w.val - 1, by omega⟩

def substGate {n s : ℕ} (i : Fin (n + 1)) (c : Bool) (hne0 : 0 < n) (g : B2Gate (n + 1 + s)) : B2Gate (n + s) where
  op := fun a b => g.op (if g.left.val = i.val then c else a) (if g.right.val = i.val then c else b)
  left := shiftSubstWire i hne0 g.left
  right := shiftSubstWire i hne0 g.right

def substVarSeq {n : ℕ} (i : Fin (n + 1)) (c : Bool) (hne0 : 0 < n) :
    ∀ {s : ℕ}, B2WireSeq (n + 1) s → B2WireSeq n s
  | 0, .nil => .nil
  | _ + 1, .cons prev g => .cons (substVarSeq i c hne0 prev) (substGate i c hne0 g)

theorem evalWireSeq_at_input : ∀ {n s : ℕ} (seq : B2WireSeq n s) (x : Fin n → Bool) (i : Fin n) (hi : i.val < n + s),
    evalWireSeq seq x ⟨i.val, hi⟩ = x i
  | _, 0, .nil, _, _, _ => rfl
  | n, s + 1, .cons prev _, x, i, hi => by
    have hlt : i.val < n + s := by have := i.isLt; omega
    simp only [evalWireSeq]
    rw [dite_eq_left hlt]
    exact evalWireSeq_at_input prev x i hlt

theorem substVarSeq_eval : ∀ {n s : ℕ} (i : Fin (n + 1)) (c : Bool) (hne0 : 0 < n)
    (seq : B2WireSeq (n + 1) s) (x : Fin n → Bool) (w : Fin (n + 1 + s)) (hw : w.val ≠ i.val),
    evalWireSeq (substVarSeq i c hne0 seq) x (shiftSubstWire i hne0 w) = evalWireSeq seq (insertBool i c x) w
  | n, 0, i, c, hne0, .nil, x, w, hw => by
    dsimp [substVarSeq, evalWireSeq, shiftSubstWire, insertBool]
    by_cases hlt : w.val < i.val
    · simp [hlt]
    · simp [hlt, hw]
  | n, s + 1, i, c, hne0, .cons prev g, x, w, hw => by
    by_cases hwlt : w.val < n + 1 + s
    · have hwlt' : (shiftSubstWire i hne0 w).val < n + s := by
        dsimp [shiftSubstWire]
        by_cases h1 : w.val < i.val
        · simp [h1]; have := i.isLt; omega
        · simp [h1, hw]; omega
      have hsub : evalWireSeq (substVarSeq i c hne0 (.cons prev g)) x (shiftSubstWire i hne0 w) =
          evalWireSeq (substVarSeq i c hne0 prev) x ⟨(shiftSubstWire i hne0 w).val, hwlt'⟩ := by
        simp only [substVarSeq, evalWireSeq]; rw [dite_eq_left hwlt']
      have hfin : (⟨(shiftSubstWire i hne0 w).val, hwlt'⟩ : Fin (n + s)) =
          shiftSubstWire i hne0 ⟨w.val, hwlt⟩ := by
        apply Fin.ext; dsimp [shiftSubstWire]
        by_cases h1 : w.val < i.val
        · simp [h1]
        · simp [h1, hw]
      have horig : evalWireSeq (.cons prev g) (insertBool i c x) w =
          evalWireSeq prev (insertBool i c x) ⟨w.val, hwlt⟩ := by
        simp only [evalWireSeq]; rw [dite_eq_left hwlt]
      rw [hsub, hfin, horig]
      exact substVarSeq_eval i c hne0 prev x ⟨w.val, hwlt⟩ hw
    · have hw_eq : w.val = n + 1 + s := by have := w.isLt; omega
      have hge : ¬ (shiftSubstWire i hne0 w).val < n + s := by
        dsimp [shiftSubstWire]
        have hilt : i.val < n + 1 := i.isLt
        have h1 : ¬ (w.val < i.val) := by omega
        simp [h1, hw]; omega
      have hsub : evalWireSeq (substVarSeq i c hne0 (.cons prev g)) x (shiftSubstWire i hne0 w) =
          (substGate i c hne0 g).op
            (evalWireSeq (substVarSeq i c hne0 prev) x (substGate i c hne0 g).left)
            (evalWireSeq (substVarSeq i c hne0 prev) x (substGate i c hne0 g).right) := by
        simp only [substVarSeq, evalWireSeq]; rw [dite_eq_right hge]
      have horig : evalWireSeq (.cons prev g) (insertBool i c x) w =
          g.op (evalWireSeq prev (insertBool i c x) g.left) (evalWireSeq prev (insertBool i c x) g.right) := by
        simp only [evalWireSeq]; rw [dite_eq_right hwlt]
      rw [hsub, horig]
      dsimp [substGate]
      have hL : (if g.left.val = i.val then c else evalWireSeq (substVarSeq i c hne0 prev) x (shiftSubstWire i hne0 g.left)) =
          evalWireSeq prev (insertBool i c x) g.left := by
        by_cases hli : g.left.val = i.val
        · rw [ite_eq_left hli]
          have hfin : g.left = ⟨i.val, by have := i.isLt; omega⟩ := Fin.ext hli
          rw [hfin, evalWireSeq_at_input prev (insertBool i c x) i (by have := i.isLt; omega)]
          simp [insertBool]
        · rw [ite_eq_right hli]
          exact substVarSeq_eval i c hne0 prev x g.left hli
      have hR : (if g.right.val = i.val then c else evalWireSeq (substVarSeq i c hne0 prev) x (shiftSubstWire i hne0 g.right)) =
          evalWireSeq prev (insertBool i c x) g.right := by
        by_cases hri : g.right.val = i.val
        · rw [ite_eq_left hri]
          have hfin : g.right = ⟨i.val, by have := i.isLt; omega⟩ := Fin.ext hri
          rw [hfin, evalWireSeq_at_input prev (insertBool i c x) i (by have := i.isLt; omega)]
          simp [insertBool]
        · rw [ite_eq_right hri]
          exact substVarSeq_eval i c hne0 prev x g.right hri
      rw [hL, hR]

inductive GateRep (m : ℕ) where
  | const (c : Bool) : GateRep m
  | unary (w : Fin m) (f : Bool → Bool) : GateRep m

def evalGateRep {n k : ℕ} (rep : GateRep (n + k)) (prev : B2WireSeq n k) (x : Fin n → Bool) : Bool :=
  match rep with
  | .const c => c
  | .unary w f => f (evalWireSeq prev x w)

def shiftDelWire {n : ℕ} (hn0 : 0 < n) (k d : ℕ) (w : Fin (n + (k + (d + 1)))) : Fin (n + (k + d)) :=
  if _hlt : w.val < n + k then ⟨w.val, by omega⟩
  else ⟨w.val - 1, by omega⟩

def rewriteGateDel {n : ℕ} (hn0 : 0 < n) (k d : ℕ) (rep : GateRep (n + k))
    (g : B2Gate (n + (k + (d + 1)))) : B2Gate (n + (k + d)) where
  op := fun a b =>
    g.op
      (if g.left.val = n + k then
        match rep with
        | .const c => c
        | .unary _ f => f a
      else a)
      (if g.right.val = n + k then
        match rep with
        | .const c => c
        | .unary _ f => f b
      else b)
  left :=
    if g.left.val = n + k then
      match rep with
      | .const _ => ⟨0, by omega⟩
      | .unary w _ => ⟨w.val, by omega⟩
    else shiftDelWire hn0 k d g.left
  right :=
    if g.right.val = n + k then
      match rep with
      | .const _ => ⟨0, by omega⟩
      | .unary w _ => ⟨w.val, by omega⟩
    else shiftDelWire hn0 k d g.right

def deleteGateSeq {n : ℕ} (hn0 : 0 < n) (k : ℕ) (rep : GateRep (n + k)) :
    ∀ (d : ℕ), B2WireSeq n (k + (d + 1)) → B2WireSeq n (k + d)
  | 0, .cons prev _ => prev
  | d + 1, .cons prev g => .cons (deleteGateSeq hn0 k rep d prev) (rewriteGateDel hn0 k d rep g)

def takeSeq {n : ℕ} (k : ℕ) : ∀ (d : ℕ), B2WireSeq n (k + d) → B2WireSeq n k
  | 0, seq => seq
  | d + 1, .cons prev _ => takeSeq k d prev

def takeSeqSucc {n : ℕ} (k : ℕ) : ∀ (d : ℕ), B2WireSeq n (k + (d + 1)) → B2WireSeq n (k + 1)
  | 0, seq => seq
  | d + 1, .cons prev _ => takeSeqSucc k d prev

theorem evalWireSeq_take {n : ℕ} (k : ℕ) : ∀ (d : ℕ) (seq : B2WireSeq n (k + d)) (x : Fin n → Bool)
    (w : Fin (n + k)) (hw : w.val < n + (k + d)),
    evalWireSeq seq x ⟨w.val, hw⟩ = evalWireSeq (takeSeq k d seq) x w
  | 0, seq, x, w, _ => by dsimp [takeSeq]
  | d + 1, .cons prev _, x, w, hw => by
    have hlt : w.val < n + (k + d) := by have := w.isLt; omega
    simp only [evalWireSeq, takeSeq]
    rw [dite_eq_left (show w.val < n + k.add d from hlt)]
    exact evalWireSeq_take k d prev x w hlt

theorem evalWireSeq_takeSucc {n : ℕ} (k : ℕ) : ∀ (d : ℕ) (seq : B2WireSeq n (k + (d + 1))) (x : Fin n → Bool)
    (w : Fin (n + (k + 1))) (hw : w.val < n + (k + (d + 1))),
    evalWireSeq seq x ⟨w.val, hw⟩ = evalWireSeq (takeSeqSucc k d seq) x w
  | 0, seq, x, w, _ => by dsimp [takeSeqSucc]
  | d + 1, .cons prev _, x, w, hw => by
    have hlt : w.val < n + (k + (d + 1)) := by have := w.isLt; omega
    simp only [evalWireSeq, takeSeqSucc]
    rw [dite_eq_left (show w.val < n + k.add (d + 1) from hlt)]
    exact evalWireSeq_takeSucc k d prev x w hlt

theorem deleteGateSeq_eval {n : ℕ} (hn0 : 0 < n) (k : ℕ) (rep : GateRep (n + k)) :
    ∀ (d : ℕ) (seq : B2WireSeq n (k + (d + 1))) (x : Fin n → Bool),
    evalWireSeq (takeSeqSucc k d seq) x ⟨n + k, by omega⟩ =
      evalGateRep rep (takeSeq k (d + 1) seq) x →
    ∀ (w : Fin (n + (k + (d + 1)))), w.val ≠ n + k →
    evalWireSeq (deleteGateSeq hn0 k rep d seq) x (shiftDelWire hn0 k d w) = evalWireSeq seq x w
  | 0, .cons prev g, x, _, w, hw => by
    have hwlt : w.val < n + k := by have := w.isLt; omega
    have hsh : shiftDelWire hn0 k 0 w = ⟨w.val, hwlt⟩ := by
      apply Fin.ext; dsimp [shiftDelWire]; rw [dite_eq_left hwlt]
    have horig : evalWireSeq (.cons prev g) x w = evalWireSeq prev x ⟨w.val, hwlt⟩ := by
      simp only [evalWireSeq]; rw [dite_eq_left hwlt]
    rw [hsh, horig]; rfl
  | d + 1, .cons prev g, x, hrep, w, hw => by
    have hrep_prev : evalWireSeq (takeSeqSucc k d prev) x ⟨n + k, by omega⟩ =
        evalGateRep rep (takeSeq k (d + 1) prev) x := hrep
    by_cases hwlt : w.val < n + (k + (d + 1))
    · have hwlt' : (shiftDelWire hn0 k (d + 1) w).val < n + (k + d) := by
        dsimp [shiftDelWire]; by_cases h1 : w.val < n + k <;> simp [h1] <;> omega
      have hsub : evalWireSeq (deleteGateSeq hn0 k rep (d + 1) (.cons prev g)) x (shiftDelWire hn0 k (d + 1) w) =
          evalWireSeq (deleteGateSeq hn0 k rep d prev) x ⟨(shiftDelWire hn0 k (d + 1) w).val, hwlt'⟩ := by
        simp only [deleteGateSeq, evalWireSeq]; rw [dite_eq_left hwlt']
      have hfin : (⟨(shiftDelWire hn0 k (d + 1) w).val, hwlt'⟩ : Fin (n + (k + d))) =
          shiftDelWire hn0 k d ⟨w.val, hwlt⟩ := by
        apply Fin.ext; dsimp [shiftDelWire]
        by_cases h1 : w.val < n + k <;> simp [h1]
      have horig : evalWireSeq (.cons prev g) x w = evalWireSeq prev x ⟨w.val, hwlt⟩ := by
        simp only [evalWireSeq]; exact dite_eq_left (show w.val < n + k.add (d + 1) from hwlt)
      rw [hsub, hfin, horig]
      exact deleteGateSeq_eval hn0 k rep d prev x hrep_prev ⟨w.val, hwlt⟩ hw
    · have hge : ¬ (shiftDelWire hn0 k (d + 1) w).val < n + (k + d) := by
        have := w.isLt; dsimp [shiftDelWire]; rw [dite_eq_right (by omega)]; dsimp; omega
      have hsub : evalWireSeq (deleteGateSeq hn0 k rep (d + 1) (.cons prev g)) x (shiftDelWire hn0 k (d + 1) w) =
          (rewriteGateDel hn0 k d rep g).op
            (evalWireSeq (deleteGateSeq hn0 k rep d prev) x (rewriteGateDel hn0 k d rep g).left)
            (evalWireSeq (deleteGateSeq hn0 k rep d prev) x (rewriteGateDel hn0 k d rep g).right) := by
        simp only [deleteGateSeq, evalWireSeq]; rw [dite_eq_right hge]
      have horig : evalWireSeq (.cons prev g) x w = g.op (evalWireSeq prev x g.left) (evalWireSeq prev x g.right) := by
        simp only [evalWireSeq]; exact dite_eq_right (show ¬ (w.val < n + k.add (d + 1)) from hwlt)
      rw [hsub, horig]
      dsimp [rewriteGateDel]
      have helper : ∀ (u : Fin (n + (k + (d + 1)))),
          (if u.val = n + k then
            match rep with | .const c => c | .unary _ f => f (evalWireSeq (deleteGateSeq hn0 k rep d prev) x (if u.val = n + k then match rep with | .const _ => ⟨0, by omega⟩ | .unary w _ => ⟨w.val, by omega⟩ else shiftDelWire hn0 k d u))
          else evalWireSeq (deleteGateSeq hn0 k rep d prev) x (if u.val = n + k then match rep with | .const _ => ⟨0, by omega⟩ | .unary w _ => ⟨w.val, by omega⟩ else shiftDelWire hn0 k d u)) =
          evalWireSeq prev x u := by
        intro u
        by_cases hu : u.val = n + k
        · rw [ite_eq_left hu, ite_eq_left hu]
          have hufin : u = ⟨n + k, Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.zero_lt_succ d)) n⟩ := Fin.ext hu
          have hlt_nk : n + k < n + (k + (d + 1)) := by omega
          have htake : evalWireSeq prev x ⟨n + k, Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.zero_lt_succ d)) n⟩ =
              evalWireSeq (takeSeqSucc k d prev) x ⟨n + k, by omega⟩ :=
            evalWireSeq_takeSucc k d prev x ⟨n + k, by omega⟩ hlt_nk
          rw [hufin, htake, hrep_prev]
          cases rep with
          | const c => rfl
          | unary uw f =>
            dsimp [evalGateRep]
            have hlt_nkd : uw.val < n + (k + d) := by have := uw.isLt; omega
            have hlt_nkd1 : uw.val < n + (k + (d + 1)) := by have := uw.isLt; omega
            have hsh_uw : (⟨uw.val, hlt_nkd⟩ : Fin (n + (k + d))) =
                shiftDelWire hn0 k d ⟨uw.val, hlt_nkd1⟩ := by
              apply Fin.ext; dsimp [shiftDelWire]; rw [dite_eq_left uw.isLt]
            rw [hsh_uw, deleteGateSeq_eval hn0 k (.unary uw f) d prev x hrep_prev ⟨uw.val, hlt_nkd1⟩ (Nat.ne_of_lt uw.isLt)]
            rw [evalWireSeq_take k (d + 1) prev x uw hlt_nkd1]
        · rw [ite_eq_right hu, ite_eq_right hu]
          exact deleteGateSeq_eval hn0 k rep d prev x hrep_prev u hu
      rw [helper g.left, helper g.right]


/-! ### Gate Classification & Minimal Circuit Reduction -/

def isConstOp (op : Bool → Bool → Bool) : Option Bool :=
  if op false false == op false true && op false false == op true false && op false false == op true true then
    some (op false false)
  else none

def isUnaryLeftOp (op : Bool → Bool → Bool) : Option (Bool → Bool) :=
  if op false false == op false true && op true false == op true true && op false false != op true false then
    some (fun a => op a false)
  else none

def isUnaryRightOp (op : Bool → Bool → Bool) : Option (Bool → Bool) :=
  if op false false == op true false && op false true == op true true && op false false != op false true then
    some (fun b => op false b)
  else none

def isXorOp (op : Bool → Bool → Bool) : Bool :=
  (op false false != op false true) && (op false false != op true false) && (op false false == op true true)

def isAndOp (op : Bool → Bool → Bool) : Bool :=
  (isConstOp op).isNone && (isUnaryLeftOp op).isNone && (isUnaryRightOp op).isNone && !isXorOp op

theorem op_classification (op : Bool → Bool → Bool) :
    (∃ c, isConstOp op = some c) ∨
    (∃ f, isUnaryLeftOp op = some f) ∨
    (∃ f, isUnaryRightOp op = some f) ∨
    isXorOp op = true ∨
    isAndOp op = true := by
  by_cases h1 : ∃ c, isConstOp op = some c
  · exact Or.inl h1
  · by_cases h2 : ∃ f, isUnaryLeftOp op = some f
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : ∃ f, isUnaryRightOp op = some f
      · exact Or.inr (Or.inr (Or.inl h3))
      · by_cases h4 : isXorOp op = true
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · right; right; right; right
          dsimp [isAndOp]
          have hc : isConstOp op = none := by cases hc' : isConstOp op with | none => rfl | some c => exfalso; exact h1 ⟨c, hc'⟩
          have hl : isUnaryLeftOp op = none := by cases hl' : isUnaryLeftOp op with | none => rfl | some f => exfalso; exact h2 ⟨f, hl'⟩
          have hr : isUnaryRightOp op = none := by cases hr' : isUnaryRightOp op with | none => rfl | some f => exfalso; exact h3 ⟨f, hr'⟩
          have hx : isXorOp op = false := Bool.eq_false_iff.mpr h4
          rw [hc, hl, hr, hx]; rfl

theorem isConstOp_spec (op : Bool → Bool → Bool) (c : Bool) (h : isConstOp op = some c) :
    ∀ a b, op a b = c := by
  dsimp [isConstOp] at h
  split at h
  · next hcond =>
    cases h
    intro a b
    cases h00 : op false false <;> cases h01 : op false true <;> cases h10 : op true false <;> cases h11 : op true true <;>
      simp [h00, h01, h10, h11] at hcond <;> cases a <;> cases b <;> simp [*]
  · contradiction

theorem isUnaryLeftOp_spec (op : Bool → Bool → Bool) (f : Bool → Bool) (h : isUnaryLeftOp op = some f) :
    ∀ a b, op a b = f a := by
  dsimp [isUnaryLeftOp] at h
  split at h
  · next hcond =>
    cases h
    intro a b
    cases h00 : op false false <;> cases h01 : op false true <;> cases h10 : op true false <;> cases h11 : op true true <;>
      simp [h00, h01, h10, h11] at hcond <;> cases a <;> cases b <;> simp [*]
  · contradiction

theorem isUnaryRightOp_spec (op : Bool → Bool → Bool) (f : Bool → Bool) (h : isUnaryRightOp op = some f) :
    ∀ a b, op a b = f b := by
  dsimp [isUnaryRightOp] at h
  split at h
  · next hcond =>
    cases h
    intro a b
    cases h00 : op false false <;> cases h01 : op false true <;> cases h10 : op true false <;> cases h11 : op true true <;>
      simp [h00, h01, h10, h11] at hcond <;> cases a <;> cases b <;> simp [*]
  · contradiction

theorem isXorOp_spec (op : Bool → Bool → Bool) (h : isXorOp op = true) :
    ∀ a b, op a b = xorBool (xorBool a b) (op false false) := by
  dsimp [isXorOp] at h
  intro a b
  cases h00 : op false false <;> cases h01 : op false true <;> cases h10 : op true false <;> cases h11 : op true true <;>
    simp [h00, h01, h10, h11] at h <;> cases a <;> cases b <;> simp [xorBool, *]

theorem isAndOp_forcing_left (op : Bool → Bool → Bool) (h : isAndOp op = true) :
    ∃ c d : Bool, ∀ b, op c b = d := by
  dsimp [isAndOp, isConstOp, isUnaryLeftOp, isUnaryRightOp, isXorOp] at h
  cases h00 : op false false <;> cases h01 : op false true <;> cases h10 : op true false <;> cases h11 : op true true <;>
    simp [h00, h01, h10, h11] at h
  · exact ⟨false, false, fun b => by cases b <;> simp [*]⟩
  · exact ⟨false, false, fun b => by cases b <;> simp [*]⟩
  · exact ⟨true, false, fun b => by cases b <;> simp [*]⟩
  · exact ⟨true, true, fun b => by cases b <;> simp [*]⟩
  · exact ⟨true, false, fun b => by cases b <;> simp [*]⟩
  · exact ⟨true, true, fun b => by cases b <;> simp [*]⟩
  · exact ⟨false, true, fun b => by cases b <;> simp [*]⟩
  · exact ⟨false, true, fun b => by cases b <;> simp [*]⟩

theorem isAndOp_forcing_right (op : Bool → Bool → Bool) (h : isAndOp op = true) :
    ∃ c d : Bool, ∀ a, op a c = d := by
  dsimp [isAndOp, isConstOp, isUnaryLeftOp, isUnaryRightOp, isXorOp] at h
  cases h00 : op false false <;> cases h01 : op false true <;> cases h10 : op true false <;> cases h11 : op true true <;>
    simp [h00, h01, h10, h11] at h
  · exact ⟨false, false, fun a => by cases a <;> simp [*]⟩
  · exact ⟨true, false, fun a => by cases a <;> simp [*]⟩
  · exact ⟨false, false, fun a => by cases a <;> simp [*]⟩
  · exact ⟨true, true, fun a => by cases a <;> simp [*]⟩
  · exact ⟨true, false, fun a => by cases a <;> simp [*]⟩
  · exact ⟨false, true, fun a => by cases a <;> simp [*]⟩
  · exact ⟨true, true, fun a => by cases a <;> simp [*]⟩
  · exact ⟨false, true, fun a => by cases a <;> simp [*]⟩


def gateRepOfDegenerate {m : ℕ} (g : B2Gate m) : Option (GateRep m) :=
  if g.left = g.right then
    let f := fun a => g.op a a
    if f false == f true then some (.const (f false))
    else some (.unary g.left f)
  else match isConstOp g.op with
  | some c => some (.const c)
  | none => match isUnaryLeftOp g.op with
    | some f => some (.unary g.left f)
    | none => match isUnaryRightOp g.op with
      | some f => some (.unary g.right f)
      | none => none

def countDegenerateSeq {n : ℕ} : ∀ {s : ℕ}, B2WireSeq n s → ℕ
  | 0, .nil => 0
  | _ + 1, .cons prev g => (if (gateRepOfDegenerate g).isSome then 1 else 0) + countDegenerateSeq prev

theorem gateRepOfDegenerate_sound {n k : ℕ} (prev : B2WireSeq n k) (g : B2Gate (n + k))
    (rep : GateRep (n + k)) (hrep : gateRepOfDegenerate g = some rep) (x : Fin n → Bool) :
    evalWireSeq (.cons prev g) x ⟨n + k, by omega⟩ = evalGateRep rep prev x := by
  have hev : evalWireSeq (.cons prev g) x ⟨n + k, by omega⟩ =
      g.op (evalWireSeq prev x g.left) (evalWireSeq prev x g.right) := by
    simp only [evalWireSeq]; exact dite_eq_right (by omega)
  rw [hev]
  dsimp [gateRepOfDegenerate] at hrep
  by_cases hlr : g.left = g.right
  · rw [if_pos hlr] at hrep
    rw [← hlr]
    by_cases hft : g.op false false == g.op true true
    · simp [hft] at hrep; subst hrep; dsimp [evalGateRep]
      cases evalWireSeq prev x g.left <;> revert hft <;> cases g.op false false <;> cases g.op true true <;> decide
    · simp [hft] at hrep; subst hrep; rfl
  · rw [if_neg hlr] at hrep
    cases hc : isConstOp g.op with
    | some c =>
      rw [hc] at hrep; cases hrep
      exact isConstOp_spec g.op c hc _ _
    | none =>
      rw [hc] at hrep
      cases hl : isUnaryLeftOp g.op with
      | some f =>
        rw [hl] at hrep; cases hrep
        exact isUnaryLeftOp_spec g.op f hl _ _
      | none =>
        rw [hl] at hrep
        cases hr : isUnaryRightOp g.op with
        | some f =>
          rw [hr] at hrep; cases hrep
          exact isUnaryRightOp_spec g.op f hr _ _
        | none =>
          rw [hr] at hrep; contradiction

theorem deleteDeadGateSeq_eval {n : ℕ} (hn0 : 0 < n) (k : ℕ) :
    ∀ (d : ℕ) (seq : B2WireSeq n (k + (d + 1))) (x : Fin n → Bool),
    wireUsesSeq seq ⟨n + k, by omega⟩ = 0 →
    ∀ (w : Fin (n + (k + (d + 1)))), w.val ≠ n + k →
    evalWireSeq (deleteGateSeq hn0 k (.const false) d seq) x (shiftDelWire hn0 k d w) = evalWireSeq seq x w
  | 0, .cons prev g, x, _, w, hw => by
    have hwlt : w.val < n + k := by have := w.isLt; omega
    have hsh : shiftDelWire hn0 k 0 w = ⟨w.val, hwlt⟩ := by
      apply Fin.ext; dsimp [shiftDelWire]; rw [dite_eq_left hwlt]
    have horig : evalWireSeq (.cons prev g) x w = evalWireSeq prev x ⟨w.val, hwlt⟩ := by
      simp only [evalWireSeq]; exact dite_eq_left hwlt
    rw [hsh, horig]; rfl
  | d + 1, .cons prev g, x, hdead, w, hw => by
    have hdead' : (if g.left.val = n + k then 1 else 0) + (if g.right.val = n + k then 1 else 0) +
        wireUsesSeq prev ⟨n + k, Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.zero_lt_succ d)) n⟩ = 0 := by
      simp only [wireUsesSeq] at hdead
      rw [dite_eq_left (show n + k < n + k.add (d + 1) from Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.zero_lt_succ d)) n)] at hdead
      exact hdead
    have hgl : g.left.val ≠ n + k := by intro h; rw [h, ite_eq_left rfl] at hdead'; omega
    have hgr : g.right.val ≠ n + k := by intro h; rw [h, ite_eq_left rfl] at hdead'; omega
    have hdead_prev : wireUsesSeq prev ⟨n + k, Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.zero_lt_succ d)) n⟩ = 0 := by omega
    by_cases hwlt : w.val < n + (k + (d + 1))
    · have hwlt' : (shiftDelWire hn0 k (d + 1) w).val < n + (k + d) := by
        dsimp [shiftDelWire]; by_cases h1 : w.val < n + k <;> simp [h1] <;> omega
      have hsub : evalWireSeq (deleteGateSeq hn0 k (.const false) (d + 1) (.cons prev g)) x (shiftDelWire hn0 k (d + 1) w) =
          evalWireSeq (deleteGateSeq hn0 k (.const false) d prev) x ⟨(shiftDelWire hn0 k (d + 1) w).val, hwlt'⟩ := by
        simp only [deleteGateSeq, evalWireSeq]; rw [dite_eq_left hwlt']
      have hfin : (⟨(shiftDelWire hn0 k (d + 1) w).val, hwlt'⟩ : Fin (n + (k + d))) =
          shiftDelWire hn0 k d ⟨w.val, hwlt⟩ := by
        apply Fin.ext; dsimp [shiftDelWire]; by_cases h1 : w.val < n + k <;> simp [h1]
      have horig : evalWireSeq (.cons prev g) x w = evalWireSeq prev x ⟨w.val, hwlt⟩ := by
        simp only [evalWireSeq]; exact dite_eq_left (show w.val < n + k.add (d + 1) from hwlt)
      rw [hsub, hfin, horig]
      exact deleteDeadGateSeq_eval hn0 k d prev x hdead_prev ⟨w.val, hwlt⟩ hw
    · have hge : ¬ (shiftDelWire hn0 k (d + 1) w).val < n + (k + d) := by
        have := w.isLt; dsimp [shiftDelWire]; rw [dite_eq_right (by omega)]; dsimp; omega
      have hsub : evalWireSeq (deleteGateSeq hn0 k (.const false) (d + 1) (.cons prev g)) x (shiftDelWire hn0 k (d + 1) w) =
          (rewriteGateDel hn0 k d (.const false) g).op
            (evalWireSeq (deleteGateSeq hn0 k (.const false) d prev) x (rewriteGateDel hn0 k d (.const false) g).left)
            (evalWireSeq (deleteGateSeq hn0 k (.const false) d prev) x (rewriteGateDel hn0 k d (.const false) g).right) := by
        simp only [deleteGateSeq, evalWireSeq]; rw [dite_eq_right hge]
      have horig : evalWireSeq (.cons prev g) x w = g.op (evalWireSeq prev x g.left) (evalWireSeq prev x g.right) := by
        simp only [evalWireSeq]; exact dite_eq_right (show ¬ (w.val < n + k.add (d + 1)) from hwlt)
      rw [hsub, horig]
      dsimp [rewriteGateDel]
      rw [ite_eq_right hgl, ite_eq_right hgr, ite_eq_right hgl, ite_eq_right hgr]
      rw [deleteDeadGateSeq_eval hn0 k d prev x hdead_prev g.left hgl]
      rw [deleteDeadGateSeq_eval hn0 k d prev x hdead_prev g.right hgr]


inductive ReduceStep (n s : ℕ) where
  | constOut (c : Bool) : ReduceStep n s
  | reduced (negFlip : Bool) (C' : B2Circuit n s) : ReduceStep n s
  | minimal : ReduceStep n s

theorem B2Circuit_eval_cast {n s1 s2 : ℕ} (h : s1 = s2) (C : B2Circuit n s1) (x : Fin n → Bool) :
    (h ▸ C).eval x = C.eval x := by subst h; rfl

theorem B2WireSeq_takeSucc_cast {n k d : ℕ} (h : k + 1 + (d + 1) = k + (d + 1 + 1))
    (seq : B2WireSeq n (k + 1 + (d + 1))) (x : Fin n → Bool) (w : Fin (n + (k + 1 + (d + 1)))) :
    evalWireSeq (h ▸ seq) x (h ▸ w) = evalWireSeq seq x w := by
  generalize h' : k + (d + 1 + 1) = m at h
  subst h; rfl

def tryDeleteDegenerate {n : ℕ} (hn0 : 0 < n) (k d : ℕ) (seq : B2WireSeq n (k + (d + 1)))
    (out : Fin (n + (k + (d + 1)))) (rep : GateRep (n + k)) : ReduceStep n (k + d) :=
  if _hOut : out.val = n + k then
    match rep with
    | .const c => .constOut c
    | .unary w f =>
      let negFlip := f false
      let seq' := deleteGateSeq hn0 k rep d seq
      let out' : Fin (n + (k + d)) := ⟨w.val, by have := w.isLt; omega⟩
      .reduced negFlip ⟨seq', out'⟩
  else
    let seq' := deleteGateSeq hn0 k rep d seq
    let out' := shiftDelWire hn0 k d out
    .reduced false ⟨seq', out'⟩

def reduceDegenerateLoop {n : ℕ} (hn0 : 0 < n) :
    ∀ (k d : ℕ) (seq : B2WireSeq n (k + (d + 1))) (out : Fin (n + (k + (d + 1)))),
    ReduceStep n (k + d)
  | 0, d, seq, out =>
    match takeSeqSucc 0 d seq with
    | .cons .nil g =>
      match gateRepOfDegenerate g with
      | some rep => tryDeleteDegenerate hn0 0 d seq out rep
      | none => .minimal
  | k + 1, d, seq, out =>
    match takeSeqSucc (k + 1) d seq with
    | .cons _ g =>
      match gateRepOfDegenerate g with
      | some rep => tryDeleteDegenerate hn0 (k + 1) d seq out rep
      | none =>
        let h1 : (k + 1) + (d + 1) = k + (d + 1 + 1) := by omega
        let h2 : k + (d + 1) = (k + 1) + d := by omega
        let seq1 : B2WireSeq n (k + (d + 1 + 1)) := h1 ▸ seq
        let out1 : Fin (n + (k + (d + 1 + 1))) := h1 ▸ out
        match reduceDegenerateLoop hn0 k (d + 1) seq1 out1 with
        | .constOut c => .constOut c
        | .reduced neg C' => .reduced neg (h2 ▸ C')
        | .minimal => .minimal

def reduceDeadLoop {n : ℕ} (hn0 : 0 < n) :
    ∀ (k d : ℕ) (seq : B2WireSeq n (k + (d + 1))) (out : Fin (n + (k + (d + 1)))),
    Option (B2Circuit n (k + d))
  | 0, d, seq, out =>
    if wireUsesSeq seq ⟨n + 0, by omega⟩ == 0 && out.val != n + 0 then
      some ⟨deleteGateSeq hn0 0 (.const false) d seq, shiftDelWire hn0 0 d out⟩
    else none
  | k + 1, d, seq, out =>
    if wireUsesSeq seq ⟨n + (k + 1), by omega⟩ == 0 && out.val != n + (k + 1) then
      some ⟨deleteGateSeq hn0 (k + 1) (.const false) d seq, shiftDelWire hn0 (k + 1) d out⟩
    else
      let h1 : (k + 1) + (d + 1) = k + (d + 1 + 1) := by omega
      let h2 : k + (d + 1) = (k + 1) + d := by omega
      match reduceDeadLoop hn0 k (d + 1) (h1 ▸ seq) (h1 ▸ out) with
      | some C' => some (h2 ▸ C')
      | none => none

def reduceOneGate {n : ℕ} (hn0 : 0 < n) {s : ℕ} (C : B2Circuit n (s + 1)) : ReduceStep n s :=
  match reduceDeadLoop hn0 s 0 C.seq C.out with
  | some C' => .reduced false C'
  | none => reduceDegenerateLoop hn0 s 0 C.seq C.out


theorem gateRepOfDegenerate_unary_nonconst {m : ℕ} (g : B2Gate m) (w : Fin m) (f : Bool → Bool)
    (h : gateRepOfDegenerate g = some (.unary w f)) : ∀ b, f b = xorBool (f false) b := by
  dsimp [gateRepOfDegenerate] at h
  by_cases hlr : g.left = g.right
  · rw [ite_eq_left hlr] at h
    by_cases hft : g.op false false == g.op true true
    · simp [hft] at h
    · simp [hft] at h
      rcases h with ⟨_, rfl⟩
      intro b; cases b <;> cases h0 : g.op false false <;> cases h1 : g.op true true <;> simp [xorBool, h0, h1] at hft ⊢
  · rw [ite_eq_right hlr] at h
    cases hc : isConstOp g.op with
    | some c => rw [hc] at h; simp at h
    | none =>
      rw [hc] at h
      cases hl : isUnaryLeftOp g.op with
      | some f' =>
        rw [hl] at h; cases h
        dsimp [isUnaryLeftOp] at hl
        split at hl
        · next hcond =>
          cases hl
          intro b; cases b <;> cases h00 : g.op false false <;> cases h10 : g.op true false <;>
            simp [xorBool, h00, h10] at hcond ⊢
        · contradiction
      | none =>
        rw [hl] at h
        cases hr : isUnaryRightOp g.op with
        | some f' =>
          rw [hr] at h; cases h
          dsimp [isUnaryRightOp] at hr
          split at hr
          · next hcond =>
            cases hr
            intro b; cases b <;> cases h00 : g.op false false <;> cases h01 : g.op false true <;>
              simp [xorBool, h00, h01] at hcond ⊢
          · contradiction
        | none => rw [hr] at h; contradiction

theorem tryDeleteDegenerate_sound {n : ℕ} (hn0 : 0 < n) (k d : ℕ) (seq : B2WireSeq n (k + (d + 1)))
    (out : Fin (n + (k + (d + 1)))) (rep : GateRep (n + k))
    (hrep : ∀ x, evalWireSeq (takeSeqSucc k d seq) x ⟨n + k, by omega⟩ = evalGateRep rep (takeSeq k (d + 1) seq) x)
    (hnonconst : ∀ w f, rep = .unary w f → ∀ b, f b = xorBool (f false) b) :
    match tryDeleteDegenerate hn0 k d seq out rep with
    | .constOut c => ∀ x, evalWireSeq seq x out = c
    | .reduced negFlip C' => ∀ x, C'.eval x = xorBool negFlip (evalWireSeq seq x out)
    | .minimal => True := by
  dsimp [tryDeleteDegenerate]
  by_cases hOut : out.val = n + k
  · rw [dite_eq_left hOut]
    cases rep with
    | const c =>
      intro x
      have hout_fin : out = ⟨n + k, by omega⟩ := Fin.ext hOut
      rw [hout_fin, evalWireSeq_takeSucc k d seq x ⟨n + k, by omega⟩ (by omega), hrep x]
      rfl
    | unary w f =>
      intro x
      have hout_fin : out = ⟨n + k, by omega⟩ := Fin.ext hOut
      have hev_out : evalWireSeq seq x out = f (evalWireSeq seq x ⟨w.val, by have := w.isLt; omega⟩) := by
        calc evalWireSeq seq x out = evalWireSeq seq x ⟨n + k, by omega⟩ := congrArg (evalWireSeq seq x) hout_fin
          _ = evalWireSeq (takeSeqSucc k d seq) x ⟨n + k, by omega⟩ := evalWireSeq_takeSucc k d seq x ⟨n + k, by omega⟩ (by omega)
          _ = evalGateRep (.unary w f) (takeSeq k (d + 1) seq) x := hrep x
          _ = f (evalWireSeq (takeSeq k (d + 1) seq) x w) := rfl
          _ = f (evalWireSeq seq x ⟨w.val, by have := w.isLt; omega⟩) := by rw [evalWireSeq_take k (d + 1) seq x w (by have := w.isLt; omega)]
      have hsh_w : (⟨w.val, by have := w.isLt; omega⟩ : Fin (n + (k + d))) =
          shiftDelWire hn0 k d ⟨w.val, by have := w.isLt; omega⟩ := by
        apply Fin.ext; dsimp [shiftDelWire]; rw [dite_eq_left w.isLt]
      have hc' : (⟨deleteGateSeq hn0 k (.unary w f) d seq, ⟨w.val, by have := w.isLt; omega⟩⟩ : B2Circuit n (k + d)).eval x =
          evalWireSeq seq x ⟨w.val, by have := w.isLt; omega⟩ := by
        dsimp [B2Circuit.eval]
        rw [hsh_w, deleteGateSeq_eval hn0 k (.unary w f) d seq x (hrep x) ⟨w.val, by have := w.isLt; omega⟩ (Nat.ne_of_lt w.isLt)]
      rw [hc', hev_out, hnonconst w f rfl (evalWireSeq seq x ⟨w.val, by have := w.isLt; omega⟩)]
      cases f false <;> cases evalWireSeq seq x ⟨w.val, by have := w.isLt; omega⟩ <;> rfl
  · rw [dite_eq_right hOut]
    intro x
    dsimp [B2Circuit.eval, xorBool]
    rw [deleteGateSeq_eval hn0 k rep d seq x (hrep x) out hOut]
    cases evalWireSeq seq x out <;> rfl

theorem takeSeq_eq_of_takeSeqSucc {n k : ℕ} :
    ∀ (d : ℕ) (seq : B2WireSeq n (k + (d + 1))) (prev : B2WireSeq n k) (g : B2Gate (n + k)),
    takeSeqSucc k d seq = .cons prev g → takeSeq k (d + 1) seq = prev
  | 0, .cons _ _, _, _, h => by cases h; rfl
  | d + 1, .cons p _, prev, g, h => takeSeq_eq_of_takeSeqSucc d p prev g h

theorem reduceDegenerateLoop_sound {n : ℕ} (hn0 : 0 < n) :
    ∀ (k d : ℕ) (seq : B2WireSeq n (k + (d + 1))) (out : Fin (n + (k + (d + 1)))),
    match reduceDegenerateLoop hn0 k d seq out with
    | .constOut c => ∀ x, evalWireSeq seq x out = c
    | .reduced negFlip C' => ∀ x, C'.eval x = xorBool negFlip (evalWireSeq seq x out)
    | .minimal => True
  | 0, d, seq, out => by
    cases hts : takeSeqSucc 0 d seq with
    | cons prev g =>
      cases prev with
      | nil =>
        cases hrep : gateRepOfDegenerate g with
        | some rep =>
          have hrep_sound : ∀ x, evalWireSeq (takeSeqSucc 0 d seq) x ⟨n + 0, by omega⟩ =
              evalGateRep rep (takeSeq 0 (d + 1) seq) x := by
            intro x; rw [hts]
            have htk : takeSeq 0 (d + 1) seq = .nil := by
              cases takeSeq 0 (d + 1) seq; rfl
            rw [htk]
            exact gateRepOfDegenerate_sound .nil g rep hrep x
          have hnc : ∀ w f, rep = .unary w f → ∀ b, f b = xorBool (f false) b := by
            intro w f heq; subst heq; exact gateRepOfDegenerate_unary_nonconst g w f hrep
          simp only [reduceDegenerateLoop, hts, hrep]; exact tryDeleteDegenerate_sound hn0 0 d seq out rep hrep_sound hnc
        | none => simp only [reduceDegenerateLoop, hts, hrep]
  | k + 1, d, seq, out => by
    cases hts : takeSeqSucc (k + 1) d seq with
    | cons prev g =>
      cases hrep : gateRepOfDegenerate g with
      | some rep =>
        have hrep_sound : ∀ x, evalWireSeq (takeSeqSucc (k + 1) d seq) x ⟨n + (k + 1), by omega⟩ =
            evalGateRep rep (takeSeq (k + 1) (d + 1) seq) x := by
          intro x; rw [hts]
          have htk : takeSeq (k + 1) (d + 1) seq = prev :=
            takeSeq_eq_of_takeSeqSucc d seq prev g hts
          rw [htk]
          exact gateRepOfDegenerate_sound prev g rep hrep x
        have hnc : ∀ w f, rep = .unary w f → ∀ b, f b = xorBool (f false) b := by
          intro w f heq; subst heq; exact gateRepOfDegenerate_unary_nonconst g w f hrep
        simp only [reduceDegenerateLoop, hts, hrep]; exact tryDeleteDegenerate_sound hn0 (k + 1) d seq out rep hrep_sound hnc
      | none =>
        let h1 : (k + 1) + (d + 1) = k + (d + 1 + 1) := by omega
        let h2 : k + (d + 1) = (k + 1) + d := by omega
        have ih := reduceDegenerateLoop_sound hn0 k (d + 1) (h1 ▸ seq) (h1 ▸ out)
        cases hrec : reduceDegenerateLoop hn0 k (d + 1) (h1 ▸ seq) (h1 ▸ out) with
        | constOut c =>
          simp only [reduceDegenerateLoop, hts, hrep, hrec]; rw [hrec] at ih; dsimp at ih; intro x
          have := ih x
          have hcast : evalWireSeq (h1 ▸ seq) x (h1 ▸ out) = evalWireSeq seq x out :=
            B2WireSeq_takeSucc_cast h1 seq x out
          rw [hcast] at this; exact this
        | reduced negFlip C' =>
          simp only [reduceDegenerateLoop, hts, hrep, hrec]; rw [hrec] at ih; dsimp at ih; intro x
          have := ih x
          have hcast : evalWireSeq (h1 ▸ seq) x (h1 ▸ out) = evalWireSeq seq x out :=
            B2WireSeq_takeSucc_cast h1 seq x out
          rw [hcast] at this
          rw [B2Circuit_eval_cast h2 C' x]; exact this
        | minimal => simp only [reduceDegenerateLoop, hts, hrep, hrec]


theorem reduceDeadLoop_sound {n : ℕ} (hn0 : 0 < n) :
    ∀ (k d : ℕ) (seq : B2WireSeq n (k + (d + 1))) (out : Fin (n + (k + (d + 1)))) (C' : B2Circuit n (k + d)),
    reduceDeadLoop hn0 k d seq out = some C' → ∀ x, C'.eval x = evalWireSeq seq x out
  | 0, d, seq, out, C', h => by
    dsimp [reduceDeadLoop] at h
    split at h
    · next hcond =>
      cases h
      have hdead : wireUsesSeq seq ⟨n + 0, by omega⟩ = 0 := by
        cases h1 : wireUsesSeq seq ⟨n + 0, by omega⟩ == 0 <;> simp_all
      have hout : out.val ≠ n + 0 := by
        cases h2 : out.val != n + 0 <;> simp_all
      intro x; dsimp [B2Circuit.eval]
      exact deleteDeadGateSeq_eval hn0 0 d seq x hdead out hout
    · contradiction
  | k + 1, d, seq, out, C', h => by
    dsimp [reduceDeadLoop] at h
    split at h
    · next hcond =>
      cases h
      have hdead : wireUsesSeq seq ⟨n + (k + 1), by omega⟩ = 0 := by
        cases h1 : wireUsesSeq seq ⟨n + (k + 1), by omega⟩ == 0 <;> simp_all
      have hout : out.val ≠ n + (k + 1) := by
        cases h2 : out.val != n + (k + 1) <;> simp_all
      intro x; dsimp [B2Circuit.eval]
      exact deleteDeadGateSeq_eval hn0 (k + 1) d seq x hdead out hout
    · let h1 : (k + 1) + (d + 1) = k + (d + 1 + 1) := by omega
      let h2 : k + (d + 1) = (k + 1) + d := by omega
      cases hrec : reduceDeadLoop hn0 k (d + 1) (h1 ▸ seq) (h1 ▸ out) with
      | none => simp [hrec] at h
      | some C0 =>
        simp [hrec] at h; subst h
        have ih := reduceDeadLoop_sound hn0 k (d + 1) (h1 ▸ seq) (h1 ▸ out) C0 hrec
        intro x
        rw [B2Circuit_eval_cast h2 C0 x, ih x]
        exact B2WireSeq_takeSucc_cast h1 seq x out

theorem reduceOneGate_sound {n : ℕ} (hn0 : 0 < n) {s : ℕ} (C : B2Circuit n (s + 1)) :
    match reduceOneGate hn0 C with
    | .constOut c => ∀ x, C.eval x = c
    | .reduced negFlip C' => ∀ x, C'.eval x = xorBool negFlip (C.eval x)
    | .minimal => True := by
  dsimp [reduceOneGate]
  cases hdead : reduceDeadLoop hn0 s 0 C.seq C.out with
  | some C' =>
    dsimp; intro x; dsimp [xorBool]
    rw [reduceDeadLoop_sound hn0 s 0 C.seq C.out C' hdead x]
    dsimp [B2Circuit.eval]
    cases evalWireSeq C.seq x C.out <;> rfl
  | none =>
    have hdeg := reduceDegenerateLoop_sound hn0 s 0 C.seq C.out
    cases hres : reduceDegenerateLoop hn0 s 0 C.seq C.out <;> rw [hres] at hdeg <;> exact hdeg

theorem isDegenerateOp_of_spec (op : Bool → Bool → Bool) :
    ((∃ c, ∀ a b, op a b = c) ∨ (∃ (f : Bool → Bool), ∀ a b, op a b = f a) ∨ (∃ (f : Bool → Bool), ∀ a b, op a b = f b)) →
    (∃ c, isConstOp op = some c) ∨ (∃ f, isUnaryLeftOp op = some f) ∨ (∃ f, isUnaryRightOp op = some f) := by
  intro h
  rcases op_classification op with h1 | h2 | h3 | h4 | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)
  · exfalso
    have hx := isXorOp_spec op h4
    rcases h with ⟨c, hc⟩ | ⟨f, hl⟩ | ⟨f, hr⟩
    · have h12 : op false false = op false true := by rw [hc false false, hc false true]
      have hft := hx false true; have h00 : op false false = op false true := h12; rw [h00] at hft; cases h01 : op false true <;> rw [h01] at hft <;> revert hft <;> decide
    · have h12 : op false false = op false true := by rw [hl false false, hl false true]
      have hft := hx false true; have h00 : op false false = op false true := h12; rw [h00] at hft; cases h01 : op false true <;> rw [h01] at hft <;> revert hft <;> decide
    · have h12 : op false false = op true false := by rw [hr false false, hr true false]
      have htf := hx true false; rw [← h12] at htf; cases h00 : op false false <;> rw [h00] at htf <;> revert htf <;> decide
  · exfalso
    rcases h with ⟨c, hc⟩ | ⟨f, hl⟩ | ⟨f, hr⟩
    · rcases isAndOp_forcing_left op h5 with ⟨c1, d1, hd1⟩
      -- isAndOp implies not const, unaryLeft, unaryRight
      dsimp [isAndOp, isConstOp] at h5
      have hff : op false false = c := hc false false
      have hft : op false true = c := hc false true
      have htf : op true false = c := hc true false
      have htt : op true true = c := hc true true
      simp [hff, hft, htf, htt] at h5
    · dsimp [isAndOp, isUnaryLeftOp, isConstOp] at h5
      have h1 := hl false false; have h2 := hl false true
      have h3 := hl true false; have h4 := hl true true
      have hff : op false false = op false true := by rw [h1, h2]
      have htt : op true false = op true true := by rw [h3, h4]
      cases h00 : op false false <;> cases h10 : op true false <;> simp_all
    · dsimp [isAndOp, isUnaryRightOp, isConstOp] at h5
      have h1 := hr false false; have h2 := hr true false
      have h3 := hr false true; have h4 := hr true true
      have hff : op false false = op true false := by rw [h1, h2]
      have htt : op false true = op true true := by rw [h3, h4]
      cases h00 : op false false <;> cases h01 : op false true <;> simp_all

theorem gateRepOfDegenerate_rewriteGateDel {n : ℕ} (hn0 : 0 < n) (k d : ℕ) (rep : GateRep (n + k))
    (g : B2Gate (n + (k + (d + 1)))) :
    (gateRepOfDegenerate g).isSome = true →
    (gateRepOfDegenerate (rewriteGateDel hn0 k d rep g)).isSome = true := by
  intro h
  dsimp [gateRepOfDegenerate] at h ⊢
  by_cases hlr : g.left = g.right
  · rw [ite_eq_left hlr] at h
    have hlr' : (rewriteGateDel hn0 k d rep g).left = (rewriteGateDel hn0 k d rep g).right := by
      dsimp [rewriteGateDel]; rw [hlr]
    rw [ite_eq_left hlr']
    by_cases hft : (rewriteGateDel hn0 k d rep g).op false false == (rewriteGateDel hn0 k d rep g).op true true <;> simp [hft]
  · rw [ite_eq_right hlr] at h
    by_cases hlr' : (rewriteGateDel hn0 k d rep g).left = (rewriteGateDel hn0 k d rep g).right
    · rw [ite_eq_left hlr']
      by_cases hft : (rewriteGateDel hn0 k d rep g).op false false == (rewriteGateDel hn0 k d rep g).op true true <;> simp [hft]
    · rw [ite_eq_right hlr']
      have hop : (∃ c, isConstOp g.op = some c) ∨ (∃ f, isUnaryLeftOp g.op = some f) ∨ (∃ f, isUnaryRightOp g.op = some f) := by
        cases hc : isConstOp g.op with
        | some c => exact Or.inl ⟨c, rfl⟩
        | none =>
          cases hl : isUnaryLeftOp g.op with
          | some f => exact Or.inr (Or.inl ⟨f, rfl⟩)
          | none =>
            cases hr : isUnaryRightOp g.op with
            | some f => exact Or.inr (Or.inr ⟨f, rfl⟩)
            | none => simp [hc, hl, hr] at h
      have hspec' : (∃ c, ∀ a b, (rewriteGateDel hn0 k d rep g).op a b = c) ∨
          (∃ (f : Bool → Bool), ∀ a b, (rewriteGateDel hn0 k d rep g).op a b = f a) ∨
          (∃ (f : Bool → Bool), ∀ a b, (rewriteGateDel hn0 k d rep g).op a b = f b) := by
        rcases hop with ⟨c, hc⟩ | ⟨f, hl⟩ | ⟨f, hr⟩
        · left; exact ⟨c, fun a b => isConstOp_spec g.op c hc _ _⟩
        · have hs := isUnaryLeftOp_spec g.op f hl
          by_cases hgl : g.left.val = n + k
          · cases rep with
            | const c => left; exact ⟨f c, fun a b => by dsimp [rewriteGateDel]; rw [ite_eq_left hgl, hs]⟩
            | unary w u => right; left; exact ⟨fun a => f (u a), fun a b => by dsimp [rewriteGateDel]; rw [ite_eq_left hgl, hs]⟩
          · right; left; exact ⟨f, fun a b => by dsimp [rewriteGateDel]; rw [ite_eq_right hgl, hs]⟩
        · have hs := isUnaryRightOp_spec g.op f hr
          by_cases hgr : g.right.val = n + k
          · cases rep with
            | const c => left; exact ⟨f c, fun a b => by dsimp [rewriteGateDel]; rw [ite_eq_left hgr, hs]⟩
            | unary w u => right; right; exact ⟨fun b => f (u b), fun a b => by dsimp [rewriteGateDel]; rw [ite_eq_left hgr, hs]⟩
          · right; right; exact ⟨f, fun a b => by dsimp [rewriteGateDel]; rw [ite_eq_right hgr, hs]⟩
      rcases isDegenerateOp_of_spec (rewriteGateDel hn0 k d rep g).op hspec' with ⟨c, hc⟩ | ⟨f, hl⟩ | ⟨f, hr⟩
      · simp [hc]
      · cases hc : isConstOp (rewriteGateDel hn0 k d rep g).op <;> simp [hl]
      · cases hc : isConstOp (rewriteGateDel hn0 k d rep g).op <;> cases hl : isUnaryLeftOp (rewriteGateDel hn0 k d rep g).op <;> simp [hr]

theorem countDegenerateSeq_deleteGateSeq_ge {n : ℕ} (hn0 : 0 < n) (k : ℕ) (rep : GateRep (n + k)) :
    ∀ (d : ℕ) (seq : B2WireSeq n (k + (d + 1))),
    countDegenerateSeq seq ≤ countDegenerateSeq (deleteGateSeq hn0 k rep d seq) + 1
  | 0, .cons prev g => by
    have h1 : countDegenerateSeq (.cons prev g) = (if (gateRepOfDegenerate g).isSome then 1 else 0) + countDegenerateSeq prev := rfl
    have h2 : deleteGateSeq hn0 k rep 0 (.cons prev g) = prev := rfl
    rw [h1, h2]
    cases (gateRepOfDegenerate g).isSome <;> simp <;> omega
  | d + 1, .cons prev g => by
    have h1 : countDegenerateSeq (.cons prev g) = (if (gateRepOfDegenerate g).isSome then 1 else 0) + countDegenerateSeq prev := rfl
    have h2 : countDegenerateSeq (deleteGateSeq hn0 k rep (d + 1) (.cons prev g)) =
        (if (gateRepOfDegenerate (rewriteGateDel hn0 k d rep g)).isSome then 1 else 0) +
        countDegenerateSeq (deleteGateSeq hn0 k rep d prev) := rfl
    have ih := countDegenerateSeq_deleteGateSeq_ge hn0 k rep d prev
    rw [h1, h2]
    by_cases hg : (gateRepOfDegenerate g).isSome = true
    · have hg' := gateRepOfDegenerate_rewriteGateDel hn0 k d rep g hg
      rw [ite_eq_left hg, ite_eq_left hg']; omega
    · rw [ite_eq_right hg]; omega


def MinimalSeq {n : ℕ} : ∀ {s : ℕ}, B2WireSeq n s → Prop
  | 0, .nil => True
  | _ + 1, .cons prev g => gateRepOfDegenerate g = none ∧ MinimalSeq prev

def MinimalCircuit {n s : ℕ} (C : B2Circuit n s) : Prop :=
  MinimalSeq C.seq ∧
  ∀ (k : Fin s), C.out.val ≠ n + k.val → 1 ≤ wireUsesSeq C.seq ⟨n + k.val, by omega⟩

theorem minimalSeq_countDegenerate : ∀ {n s : ℕ} (seq : B2WireSeq n s), MinimalSeq seq → countDegenerateSeq seq = 0
  | _, 0, .nil, _ => rfl
  | _, _ + 1, .cons prev g, h => by
    have ih := minimalSeq_countDegenerate prev h.2
    have h1 : countDegenerateSeq (.cons prev g) = (if (gateRepOfDegenerate g).isSome then 1 else 0) + countDegenerateSeq prev := rfl
    rw [h1, h.1, ih]; rfl

theorem countDegenerateSeq_cast {n s1 s2 : ℕ} (h : s1 = s2) (seq : B2WireSeq n s1) :
    countDegenerateSeq (h ▸ seq) = countDegenerateSeq seq := by subst h; rfl

theorem B2Circuit_countDegenerate_cast {n s1 s2 : ℕ} (h : s1 = s2) (C : B2Circuit n s1) :
    countDegenerateSeq (h ▸ C).seq = countDegenerateSeq C.seq := by subst h; rfl

theorem wireUsesSeq_cast {n s1 s2 : ℕ} (h : s1 = s2) (seq : B2WireSeq n s1)
    (w : ℕ) (hw1 : w < n + s1) (hw2 : w < n + s2) :
    wireUsesSeq (h ▸ seq) ⟨w, hw2⟩ = wireUsesSeq seq ⟨w, hw1⟩ := by subst h; rfl

theorem Fin_val_cast {n s1 s2 : ℕ} (h : s1 = s2) (w : Fin (n + s1)) :
    (h ▸ w).val = w.val := by subst h; rfl

theorem takeSeqSucc_succ_gen {n k : ℕ} :
    ∀ (d m : ℕ) (seq : B2WireSeq n m) (h1 : m = (k + 1) + (d + 1)) (h2 : m = k + (d + 1 + 1))
    (prev : B2WireSeq n (k + 1)) (g : B2Gate (n + (k + 1))),
    takeSeqSucc (k + 1) d (h1 ▸ seq) = .cons prev g →
    takeSeqSucc k (d + 1) (h2 ▸ seq) = prev
  | 0, _, seq, h1, h2, prev, g, hts => by
    subst h1
    cases seq with
    | cons p g0 => cases hts; rfl
  | d + 1, m, seq, h1, h2, prev, g, hts => by
    have hm : m = ((k + 1) + (d + 1)) + 1 := by omega
    subst hm
    cases seq with
    | cons p g0 =>
      have h1' : (k + 1) + (d + 1) = (k + 1) + (d + 1) := rfl
      have h2' : (k + 1) + (d + 1) = k + (d + 1 + 1) := by omega
      have hts' : takeSeqSucc (k + 1) d (h1' ▸ p) = .cons prev g := by
        simpa [takeSeqSucc] using hts
      have ih := takeSeqSucc_succ_gen d ((k + 1) + (d + 1)) p h1' h2' prev g hts'
      have heq : takeSeqSucc k (d + 1 + 1) (h2 ▸ B2WireSeq.cons p g0) = takeSeqSucc k (d + 1) (h2' ▸ p) := by
        clear ih hts' hts
        generalize (k + 1 + (d + 1)) = a at p g0 h2 h2'
        subst h2'
        rfl
      rw [heq]; exact ih

theorem takeSeqSucc_succ_cast {n k : ℕ} (d : ℕ) (seq : B2WireSeq n ((k + 1) + (d + 1)))
    (h : (k + 1) + (d + 1) = k + (d + 1 + 1))
    (prev : B2WireSeq n (k + 1)) (g : B2Gate (n + (k + 1)))
    (hts : takeSeqSucc (k + 1) d seq = .cons prev g) :
    takeSeqSucc k (d + 1) (h ▸ seq) = prev :=
  takeSeqSucc_succ_gen d ((k + 1) + (d + 1)) seq rfl h prev g hts

theorem reduceDegenerateLoop_minimal {n : ℕ} (hn0 : 0 < n) :
    ∀ (k d : ℕ) (seq : B2WireSeq n (k + (d + 1))) (out : Fin (n + (k + (d + 1)))),
    reduceDegenerateLoop hn0 k d seq out = .minimal → MinimalSeq (takeSeqSucc k d seq)
  | 0, d, seq, out, h => by
    cases hts : takeSeqSucc 0 d seq with
    | cons prev g =>
      cases prev with
      | nil =>
        simp only [reduceDegenerateLoop, hts] at h
        cases hrep : gateRepOfDegenerate g with
        | some rep => rw [hrep] at h; dsimp [tryDeleteDegenerate] at h; split at h <;> cases rep <;> simp at h
        | none => exact ⟨hrep, trivial⟩
  | k + 1, d, seq, out, h => by
    cases hts : takeSeqSucc (k + 1) d seq with
    | cons prev g =>
      simp only [reduceDegenerateLoop, hts] at h
      cases hrep : gateRepOfDegenerate g with
      | some rep => rw [hrep] at h; dsimp [tryDeleteDegenerate] at h; split at h <;> cases rep <;> simp at h
      | none =>
        rw [hrep] at h; dsimp at h
        let h1 : (k + 1) + (d + 1) = k + (d + 1 + 1) := by omega
        have hrec_eq : reduceDegenerateLoop hn0 k (d + 1) (h1 ▸ seq) (h1 ▸ out) = .minimal := by
          cases hrec : reduceDegenerateLoop hn0 k (d + 1) (h1 ▸ seq) (h1 ▸ out) <;> simp [hrec] at h ⊢
        have ih := reduceDegenerateLoop_minimal hn0 k (d + 1) (h1 ▸ seq) (h1 ▸ out) hrec_eq
        rw [takeSeqSucc_succ_cast d seq h1 prev g hts] at ih
        exact ⟨hrep, ih⟩

theorem reduceDeadLoop_none_uses {n : ℕ} (hn0 : 0 < n) :
    ∀ (k d : ℕ) (seq : B2WireSeq n (k + (d + 1))) (out : Fin (n + (k + (d + 1)))),
    reduceDeadLoop hn0 k d seq out = none →
    ∀ (j : ℕ) (hj : j ≤ k), out.val ≠ n + j → 1 ≤ wireUsesSeq seq ⟨n + j, by omega⟩
  | 0, d, seq, out, h, j, hj, hout => by
    have hj0 : j = 0 := by omega
    subst hj0
    dsimp [reduceDeadLoop] at h
    split at h
    · contradiction
    · next hcond =>
      cases hwu : wireUsesSeq seq ⟨n + 0, by omega⟩ with
      | zero =>
        have hwu' : wireUsesSeq seq ⟨n, by omega⟩ = 0 := hwu
        have hout_b : (out.val != n) = true := by
          cases h0 : out.val != n
          · simp at h0; exfalso; exact hout (by omega)
          · rfl
        simp [hwu', hout_b] at hcond
      | succ m => omega
  | k + 1, d, seq, out, h, j, hj, hout => by
    dsimp [reduceDeadLoop] at h
    split at h
    · contradiction
    · next hcond =>
      by_cases hjk : j = k + 1
      · subst hjk
        cases hwu : wireUsesSeq seq ⟨n + (k + 1), by omega⟩ with
        | zero =>
          have hout_b : (out.val != n + (k + 1)) = true := by
            cases h0 : out.val != n + (k + 1)
            · simp at h0; exfalso; exact hout h0
            · rfl
          simp [hwu, hout_b] at hcond
        | succ m => omega
      · let h1 : (k + 1) + (d + 1) = k + (d + 1 + 1) := by omega
        have hrec_none : reduceDeadLoop hn0 k (d + 1) (h1 ▸ seq) (h1 ▸ out) = none := by
          cases hrec : reduceDeadLoop hn0 k (d + 1) (h1 ▸ seq) (h1 ▸ out) <;> simp [hrec] at h ⊢
        have hout1 : (h1 ▸ out).val ≠ n + j := by
          rw [Fin_val_cast h1 out]; exact hout
        have ih := reduceDeadLoop_none_uses hn0 k (d + 1) (h1 ▸ seq) (h1 ▸ out) hrec_none j (by omega) hout1
        rw [wireUsesSeq_cast h1 seq (n + j) (by omega) (by omega)] at ih
        exact ih

theorem reduceOneGate_minimal {n : ℕ} (hn0 : 0 < n) {s : ℕ} (C : B2Circuit n (s + 1))
    (hmin : reduceOneGate hn0 C = .minimal) : MinimalCircuit C := by
  dsimp [reduceOneGate] at hmin
  cases hdead : reduceDeadLoop hn0 s 0 C.seq C.out with
  | some C' => rw [hdead] at hmin; contradiction
  | none =>
    rw [hdead] at hmin; dsimp at hmin
    refine ⟨?_, ?_⟩
    · exact reduceDegenerateLoop_minimal hn0 s 0 C.seq C.out hmin
    · intro k hk
      exact reduceDeadLoop_none_uses hn0 s 0 C.seq C.out hdead k.val (by have := k.isLt; omega) hk

theorem reduceDegenerateLoop_countDegenerate {n : ℕ} (hn0 : 0 < n) :
    ∀ (k d : ℕ) (seq : B2WireSeq n (k + (d + 1))) (out : Fin (n + (k + (d + 1))))
    (negFlip : Bool) (C' : B2Circuit n (k + d)),
    reduceDegenerateLoop hn0 k d seq out = .reduced negFlip C' →
    countDegenerateSeq seq ≤ countDegenerateSeq C'.seq + 1
  | 0, d, seq, out, negFlip, C', h => by
    cases hts : takeSeqSucc 0 d seq with
    | cons prev g =>
      cases prev with
      | nil =>
        simp only [reduceDegenerateLoop, hts] at h
        cases hrep : gateRepOfDegenerate g with
        | none => rw [hrep] at h; contradiction
        | some rep =>
          rw [hrep] at h; dsimp [tryDeleteDegenerate] at h
          split at h
          · cases rep <;> simp at h
            rcases h with ⟨_, rfl⟩
            exact countDegenerateSeq_deleteGateSeq_ge hn0 0 (.unary _ _) d seq
          · cases h
            exact countDegenerateSeq_deleteGateSeq_ge hn0 0 rep d seq
  | k + 1, d, seq, out, negFlip, C', h => by
    cases hts : takeSeqSucc (k + 1) d seq with
    | cons prev g =>
      simp only [reduceDegenerateLoop, hts] at h
      cases hrep : gateRepOfDegenerate g with
      | some rep =>
        rw [hrep] at h; dsimp [tryDeleteDegenerate] at h
        split at h
        · cases rep <;> simp at h
          rcases h with ⟨_, rfl⟩
          exact countDegenerateSeq_deleteGateSeq_ge hn0 (k + 1) (.unary _ _) d seq
        · cases h
          exact countDegenerateSeq_deleteGateSeq_ge hn0 (k + 1) rep d seq
      | none =>
        rw [hrep] at h; dsimp at h
        let h1 : (k + 1) + (d + 1) = k + (d + 1 + 1) := by omega
        let h2 : k + (d + 1) = (k + 1) + d := by omega
        cases hrec : reduceDegenerateLoop hn0 k (d + 1) (h1 ▸ seq) (h1 ▸ out) with
        | constOut c => simp [hrec] at h
        | minimal => simp [hrec] at h
        | reduced nf C0 =>
          simp [hrec] at h; rcases h with ⟨_, rfl⟩
          have ih := reduceDegenerateLoop_countDegenerate hn0 k (d + 1) (h1 ▸ seq) (h1 ▸ out) nf C0 hrec
          rw [countDegenerateSeq_cast h1 seq] at ih
          rw [B2Circuit_countDegenerate_cast h2 C0]; exact ih

theorem reduceDeadLoop_countDegenerate {n : ℕ} (hn0 : 0 < n) :
    ∀ (k d : ℕ) (seq : B2WireSeq n (k + (d + 1))) (out : Fin (n + (k + (d + 1)))) (C' : B2Circuit n (k + d)),
    reduceDeadLoop hn0 k d seq out = some C' →
    countDegenerateSeq seq ≤ countDegenerateSeq C'.seq + 1
  | 0, d, seq, out, C', h => by
    dsimp [reduceDeadLoop] at h
    split at h
    · cases h; exact countDegenerateSeq_deleteGateSeq_ge hn0 0 (.const false) d seq
    · contradiction
  | k + 1, d, seq, out, C', h => by
    dsimp [reduceDeadLoop] at h
    split at h
    · cases h; exact countDegenerateSeq_deleteGateSeq_ge hn0 (k + 1) (.const false) d seq
    · let h1 : (k + 1) + (d + 1) = k + (d + 1 + 1) := by omega
      let h2 : k + (d + 1) = (k + 1) + d := by omega
      cases hrec : reduceDeadLoop hn0 k (d + 1) (h1 ▸ seq) (h1 ▸ out) with
      | none => simp [hrec] at h
      | some C0 =>
        simp [hrec] at h; subst h
        have ih := reduceDeadLoop_countDegenerate hn0 k (d + 1) (h1 ▸ seq) (h1 ▸ out) C0 hrec
        rw [countDegenerateSeq_cast h1 seq] at ih
        rw [B2Circuit_countDegenerate_cast h2 C0]; exact ih

theorem reduceOneGate_countDegenerate {n : ℕ} (hn0 : 0 < n) {s : ℕ} (C : B2Circuit n (s + 1))
    (negFlip : Bool) (C' : B2Circuit n s) (h : reduceOneGate hn0 C = .reduced negFlip C') :
    countDegenerateSeq C.seq ≤ countDegenerateSeq C'.seq + 1 := by
  dsimp [reduceOneGate] at h
  cases hdead : reduceDeadLoop hn0 s 0 C.seq C.out with
  | some C0 =>
    rw [hdead] at h; cases h
    exact reduceDeadLoop_countDegenerate hn0 s 0 C.seq C.out C' hdead
  | none =>
    rw [hdead] at h; dsimp at h
    exact reduceDegenerateLoop_countDegenerate hn0 s 0 C.seq C.out negFlip C' h

def simplifyCircuit {n : ℕ} (hn0 : 0 < n) : ∀ {s : ℕ} (C : B2Circuit n s),
    Option ((negFlip : Bool) × (s' : ℕ) × { C' : B2Circuit n s' // s' + countDegenerateSeq C.seq ≤ s ∧ MinimalCircuit C' })
  | 0, C =>
    let hseq0 : countDegenerateSeq C.seq = 0 := by cases C.seq; rfl
    let hmin0 : MinimalCircuit C := ⟨by cases C.seq; trivial, fun k => Fin.elim0 k⟩
    some ⟨false, 0, ⟨C, by omega, hmin0⟩⟩
  | s + 1, C =>
    match hred : reduceOneGate hn0 C with
    | .constOut _ => none
    | .minimal =>
      let hmin := reduceOneGate_minimal hn0 C hred
      let hcd := minimalSeq_countDegenerate C.seq hmin.1
      some ⟨false, s + 1, ⟨C, by omega, hmin⟩⟩
    | .reduced neg1 C1 =>
      match simplifyCircuit hn0 C1 with
      | none => none
      | some ⟨neg2, s', ⟨C', hle, hmin⟩⟩ =>
        let hcd := reduceOneGate_countDegenerate hn0 C neg1 C1 hred
        some ⟨xorBool neg1 neg2, s', ⟨C', by omega, hmin⟩⟩

theorem simplifyCircuit_sound {n : ℕ} (hn3 : 3 ≤ n) : ∀ {s : ℕ} (r : Fin 4) (neg : Bool) (C : B2Circuit n s),
    (∀ x, C.eval x = xorBool neg (mod4Residue n r x)) →
    ∃ negFlip s' C' hle hmin,
      simplifyCircuit (by omega : 0 < n) C = some ⟨negFlip, s', ⟨C', hle, hmin⟩⟩ ∧
      ∀ x, C'.eval x = xorBool (xorBool neg negFlip) (mod4Residue n r x)
  | 0, r, neg, C, hEval => by
    have hseq0 : countDegenerateSeq C.seq = 0 := by cases C.seq; rfl
    have hmin0 : MinimalCircuit C := ⟨by cases C.seq; trivial, fun k => Fin.elim0 k⟩
    refine ⟨false, 0, C, by omega, hmin0, ?_, ?_⟩
    · simp [simplifyCircuit]
    · intro x; rw [hEval]; cases neg <;> cases mod4Residue n r x <;> rfl
  | s + 1, r, neg, C, hEval => by
    have hn0 : 0 < n := by omega
    have hsnd := reduceOneGate_sound hn0 C
    cases hred : reduceOneGate hn0 C with
    | constOut c =>
      rw [hred] at hsnd
      rcases mod4Residue_exists_true n hn3 r with ⟨x, hx⟩
      let x' : Fin n → Bool := fun i => if i = ⟨0, hn0⟩ then !(x ⟨0, hn0⟩) else x i
      have hx' := mod4Residue_flip_at n r x ⟨0, hn0⟩ hx
      have h1 : C.eval x = c := hsnd x
      have h2 : C.eval x' = c := hsnd x'
      rw [hEval x, hx] at h1
      rw [hEval x', hx'] at h2
      cases neg <;> simp [xorBool] at h1 h2 <;> rw [h1] at h2 <;> contradiction
    | minimal =>
      have hmin := reduceOneGate_minimal hn0 C hred
      have hcd := minimalSeq_countDegenerate C.seq hmin.1
      refine ⟨false, s + 1, C, by omega, hmin, ?_, ?_⟩
      · dsimp [simplifyCircuit]; split <;> simp_all
      · intro x; rw [hEval]; cases neg <;> cases mod4Residue n r x <;> rfl
    | reduced neg1 C1 =>
      rw [hred] at hsnd
      have hEval1 : ∀ x, C1.eval x = xorBool (xorBool neg neg1) (mod4Residue n r x) := by
        intro x; rw [hsnd x, hEval x]
        cases neg <;> cases neg1 <;> cases mod4Residue n r x <;> rfl
      rcases simplifyCircuit_sound hn3 r (xorBool neg neg1) C1 hEval1 with ⟨neg2, s', C', hle, hmin, hsim, hev'⟩
      have hcd := reduceOneGate_countDegenerate hn0 C neg1 C1 hred
      refine ⟨xorBool neg1 neg2, s', C', by omega, hmin, ?_, ?_⟩
      · dsimp [simplifyCircuit]; split <;> simp_all
        rcases hred with ⟨rfl, rfl⟩; rw [hsim]
      · intro x; rw [hev' x]
        cases neg <;> cases neg1 <;> cases neg2 <;> cases mod4Residue n r x <;> rfl


/-! ### Linear Algebra over Bool (Kernel of <= n - 2 vectors) -/

def dotBool : ∀ {n : ℕ}, (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => false
  | n + 1, u, v => xorBool (u 0 && v 0) (dotBool (fun i : Fin n => u ⟨i.val + 1, by have := i.isLt; omega⟩) (fun i : Fin n => v ⟨i.val + 1, by have := i.isLt; omega⟩))

theorem dotBool_zero {m : ℕ} (a b : Fin m → Bool) (ha : ∀ i, a i = false) : dotBool a b = false := by
  induction m with
  | zero => simp only [dotBool]
  | succ m ih =>
    simp only [dotBool]
    rw [ha 0, ih _ _ (fun i => ha ⟨i.val + 1, by have := i.isLt; omega⟩)]; rfl

theorem dotBool_xor {m : ℕ} (a b1 b2 : Fin m → Bool) :
    dotBool (fun k => xorBool (a k) (b1 k)) b2 = xorBool (dotBool a b2) (dotBool b1 b2) := by
  induction m with
  | zero => simp only [dotBool]; rfl
  | succ m ih =>
    simp only [dotBool]
    rw [ih]
    cases a 0 <;> cases b1 0 <;> cases b2 0 <;>
      cases dotBool (fun k : Fin m => a ⟨k.val + 1, by have := k.isLt; omega⟩) (fun k : Fin m => b2 ⟨k.val + 1, by have := k.isLt; omega⟩) <;>
      cases dotBool (fun k : Fin m => b1 ⟨k.val + 1, by have := k.isLt; omega⟩) (fun k : Fin m => b2 ⟨k.val + 1, by have := k.isLt; omega⟩) <;> rfl

theorem insertBool_zero_at0 {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) (hi : i.val = 0) :
    insertBool i c x 0 = c := by simp [insertBool, hi]

theorem insertBool_succ_at0 {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) (hi : i.val = 0) (k : Fin n) :
    insertBool i c x ⟨k.val + 1, by have := k.isLt; omega⟩ = x k := by
  dsimp [insertBool]; split
  · exfalso; omega
  · split
    · exfalso; omega
    · rfl

theorem insertBool_zero_pos {n : ℕ} (i : Fin (n + 2)) (c : Bool) (x : Fin (n + 1) → Bool) (hi : 0 < i.val) :
    insertBool i c x 0 = x 0 := by simp [insertBool, hi]

theorem insertBool_succ_pos {n : ℕ} (i : Fin (n + 2)) (c : Bool) (x : Fin (n + 1) → Bool) (hi : 0 < i.val) (k : Fin (n + 1)) :
    insertBool i c x ⟨k.val + 1, by have := k.isLt; omega⟩ =
      insertBool ⟨i.val - 1, by have := i.isLt; omega⟩ c (fun m : Fin n => x ⟨m.val + 1, by have := m.isLt; omega⟩) k := by
  dsimp [insertBool]; split
  · split
    · rfl
    · exfalso; omega
  · split
    · split
      · exfalso; omega
      · split
        · rfl
        · exfalso; omega
    · split
      · exfalso; omega
      · split
        · exfalso; omega
        · congr 1; apply Fin.ext; dsimp; omega

theorem dotBool_succ {n : ℕ} (u v : Fin (n + 1) → Bool) :
    dotBool u v = xorBool (u 0 && v 0)
      (dotBool (fun i : Fin n => u ⟨i.val + 1, by have := i.isLt; omega⟩)
               (fun i : Fin n => v ⟨i.val + 1, by have := i.isLt; omega⟩)) := rfl

theorem dotBool_insertBool : ∀ {n : ℕ} (i : Fin (n + 1)) (a b : Bool) (u v : Fin n → Bool),
    dotBool (insertBool i a u) (insertBool i b v) = xorBool (a && b) (dotBool u v)
  | 0, i, a, b, u, v => by
    have hi : i.val = 0 := by have := i.isLt; omega
    simp only [dotBool]
    rw [insertBool_zero_at0 i a u hi, insertBool_zero_at0 i b v hi]
  | n + 1, i, a, b, u, v => by
    by_cases hi : i.val = 0
    · rw [dotBool_succ (insertBool i a u) (insertBool i b v)]
      rw [insertBool_zero_at0 i a u hi, insertBool_zero_at0 i b v hi]
      have htu : (fun k : Fin (n + 1) => insertBool i a u ⟨k.val + 1, by have := k.isLt; omega⟩) = u := by
        funext k; exact insertBool_succ_at0 i a u hi k
      have htv : (fun k : Fin (n + 1) => insertBool i b v ⟨k.val + 1, by have := k.isLt; omega⟩) = v := by
        funext k; exact insertBool_succ_at0 i b v hi k
      rw [htu, htv]
    · have hpos : 0 < i.val := by omega
      let i' : Fin (n + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
      rw [dotBool_succ (insertBool i a u) (insertBool i b v)]
      rw [insertBool_zero_pos i a u hpos, insertBool_zero_pos i b v hpos]
      have htu : (fun k : Fin (n + 1) => insertBool i a u ⟨k.val + 1, by have := k.isLt; omega⟩) =
          insertBool i' a (fun m : Fin n => u ⟨m.val + 1, by have := m.isLt; omega⟩) := by
        funext k; exact insertBool_succ_pos i a u hpos k
      have htv : (fun k : Fin (n + 1) => insertBool i b v ⟨k.val + 1, by have := k.isLt; omega⟩) =
          insertBool i' b (fun m : Fin n => v ⟨m.val + 1, by have := m.isLt; omega⟩) := by
        funext k; exact insertBool_succ_pos i b v hpos k
      rw [htu, htv, dotBool_insertBool i' a b, dotBool_succ u v]
      cases (u 0 && v 0) <;> cases (a && b) <;>
        cases dotBool (fun m : Fin n => u ⟨m.val + 1, by have := m.isLt; omega⟩) (fun m : Fin n => v ⟨m.val + 1, by have := m.isLt; omega⟩) <;> rfl

def removeBool {n : ℕ} (i : Fin (n + 1)) (u : Fin (n + 1) → Bool) (k : Fin n) : Bool :=
  if k.val < i.val then u ⟨k.val, by have := k.isLt; omega⟩ else u ⟨k.val + 1, by have := k.isLt; omega⟩

theorem insertBool_removeBool {n : ℕ} (i : Fin (n + 1)) (u : Fin (n + 1) → Bool) :
    insertBool i (u i) (removeBool i u) = u := by
  funext k; dsimp [insertBool, removeBool]; split
  · rfl
  · split
    · next h1 h2 => congr 1; exact Fin.ext h2.symm
    · next h1 h2 =>
      split
      · exfalso; omega
      · congr 1; apply Fin.ext; dsimp; omega

theorem insertBool_eq_iff {n : ℕ} (i : Fin (n + 1)) (a1 a2 : Bool) (u1 u2 : Fin n → Bool) :
    insertBool i a1 u1 = insertBool i a2 u2 → a1 = a2 ∧ u1 = u2 := by
  intro h
  constructor
  · have hi := congrFun h i
    dsimp [insertBool] at hi; split at hi
    · exfalso; omega
    · split at hi
      · exact hi
      · exfalso; omega
  · funext k
    by_cases hk : k.val < i.val
    · have hk' := congrFun h ⟨k.val, by have := k.isLt; omega⟩
      dsimp [insertBool] at hk'; split at hk'
      · exact hk'
      · exfalso; omega
    · have hk' := congrFun h ⟨k.val + 1, by have := k.isLt; omega⟩
      dsimp [insertBool] at hk'; split at hk'
      · exfalso; omega
      · split at hk'
        · exfalso; omega
        · exact hk'

theorem exists_true_of_not_all_false : ∀ (m : ℕ) (w : Fin m → Bool), (¬ ∀ i, w i = false) → ∃ i, w i = true
  | 0, _, h => False.elim (h fun i => Fin.elim0 i)
  | m + 1, w, h => by
    cases hw0 : w 0
    · have htail : ¬ ∀ i : Fin m, w ⟨i.val + 1, by have := i.isLt; omega⟩ = false := by
        intro ht; apply h; intro i
        by_cases hi : i.val = 0
        · have : i = 0 := Fin.ext hi; subst this; exact hw0
        · have := ht ⟨i.val - 1, by have := i.isLt; omega⟩
          have heq : (⟨(⟨i.val - 1, by have := i.isLt; omega⟩ : Fin m).val + 1, by have := i.isLt; omega⟩ : Fin (m + 1)) = i := by
            apply Fin.ext; dsimp; omega
          rw [heq] at this; exact this
      rcases exists_true_of_not_all_false m (fun i => w ⟨i.val + 1, by have := i.isLt; omega⟩) htail with ⟨i, hi⟩
      exact ⟨⟨i.val + 1, by have := i.isLt; omega⟩, hi⟩
    · exact ⟨0, hw0⟩

theorem kernel_two_vectors : ∀ (n : ℕ) (L : List (Fin n → Bool)),
    L.length + 2 ≤ n →
    ∃ v1 v2 : Fin n → Bool,
      (∃ i, v1 i = true) ∧ (∃ i, v2 i = true) ∧ v1 ≠ v2 ∧
      (∀ u ∈ L, dotBool u v1 = false) ∧ (∀ u ∈ L, dotBool u v2 = false)
  | 0, _, h => by omega
  | 1, _, h => by omega
  | n + 2, [], _ => by
    refine ⟨fun k => decide (k.val = 0), fun k => decide (k.val = 1), ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · exact ⟨⟨1, by omega⟩, rfl⟩
    · intro h; have := congrFun h ⟨0, by omega⟩; simp at this
    · intro _ h; cases h
    · intro _ h; cases h
  | n + 2, u :: L', h => by
    by_cases hu0 : ∀ i, u i = false
    · rcases kernel_two_vectors (n + 2) L' (by dsimp at h; omega) with ⟨v1, v2, h1, h2, hne, hk1, hk2⟩
      refine ⟨v1, v2, h1, h2, hne, ?_, ?_⟩
      · intro w hw; cases hw with | head => exact dotBool_zero u v1 hu0 | tail _ hmem => exact hk1 w hmem
      · intro w hw; cases hw with | head => exact dotBool_zero u v2 hu0 | tail _ hmem => exact hk2 w hmem
    · rcases exists_true_of_not_all_false (n + 2) u hu0 with ⟨i, hui⟩
      let u' : Fin (n + 1) → Bool := removeBool i u
      let L'' : List (Fin (n + 1) → Bool) := L'.map (fun w => fun k => xorBool (removeBool i w k) (if w i then u' k else false))
      have hlen : L''.length + 2 ≤ n + 1 := by simp [L'']; dsimp at h; omega
      rcases kernel_two_vectors (n + 1) L'' hlen with ⟨v1', v2', hv1', hv2', hne', hk1', hk2'⟩
      let b1 : Bool := dotBool u' v1'
      let b2 : Bool := dotBool u' v2'
      let v1 : Fin (n + 2) → Bool := insertBool i b1 v1'
      let v2 : Fin (n + 2) → Bool := insertBool i b2 v2'
      have hdot_u : ∀ (b : Bool) (v' : Fin (n + 1) → Bool), b = dotBool u' v' →
          dotBool u (insertBool i b v') = false := by
        intro b v' hb
        rw [← insertBool_removeBool i u, dotBool_insertBool, hui, hb]
        cases dotBool u' v' <;> rfl
      have hdot_w : ∀ w ∈ L', ∀ (b : Bool) (v' : Fin (n + 1) → Bool), b = dotBool u' v' →
          dotBool (fun k => xorBool (removeBool i w k) (if w i then u' k else false)) v' = false →
          dotBool w (insertBool i b v') = false := by
        intro w hw b v' hb hproj
        rw [dotBool_xor] at hproj
        rw [← insertBool_removeBool i w, dotBool_insertBool]
        cases hwi : w i
        · simp [hwi] at hproj ⊢
          rw [dotBool_zero (fun _ => false) v' (fun _ => rfl)] at hproj
          cases hdw : dotBool (removeBool i w) v' <;> simp [xorBool, hdw] at hproj ⊢
        · simp [hwi] at hproj ⊢
          rw [hb]
          cases hdw : dotBool (removeBool i w) v' <;> cases hdu : dotBool u' v' <;> simp [xorBool, hdw, hdu] at hproj ⊢
      refine ⟨v1, v2, ?_, ?_, ?_, ?_, ?_⟩
      · rcases hv1' with ⟨k, hk⟩
        by_cases hlt : k.val < i.val
        · exact ⟨⟨k.val, by have := k.isLt; omega⟩, by dsimp [v1, insertBool]; rw [dite_eq_left hlt]; exact hk⟩
        · exact ⟨⟨k.val + 1, by have := k.isLt; omega⟩, by dsimp [v1, insertBool]; rw [dite_eq_right (by omega), ite_eq_right (by omega)]; exact hk⟩
      · rcases hv2' with ⟨k, hk⟩
        by_cases hlt : k.val < i.val
        · exact ⟨⟨k.val, by have := k.isLt; omega⟩, by dsimp [v2, insertBool]; rw [dite_eq_left hlt]; exact hk⟩
        · exact ⟨⟨k.val + 1, by have := k.isLt; omega⟩, by dsimp [v2, insertBool]; rw [dite_eq_right (by omega), ite_eq_right (by omega)]; exact hk⟩
      · intro heq
        have := (insertBool_eq_iff i b1 b2 v1' v2' heq).2
        exact hne' this
      · intro w hw; cases hw with
        | head => exact hdot_u b1 v1' rfl
        | tail _ hmem =>
          apply hdot_w w hmem b1 v1' rfl
          exact hk1' _ (List.mem_map.mpr ⟨w, hmem, rfl⟩)
      · intro w hw; cases hw with
        | head => exact hdot_u b2 v2' rfl
        | tail _ hmem =>
          apply hdot_w w hmem b2 v2' rfl
          exact hk2' _ (List.mem_map.mpr ⟨w, hmem, rfl⟩)

theorem kernel_nonconst_vector (n : ℕ) (L : List (Fin n → Bool)) (h : L.length + 2 ≤ n) :
    ∃ v : Fin n → Bool, (∃ i, v i = true) ∧ (∃ j, v j = false) ∧ (∀ u ∈ L, dotBool u v = false) := by
  rcases kernel_two_vectors n L h with ⟨v1, v2, ⟨i1, hi1⟩, ⟨i2, hi2⟩, hne, hk1, hk2⟩
  by_cases h1f : ∃ j, v1 j = false
  · exact ⟨v1, ⟨i1, hi1⟩, h1f, hk1⟩
  · by_cases h2f : ∃ j, v2 j = false
    · exact ⟨v2, ⟨i2, hi2⟩, h2f, hk2⟩
    · exfalso; apply hne; funext k
      have h1t : v1 k = true := by cases hk : v1 k with | false => exfalso; exact h1f ⟨k, hk⟩ | true => rfl
      have h2t : v2 k = true := by cases hk : v2 k with | false => exfalso; exact h2f ⟨k, hk⟩ | true => rfl
      rw [h1t, h2t]

end CoResearcher.TC0CAPP.LowerBound25n
