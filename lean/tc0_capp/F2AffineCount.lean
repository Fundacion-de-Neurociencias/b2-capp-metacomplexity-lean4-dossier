import tc0_capp.F2AffineCountSpec

namespace F2Affine

theorem xorVec_comm {r : Nat} (u v : Fin r → Bool) : xorVec u v = xorVec v u := by
  funext i; dsimp [xorVec]; cases u i <;> cases v i <;> rfl

theorem xorVec_assoc {r : Nat} (u v w : Fin r → Bool) :
    xorVec (xorVec u v) w = xorVec u (xorVec v w) := by
  funext i; dsimp [xorVec]; cases u i <;> cases v i <;> cases w i <;> rfl

theorem xorVec_self_cancel {r : Nat} (c u v : Fin r → Bool) :
    xorVec (xorVec c u) (xorVec v u) = xorVec c v := by
  funext i; dsimp [xorVec]; cases c i <;> cases u i <;> cases v i <;> rfl

theorem evalAffineSum_swap {r : Nat} (u v : Fin r → Bool) (vs : List (Fin r → Bool))
    (c : Fin r → Bool) (f : (Fin r → Bool) → Nat) :
    evalAffineSum (u :: v :: vs) c f = evalAffineSum (v :: u :: vs) c f := by
  dsimp [evalAffineSum]
  have h1 : xorVec (xorVec c u) v = xorVec (xorVec c v) u := by
    rw [xorVec_assoc, xorVec_comm u v, ← xorVec_assoc]
  rw [h1]
  omega

theorem evalAffineSum_col_add {r : Nat} (u v : Fin r → Bool) (vs : List (Fin r → Bool))
    (c : Fin r → Bool) (f : (Fin r → Bool) → Nat) :
    evalAffineSum (u :: v :: vs) c f = evalAffineSum (u :: xorVec v u :: vs) c f := by
  dsimp [evalAffineSum]
  have h1 : xorVec c (xorVec v u) = xorVec (xorVec c u) v := by
    funext i; dsimp [xorVec]; cases c i <;> cases u i <;> cases v i <;> rfl
  rw [h1, xorVec_self_cancel c u v]
  omega

theorem evalAffineSum_elimBit {r : Nat} (piv : Fin r → Bool) (idx : Fin r) :
    ∀ (rest : List (Fin r → Bool)) (c : Fin r → Bool) (f : (Fin r → Bool) → Nat),
      evalAffineSum (piv :: rest) c f =
        evalAffineSum (piv :: rest.map (fun v => if v idx then xorVec v piv else v)) c f
  | [], _, _ => rfl
  | v :: vs, c, f => by
    dsimp [List.map]
    rw [evalAffineSum_swap piv v vs]
    have h1 : evalAffineSum (v :: piv :: vs) c f =
        evalAffineSum ((if v idx then xorVec v piv else v) :: piv :: vs) c f := by
      cases hv : v idx
      · simp
      · simp [evalAffineSum_swap v piv vs, evalAffineSum_col_add piv v vs, evalAffineSum_swap]
    rw [h1]
    conv => lhs; rw [evalAffineSum.eq_2]
    conv => rhs; rw [evalAffineSum_swap piv _ (vs.map _), evalAffineSum.eq_2]
    rw [evalAffineSum_elimBit piv idx vs c f, evalAffineSum_elimBit piv idx vs _ f]

theorem evalAffineSum_extractFirst {r : Nat} (p : (Fin r → Bool) → Bool) :
    ∀ (cols : List (Fin r → Bool)) (piv : Fin r → Bool) (rest : List (Fin r → Bool))
      (c : Fin r → Bool) (f : (Fin r → Bool) → Nat),
      extractFirst p cols = some (piv, rest) →
      evalAffineSum cols c f = evalAffineSum (piv :: rest) c f ∧ rest.length + 1 = cols.length
  | [], _, _, _, _, h => by simp [extractFirst] at h
  | x :: xs, piv, rest, c, f, h => by
    dsimp [extractFirst] at h
    split at h
    · simp at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · cases hex : extractFirst p xs with
      | none => simp [hex] at h
      | some yr =>
        rcases yr with ⟨y, ys⟩
        simp [hex] at h
        have ih := evalAffineSum_extractFirst p xs y ys c f hex
        have ih_xor := evalAffineSum_extractFirst p xs y ys (xorVec c x) f hex
        rcases h with ⟨rfl, rfl⟩
        constructor
        · dsimp [evalAffineSum]
          rw [ih.1, ih_xor.1]
          exact evalAffineSum_swap x y ys c f
        · dsimp [List.length]; omega

theorem extractFirst_none_prop {α : Type} (p : α → Bool) :
    ∀ (xs : List α), extractFirst p xs = none → ∀ x ∈ xs, p x = false
  | [], _ => by intro _ hx; simp at hx
  | a :: as, h => by
    dsimp [extractFirst] at h
    by_cases ha : p a = true
    · simp [ha] at h
    · have ha_f : p a = false := by cases hpa : p a <;> simp_all
      simp [ha_f] at h
      cases hex : extractFirst p as with
      | none =>
        intro x hx
        simp at hx
        rcases hx with rfl | hx
        · exact ha_f
        · exact extractFirst_none_prop p as hex x hx
      | some yr => simp [hex] at h

theorem extractFirst_some_length {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (y : α) (ys : List α),
      extractFirst p xs = some (y, ys) → ys.length + 1 = xs.length
  | [], _, _, h => by simp [extractFirst] at h
  | a :: as, y, ys, h => by
    dsimp [extractFirst] at h
    split at h
    · simp at h; rcases h with ⟨rfl, rfl⟩; rfl
    · cases hex : extractFirst p as with
      | none => simp [hex] at h
      | some zr =>
        rcases zr with ⟨z, zs⟩
        simp [hex] at h
        rcases h with ⟨rfl, rfl⟩
        dsimp [List.length]
        have := extractFirst_some_length p as z zs hex
        omega

theorem evalAffineSum_zeros {r : Nat} :
    ∀ (cols : List (Fin r → Bool)) (c : Fin r → Bool) (f : (Fin r → Bool) → Nat),
      (∀ v ∈ cols, ∀ j : Fin r, v j = false) →
      evalAffineSum cols c f = 2 ^ cols.length * f c
  | [], c, f, _ => by simp [evalAffineSum]
  | v :: vs, c, f, hv => by
    have hv0 : ∀ j : Fin r, v j = false := hv v (by simp)
    have hvs : ∀ u ∈ vs, ∀ j : Fin r, u j = false := fun u hu => hv u (by simp [hu])
    have hxc : xorVec c v = c := by
      funext j; dsimp [xorVec]; rw [hv0 j]; cases c j <;> rfl
    dsimp [evalAffineSum, List.length]
    rw [hxc, evalAffineSum_zeros vs c f hvs, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (f c), ← Nat.mul_assoc, Nat.mul_two]

theorem extractFirst_mem_spec {r : Nat} (p : (Fin r → Bool) → Bool) :
    ∀ (xs : List (Fin r → Bool)) (piv : Fin r → Bool) (rest : List (Fin r → Bool)),
      extractFirst p xs = some (piv, rest) →
      p piv = true ∧ piv ∈ xs ∧ ∀ v ∈ rest, v ∈ xs
  | [], _, _, h => by simp [extractFirst] at h
  | a :: as, piv, rest, h => by
    dsimp [extractFirst] at h
    split at h
    · next ha =>
      simp at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨ha, by simp, fun _ hv => by simp [hv]⟩
    · cases hex : extractFirst p as with
      | none => simp [hex] at h
      | some zr =>
        rcases zr with ⟨z, zs⟩
        simp [hex] at h
        have ih := extractFirst_mem_spec p as z zs hex
        rcases h with ⟨rfl, rfl⟩
        refine ⟨ih.1, by simp [ih.2.1], fun v hv => ?_⟩
        simp at hv; rcases hv with rfl | hv
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.2.2 v hv)

theorem echelonAux_inv {r : Nat} :
    ∀ (fuel p : Nat) (hp : p + fuel = r) (cols : List (Fin r → Bool))
      (c : Fin r → Bool) (f : (Fin r → Bool) → Nat),
      (∀ v ∈ cols, ∀ j : Fin r, j.val < p → v j = false) →
      (echelonAux fuel p hp cols).length ≤ fuel ∧
      (echelonAux fuel p hp cols).length ≤ cols.length ∧
      evalAffineSum cols c f =
        2 ^ (cols.length - (echelonAux fuel p hp cols).length) *
          evalAffineSum (echelonAux fuel p hp cols) c f
  | 0, p, hp, cols, c, f, hinv => by
    have hzero : ∀ v ∈ cols, ∀ j : Fin r, v j = false := fun v hv j => hinv v hv j (by omega)
    dsimp [echelonAux, List.length]
    exact ⟨Nat.le_refl 0, Nat.zero_le _, evalAffineSum_zeros cols c f hzero⟩
  | fuel' + 1, p, hp, cols, c, f, hinv => by
    let idx : Fin r := ⟨p, by omega⟩
    dsimp [echelonAux]
    cases hex : extractFirst (fun v => v idx) cols with
    | none =>
      have hnone := extractFirst_none_prop (fun v => v idx) cols hex
      have hinv' : ∀ v ∈ cols, ∀ j : Fin r, j.val < p + 1 → v j = false := by
        intro v hv j hj
        by_cases hjp : j.val < p
        · exact hinv v hv j hjp
        · have hjeq : j = idx := Fin.ext (by dsimp [idx]; omega)
          subst hjeq
          exact hnone v hv
      have ih := echelonAux_inv fuel' (p + 1) (by omega) cols c f hinv'
      exact ⟨Nat.le_trans ih.1 (Nat.le_succ _), ih.2.1, ih.2.2⟩
    | some pr =>
      rcases pr with ⟨piv, rest⟩
      have hext := evalAffineSum_extractFirst (fun v => v idx) cols piv rest c f hex
      have hspec := extractFirst_mem_spec (fun v => v idx) cols piv rest hex
      let tail := rest.map (fun v => if v idx then xorVec v piv else v)
      have hpiv_idx : piv idx = true := hspec.1
      have hpiv_lt : ∀ j : Fin r, j.val < p → piv j = false := hinv piv hspec.2.1
      have hrest_lt : ∀ v ∈ rest, ∀ j : Fin r, j.val < p → v j = false :=
        fun v hv j hj => hinv v (hspec.2.2 v hv) j hj
      have hinv' : ∀ v ∈ tail, ∀ j : Fin r, j.val < p + 1 → v j = false := by
        intro v hv j hj
        dsimp [tail] at hv
        rw [List.mem_map] at hv
        rcases hv with ⟨u, hu, rfl⟩
        by_cases hjp : j.val < p
        · cases hu_idx : u idx
          · exact hrest_lt u hu j hjp
          · dsimp [xorVec]; rw [hrest_lt u hu j hjp, hpiv_lt j hjp]; rfl
        · have hjeq : j = idx := Fin.ext (by dsimp [idx]; omega)
          subst hjeq
          cases hu_idx : u idx
          · exact hu_idx
          · dsimp [xorVec]; rw [hu_idx, hpiv_idx]; rfl
      have ih1 := echelonAux_inv fuel' (p + 1) (by omega) tail c f hinv'
      have ih2 := echelonAux_inv fuel' (p + 1) (by omega) tail (xorVec c piv) f hinv'
      have htail_len : tail.length = rest.length := List.length_map _
      have hsub : cols.length - ((echelonAux fuel' (p + 1) (by omega) tail).length + 1) =
          tail.length - (echelonAux fuel' (p + 1) (by omega) tail).length := by
        have := hext.2; rw [htail_len]; omega
      refine ⟨Nat.succ_le_succ ih1.1, ?_, ?_⟩
      · have := hext.2; have hlen1 := ih1.2.1; dsimp [tail, idx, List.length] at hlen1 ⊢; rw [htail_len] at hlen1; omega
      · rw [hext.1, evalAffineSum_elimBit piv idx rest c f]
        dsimp [evalAffineSum, List.length]
        rw [ih1.2.2, ih2.2.2, hsub, ← Nat.mul_add]

theorem evalAffineSum_echelon {r : Nat} (cols : List (Fin r → Bool))
    (c : Fin r → Bool) (f : (Fin r → Bool) → Nat) :
    let basis := echelonBasis cols
    basis.length ≤ r ∧
    basis.length ≤ cols.length ∧
    evalAffineSum cols c f =
      2 ^ (cols.length - basis.length) * evalAffineSum basis c f :=
  echelonAux_inv r 0 (Nat.zero_add r) cols c f (fun _ _ _ h => by omega)

end F2Affine
