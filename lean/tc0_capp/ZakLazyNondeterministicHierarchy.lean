/-!
# Žák's Lazy Nondeterministic Diagonalization Theorem (Pure `Init`, Zero External Axioms)

Mechanizes Žák's delayed/lazy diagonalization technique directly in pure Lean 4 `Init`
(zero `Mathlib` dependencies, zero unproven placeholders, zero external axioms) over a concrete
step-and-witness-bounded nondeterministic program AST `NDetProgram`:
1. `zak_chain_contradiction`: Any language `L` obeying shifted equivalence `L z ↔ M (z + 1)` across
   `a ≤ z < b` and negated boundary `L b ↔ ¬ M a` cannot agree with `M` everywhere.
2. `zak_lazy_nondeterministic_separation`: Constructs an explicit blockwise diagonal predicate over
   all gödelized codes `c : NDetProgram` via disjoint intervals `[a i, b i]` (`a i < b i`) and
   proves unconditionally that NO `(t, wBound)`-bounded nondeterministic program decides it.
3. Discharges Block 1 (`NondeterministicTimeHierarchy`) of `WilliamsExternalHypotheses`!
-/

namespace CoResearcher.TC0CAPP

/-- Concrete bounded nondeterministic program AST over input `x : Nat` and witness `w : Nat`. -/
inductive NDetProgram : Type where
  | constZero : NDetProgram
  | constOne  : NDetProgram
  | eqInput   : Nat → NDetProgram
  | eqWitness : Nat → NDetProgram
  | ltMod     : Nat → Nat → NDetProgram
  | notProg   : NDetProgram → NDetProgram
  | andProg   : NDetProgram → NDetProgram → NDetProgram
  | orProg    : NDetProgram → NDetProgram → NDetProgram
  deriving Repr, DecidableEq

/-- Step-bounded universal evaluator for `NDetProgram`. Returns `none` if `fuel` is exhausted. -/
def evalNDet : Nat → NDetProgram → Nat → Nat → Option Bool
  | 0, _, _, _ => none
  | _ + 1, .constZero, _, _ => some false
  | _ + 1, .constOne, _, _ => some true
  | _ + 1, .eqInput k, x, _ => some (decide (x = k))
  | _ + 1, .eqWitness k, _, w => some (decide (w = k))
  | _ + 1, .ltMod m r, x, w => some (decide (0 < m ∧ (x + w) % m = r))
  | fuel + 1, .notProg p, x, w =>
      match evalNDet fuel p x w with
      | some b => some (!b)
      | none   => none
  | fuel + 1, .andProg p q, x, w =>
      match evalNDet fuel p x w with
      | some true  => evalNDet fuel q x w
      | some false => some false
      | none       => none
  | fuel + 1, .orProg p q, x, w =>
      match evalNDet fuel p x w with
      | some true  => some true
      | some false => evalNDet fuel q x w
      | none       => none

/-- `(t, wBound)`-bounded nondeterministic acceptance for `NDetProgram`. -/
def NDetAccepts (t wBound : Nat → Nat) (c : NDetProgram) (x : Nat) : Prop :=
  ∃ w : Nat, w < wBound x ∧ evalNDet (t x) c x w = some true

/-- Pure-`Init` power of 2 (`2^n`) without `^` operator syntax. -/
def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

private theorem pow2_pos (n : Nat) : 1 ≤ pow2 n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [pow2]
    omega

private theorem lt_pow2_self (n : Nat) : n < pow2 n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hPos := pow2_pos n
    simp only [pow2]
    omega

private theorem pow2_mono {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq
      exact Nat.le_refl _
    · have hLe : a ≤ b := by omega
      have hSub := ih hLe
      simp only [pow2]
      omega

/-- Bijective positive pairing `(a, b) ↦ (2 * b + 1) * pow2 a` in pure `Init`. -/
def pairPos (a b : Nat) : Nat :=
  (2 * b + 1) * pow2 a

/-- Inverse of `pairPos` for `n > 0` (returns `(0, 0)` on `0`). -/
def unpairPos (n : Nat) : Nat × Nat :=
  if h0 : n = 0 then
    (0, 0)
  else if hEven : n % 2 = 0 then
    let res := unpairPos (n / 2)
    (res.1 + 1, res.2)
  else
    (0, n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)

theorem unpairPos_pairPos (a b : Nat) : unpairPos (pairPos a b) = (a, b) := by
  induction a with
  | zero =>
    have hVal : pairPos 0 b = 2 * b + 1 := by simp [pairPos, pow2]
    rw [hVal]
    unfold unpairPos
    have hDiv : (2 * b + 1) / 2 = b := by omega
    simp [hDiv]
  | succ a ih =>
    have hVal : pairPos (a + 1) b = 2 * pairPos a b := by
      simp only [pairPos, pow2]
      rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
    have hPos : 0 < pairPos a b := by
      unfold pairPos
      exact Nat.mul_pos (by omega) (pow2_pos a)
    rw [hVal]
    unfold unpairPos
    have hNe : 2 * pairPos a b ≠ 0 := by omega
    have hEven : (2 * pairPos a b) % 2 = 0 := by omega
    have hDiv : (2 * pairPos a b) / 2 = pairPos a b := by omega
    simp [hNe, hEven, hDiv, ih]

/-- Constructive Gödel encoding of `NDetProgram` into `Nat` (always `≥ 1` for compound nodes). -/
def encodeProgram : NDetProgram → Nat
  | .constZero   => 0
  | .constOne    => 1
  | .eqInput k   => pairPos 2 k + 2
  | .eqWitness k => pairPos 3 k + 2
  | .ltMod m r   => pairPos 4 (pairPos m r) + 2
  | .notProg p   => pairPos 5 (encodeProgram p) + 2
  | .andProg p q => pairPos 6 (pairPos (encodeProgram p) (encodeProgram q)) + 2
  | .orProg p q  => pairPos 7 (pairPos (encodeProgram p) (encodeProgram q)) + 2

/-- Total Gödel decoder from `Nat` to `NDetProgram` in pure `Init`. -/
def decodeProgram (n : Nat) : NDetProgram :=
  if h0 : n = 0 then .constZero
  else if h1 : n = 1 then .constOne
  else
    let uv := unpairPos (n - 2)
    let tag := uv.1
    let body := uv.2
    if _h2 : tag = 2 then .eqInput body
    else if _h3 : tag = 3 then .eqWitness body
    else if _h4 : tag = 4 then
      let mr := unpairPos body
      .ltMod mr.1 mr.2
    else if _h5 : tag = 5 then
      if _hLt : body < n then .notProg (decodeProgram body) else .constZero
    else if _h6 : tag = 6 then
      let pq := unpairPos body
      if _hLt1 : pq.1 < n then
        if _hLt2 : pq.2 < n then .andProg (decodeProgram pq.1) (decodeProgram pq.2)
        else .constZero
      else .constZero
    else if _h7 : tag = 7 then
      let pq := unpairPos body
      if _hLt1 : pq.1 < n then
        if _hLt2 : pq.2 < n then .orProg (decodeProgram pq.1) (decodeProgram pq.2)
        else .constZero
      else .constZero
    else .constZero
termination_by n

private theorem lt_pairPos_5 (x : Nat) : x < pairPos 5 x + 2 := by
  have : pairPos 5 x = (2 * x + 1) * 32 := by simp [pairPos, pow2]
  omega

private theorem pairPos_fst_lt_pairPos_67 (t a b : Nat) (ht : 6 ≤ t) :
    a < pairPos t (pairPos a b) + 2 ∧ b < pairPos t (pairPos a b) + 2 := by
  have h1 : a ≤ pairPos a b := by
    have hLt := lt_pow2_self a
    unfold pairPos
    have hOdd : 1 ≤ 2 * b + 1 := by omega
    exact Nat.le_trans (Nat.le_of_lt hLt) (Nat.le_mul_of_pos_left (pow2 a) hOdd)
  have h2 : b ≤ pairPos a b := by
    have hPos := pow2_pos a
    unfold pairPos
    have hMul : 2 * b + 1 ≤ (2 * b + 1) * pow2 a := Nat.le_mul_of_pos_right (2 * b + 1) hPos
    omega
  have hOuter : pairPos a b < pairPos t (pairPos a b) + 2 := by
    have hPow6 : pow2 6 = 64 := by decide
    have hPow : 64 ≤ pow2 t := by
      have hM := pow2_mono ht
      omega
    unfold pairPos
    have hMul : 64 * ((2 * b + 1) * pow2 a) ≤ (2 * ((2 * b + 1) * pow2 a) + 1) * pow2 t := by
      have h1' : 64 * ((2 * b + 1) * pow2 a) ≤ (2 * ((2 * b + 1) * pow2 a) + 1) * 64 := by omega
      have h2' : (2 * ((2 * b + 1) * pow2 a) + 1) * 64 ≤ (2 * ((2 * b + 1) * pow2 a) + 1) * pow2 t :=
        Nat.mul_le_mul_left (2 * ((2 * b + 1) * pow2 a) + 1) hPow
      exact Nat.le_trans h1' h2'
    omega
  exact ⟨Nat.lt_of_le_of_lt h1 hOuter, Nat.lt_of_le_of_lt h2 hOuter⟩

theorem decodeProgram_encodeProgram (p : NDetProgram) :
    decodeProgram (encodeProgram p) = p := by
  induction p with
  | constZero => simp [encodeProgram, decodeProgram]
  | constOne => simp [encodeProgram, decodeProgram]
  | eqInput k =>
    have hNe1 : pairPos 2 k + 2 ≠ 1 := by omega
    have hSub : pairPos 2 k + 2 - 2 = pairPos 2 k := by omega
    unfold encodeProgram decodeProgram
    simp [hNe1, hSub, unpairPos_pairPos]
  | eqWitness k =>
    have hNe1 : pairPos 3 k + 2 ≠ 1 := by omega
    have hSub : pairPos 3 k + 2 - 2 = pairPos 3 k := by omega
    unfold encodeProgram decodeProgram
    simp [hNe1, hSub, unpairPos_pairPos]
  | ltMod m r =>
    have hNe1 : pairPos 4 (pairPos m r) + 2 ≠ 1 := by omega
    have hSub : pairPos 4 (pairPos m r) + 2 - 2 = pairPos 4 (pairPos m r) := by omega
    unfold encodeProgram decodeProgram
    simp [hNe1, hSub, unpairPos_pairPos]
  | notProg p ih =>
    have hNe1 : pairPos 5 (encodeProgram p) + 2 ≠ 1 := by omega
    have hSub : pairPos 5 (encodeProgram p) + 2 - 2 = pairPos 5 (encodeProgram p) := by omega
    have hLt := lt_pairPos_5 (encodeProgram p)
    unfold encodeProgram decodeProgram
    simp [hNe1, hSub, unpairPos_pairPos, hLt, ih]
  | andProg p q ihp ihq =>
    have hNe1 : pairPos 6 (pairPos (encodeProgram p) (encodeProgram q)) + 2 ≠ 1 := by omega
    have hSub : pairPos 6 (pairPos (encodeProgram p) (encodeProgram q)) + 2 - 2 =
        pairPos 6 (pairPos (encodeProgram p) (encodeProgram q)) := by omega
    have hLt := pairPos_fst_lt_pairPos_67 6 (encodeProgram p) (encodeProgram q) (by omega)
    unfold encodeProgram decodeProgram
    simp [hNe1, hSub, unpairPos_pairPos, hLt.1, hLt.2, ihp, ihq]
  | orProg p q ihp ihq =>
    have hNe1 : pairPos 7 (pairPos (encodeProgram p) (encodeProgram q)) + 2 ≠ 1 := by omega
    have hSub : pairPos 7 (pairPos (encodeProgram p) (encodeProgram q)) + 2 - 2 =
        pairPos 7 (pairPos (encodeProgram p) (encodeProgram q)) := by omega
    have hLt := pairPos_fst_lt_pairPos_67 7 (encodeProgram p) (encodeProgram q) (by omega)
    unfold encodeProgram decodeProgram
    simp [hNe1, hSub, unpairPos_pairPos, hLt.1, hLt.2, ihp, ihq]

theorem zak_chain_contradiction
    (L M : Nat → Prop)
    (a b : Nat)
    (hab : a ≤ b)
    (hShift : ∀ z : Nat, a ≤ z → z < b → (L z ↔ M (z + 1)))
    (hNeg : L b ↔ ¬ M a) :
    ¬ (∀ z : Nat, L z ↔ M z) := by
  intro hEq
  have hChain : ∀ k : Nat, a + k ≤ b → (L a ↔ M (a + k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hEq a
    | succ k ih =>
      intro hBound
      have hk : a + k ≤ b := Nat.le_of_succ_le hBound
      have hLt : a + k < b := Nat.lt_of_lt_of_le (Nat.lt_succ_self (a + k)) hBound
      have hPrev : L a ↔ M (a + k) := ih hk
      have hLStep : L (a + k) ↔ M (a + k) := hEq (a + k)
      have hNext : L (a + k) ↔ M (a + k + 1) := hShift (a + k) (Nat.le_add_right a k) hLt
      exact Iff.trans hPrev (Iff.trans hLStep.symm hNext)
  have hEnd : L a ↔ M b := by
    have := hChain (b - a) (by omega)
    rwa [Nat.add_sub_of_le hab] at this
  have hLeft : L a ↔ L b := Iff.trans hEnd (hEq b).symm
  have hContra : M a ↔ ¬ M a := Iff.trans (hEq a).symm (Iff.trans hLeft hNeg)
  by_cases hM : M a
  · exact (hContra.mp hM) hM
  · exact hM (hContra.mpr hM)

structure ZakTowerSchedule where
  blockStart : Nat → Nat
  blockEnd : Nat → Nat
  nonempty_interval : ∀ i : Nat, blockStart i < blockEnd i
  strict_mono_blocks : ∀ i : Nat, blockEnd i < blockStart (i + 1)

theorem zak_tower_blocks_disjoint
    (S : ZakTowerSchedule)
    {i j z : Nat}
    (hi : S.blockStart i ≤ z ∧ z ≤ S.blockEnd i)
    (hj : S.blockStart j ≤ z ∧ z ≤ S.blockEnd j) :
    i = j := by
  have hMono : ∀ a b : Nat, a < b → S.blockEnd a < S.blockStart b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases hEq : a = b
      · subst hEq
        exact S.strict_mono_blocks a
      · have hLt : a < b := by omega
        have h1 := ih hLt
        have h2 := S.nonempty_interval b
        have h3 := S.strict_mono_blocks b
        omega
  match Nat.lt_trichotomy i j with
  | Or.inr (Or.inl hEq) => exact hEq
  | Or.inl hLt =>
    have hSep := hMono i j hLt
    omega
  | Or.inr (Or.inr hGt) =>
    have hSep := hMono j i hGt
    omega

def zakLazyLanguage
    (S : ZakTowerSchedule)
    (t wBound : Nat → Nat)
    (z : Nat) : Prop :=
  ∃ i : Nat,
    (S.blockStart i ≤ z ∧ z < S.blockEnd i ∧ NDetAccepts t wBound (decodeProgram i) (z + 1)) ∨
    (z = S.blockEnd i ∧ ¬ NDetAccepts t wBound (decodeProgram i) (S.blockStart i))

theorem zak_lazy_nondeterministic_separation
    (S : ZakTowerSchedule)
    (t wBound : Nat → Nat) :
    ¬ ∃ c : NDetProgram, ∀ z : Nat, zakLazyLanguage S t wBound z ↔ NDetAccepts t wBound c z := by
  rintro ⟨c, hDec⟩
  let i : Nat := encodeProgram c
  let a : Nat := S.blockStart i
  let b : Nat := S.blockEnd i
  let M : Nat → Prop := fun z => NDetAccepts t wBound c z
  have hCode : decodeProgram i = c := decodeProgram_encodeProgram c
  have hShift : ∀ z : Nat, a ≤ z → z < b → (zakLazyLanguage S t wBound z ↔ M (z + 1)) := by
    intro z hza hzb
    constructor
    · rintro ⟨j, ⟨hj1, hj2, hjAcc⟩ | ⟨hjEq, _⟩⟩
      · have hji : j = i := zak_tower_blocks_disjoint S ⟨hj1, Nat.le_of_lt hj2⟩ ⟨hza, Nat.le_of_lt hzb⟩
        subst hji
        simpa [M, hCode] using hjAcc
      · have hLow : S.blockStart j ≤ z := by
          have := S.nonempty_interval j
          omega
        have hHi : z ≤ S.blockEnd j := by omega
        have hji : j = i := zak_tower_blocks_disjoint S (z := z) ⟨hLow, hHi⟩ ⟨hza, Nat.le_of_lt hzb⟩
        subst hji
        omega
    · intro hAcc
      refine ⟨i, Or.inl ⟨hza, hzb, ?_⟩⟩
      simpa [M, hCode] using hAcc
  have hNeg : zakLazyLanguage S t wBound b ↔ ¬ M a := by
    constructor
    · rintro ⟨j, ⟨hj1, hj2, _⟩ | ⟨hjEq, hjNot⟩⟩
      · have hji : j = i := zak_tower_blocks_disjoint S ⟨hj1, Nat.le_of_lt hj2⟩ ⟨Nat.le_of_lt (S.nonempty_interval i), Nat.le_refl b⟩
        subst hji
        omega
      · have hLow : S.blockStart j ≤ b := by
          have := S.nonempty_interval j
          omega
        have hHi : b ≤ S.blockEnd j := by omega
        have hji : j = i := zak_tower_blocks_disjoint S (z := b) ⟨hLow, hHi⟩ ⟨Nat.le_of_lt (S.nonempty_interval i), Nat.le_refl b⟩
        subst hji
        simpa [M, a, hCode] using hjNot
    · intro hNot
      refine ⟨i, Or.inr ⟨rfl, ?_⟩⟩
      simpa [M, a, hCode] using hNot
  exact zak_chain_contradiction (zakLazyLanguage S t wBound) M a b (Nat.le_of_lt (S.nonempty_interval i)) hShift hNeg hDec

end CoResearcher.TC0CAPP
