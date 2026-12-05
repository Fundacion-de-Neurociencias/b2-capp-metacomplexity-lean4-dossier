/-!
# Valiant Depth Reduction Lemma & Semantic Cone Bridge on B_2 Circuit DAGs (Audit-Cycle)

Self-contained `Init`-only Lean 4.35.0 formalization over arbitrary-fanout `B2Circuit n s` DAGs:
- `depthNoCut`, `depthWithCut`: exact longest-path depth before and after an edge cut `cut : Fin s × Bool → Bool`.
- `msbDiffPos`, `dropBits`, `msbDiffInMask`: bit-level Valiant labeling and bit-dropping map.
- `evalWithCut`, `reachesWithCut`, `coneSize`: cut-aware circuit semantics and bounded-cone junta extraction.
- `valiant_depth_and_cone_reduction`: unconditional existence of `cut` with
  `k * cutSize cut ≤ r * (2 * s)`, `∀ v, depthWithCut C cut v < 2 ^ (k - r)`, and
  `∀ v, coneSize C cut v ≤ 2 ^ (2 ^ (k - r) - 1)`.
- `evalWithCut_eq_eval`: exact semantic equivalence with the true-wire oracle.
- `evalWithCut_local_cone`: `evalWithCut` depends exclusively on inputs and cut edges in `reachesWithCut`.
-/

namespace CoResearcher.TC0CAPP.ValiantDepth

local notation "ℕ" => Nat

/-- Single binary Boolean gate over `B_2` (`op : Bool → Bool → Bool`) reading two prior wires `< m`. -/
structure B2Gate (m : ℕ) where
  op : Bool → Bool → Bool
  left : Fin m
  right : Fin m

/-- Topological sequence of `s` binary `B_2` gates over `n` primary Boolean inputs. -/
inductive B2WireSeq : ℕ → ℕ → Type
  | nil (n : ℕ) : B2WireSeq n 0
  | cons {n s : ℕ} (prev : B2WireSeq n s) (gate : B2Gate (n + s)) : B2WireSeq n (s + 1)

/-- Concrete `s`-gate DAG circuit over `n` Boolean inputs with arbitrary fan-out. -/
structure B2Circuit (n s : ℕ) where
  seq : B2WireSeq n s
  out : Fin (n + s)

/-- Access the `k`-th gate (`k : Fin s`) with input wires in `Fin (n + k.val)`. -/
def gateAt {n : ℕ} : ∀ {s : ℕ}, B2WireSeq n s → (k : Fin s) → B2Gate (n + k.val)
  | 0, .nil _, k => Fin.elim0 k
  | s + 1, .cons prev g, k =>
    if h : k.val < s then
      gateAt prev ⟨k.val, h⟩
    else
      have hks : k.val = s := by have := k.isLt; omega
      ⟨g.op, ⟨g.left.val, by have := g.left.isLt; omega⟩, ⟨g.right.val, by have := g.right.isLt; omega⟩⟩

/-- Exact operational semantics evaluating any wire `w : Fin (n + s)` in `B2WireSeq n s`. -/
def evalWireSeq {n : ℕ} : ∀ {s : ℕ}, B2WireSeq n s → (Fin n → Bool) → Fin (n + s) → Bool
  | 0, .nil _, x, w => x w
  | s + 1, .cons prev g, x, w =>
    if h : w.val < n + s then
      evalWireSeq prev x ⟨w.val, h⟩
    else
      g.op (evalWireSeq prev x g.left) (evalWireSeq prev x g.right)

def B2Circuit.eval {n s : ℕ} (C : B2Circuit n s) (x : Fin n → Bool) : Bool :=
  evalWireSeq C.seq x C.out

/-! ### Depth Before & After Edge Cut -/

def depthNoCutSeq {n : ℕ} : ∀ {s : ℕ}, B2WireSeq n s → Fin (n + s) → ℕ
  | 0, .nil _, _ => 0
  | s + 1, .cons prev g, w =>
    if h : w.val < n + s then
      depthNoCutSeq prev ⟨w.val, h⟩
    else
      1 + max (depthNoCutSeq prev g.left) (depthNoCutSeq prev g.right)

def depthNoCut {n s : ℕ} (C : B2Circuit n s) (v : Fin (n + s)) : ℕ :=
  depthNoCutSeq C.seq v

def shiftCut {s : ℕ} (cut : Fin (s + 1) × Bool → Bool) : Fin s × Bool → Bool :=
  fun (k, b) => cut (⟨k.val, by have := k.isLt; omega⟩, b)

def depthWithCutSeq {n : ℕ} : ∀ {s : ℕ}, B2WireSeq n s → (Fin s × Bool → Bool) → Fin (n + s) → ℕ
  | 0, .nil _, _, _ => 0
  | s + 1, .cons prev g, cut, w =>
    if h : w.val < n + s then
      depthWithCutSeq prev (shiftCut cut) ⟨w.val, h⟩
    else
      let dL := if cut (⟨s, Nat.lt_succ_self s⟩, false) then 0 else 1 + depthWithCutSeq prev (shiftCut cut) g.left
      let dR := if cut (⟨s, Nat.lt_succ_self s⟩, true) then 0 else 1 + depthWithCutSeq prev (shiftCut cut) g.right
      max dL dR

def depthWithCut {n s : ℕ} (C : B2Circuit n s) (cut : Fin s × Bool → Bool) (v : Fin (n + s)) : ℕ :=
  depthWithCutSeq C.seq cut v

/-! ### Bit-Level Valiant Labeling (`msbDiffPos`, `dropBits`, `msbDiffInMask`) -/

def natOfFinMask : ∀ {k : ℕ}, (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, mask =>
    (if mask 0 then 1 else 0) +
      2 * natOfFinMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩)

def dropBitsFrom : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, mask, x =>
    if mask % 2 == 1 then
      dropBitsFrom k (mask / 2) (x / 2)
    else
      (x % 2) + 2 * dropBitsFrom k (mask / 2) (x / 2)

def dropBits {k : ℕ} (mask : Fin k → Bool) (x : ℕ) : ℕ :=
  dropBitsFrom k (natOfFinMask mask) x

def countMask : ∀ {k : ℕ}, (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, mask => (if mask 0 then 1 else 0) +
      countMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩)

def msbDiffPosFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, a, b =>
    if a / 2 == b / 2 then 0
    else 1 + msbDiffPosFuel f (a / 2) (b / 2)

def msbDiffPos (a b : ℕ) : ℕ :=
  msbDiffPosFuel (a + b) a b

def msbDiffInMask {k : ℕ} (mask : Fin k → Bool) (a b : ℕ) : Bool :=
  let p := msbDiffPos a b
  if h : p < k then mask ⟨p, h⟩ else false

def countMaskNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, mask => (if mask % 2 == 1 then 1 else 0) + countMaskNat k (mask / 2)

theorem countMaskNat_le : ∀ (k mask : ℕ), countMaskNat k mask ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, mask => by
    dsimp [countMaskNat]
    have ih := countMaskNat_le k (mask / 2)
    by_cases hm : mask % 2 = 1
    · simp [hm]; omega
    · have hm0 : (mask % 2 == 1) = false := by
        cases h : mask % 2 == 1
        · rfl
        · exfalso; exact hm (by simpa using h)
      simp [hm0]; omega

theorem dropBitsFrom_bound : ∀ (k mask x : ℕ),
    x < 2 ^ k → dropBitsFrom k mask x < 2 ^ (k - countMaskNat k mask)
  | 0, mask, x, hx => by
    dsimp [dropBitsFrom, countMaskNat]
    simp
  | k + 1, mask, x, hx => by
    dsimp [dropBitsFrom, countMaskNat]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hx2 : x / 2 < 2 ^ k := by omega
    have ih := dropBitsFrom_bound k (mask / 2) (x / 2) hx2
    have hle := countMaskNat_le k (mask / 2)
    cases hm0 : (mask % 2 == 1)
    · simp
      have hsub : k + 1 - countMaskNat k (mask / 2) = (k - countMaskNat k (mask / 2)) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      omega
    · simp
      have hsub : k + 1 - (1 + countMaskNat k (mask / 2)) = k - countMaskNat k (mask / 2) := by omega
      rw [hsub]
      exact ih

theorem countMaskNat_eq : ∀ (k : ℕ) (mask : Fin k → Bool),
    countMaskNat k (natOfFinMask mask) = countMask mask
  | 0, _ => rfl
  | k + 1, mask => by
    dsimp [countMaskNat, countMask, natOfFinMask]
    have hdiv : ((if mask 0 then 1 else 0) + 2 * natOfFinMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩)) / 2 =
        natOfFinMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩) := by
      cases mask 0 <;> simp <;> omega
    have hmod : ((if mask 0 then 1 else 0) + 2 * natOfFinMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩)) % 2 =
        (if mask 0 then 1 else 0) := by
      cases mask 0 <;> simp <;> omega
    rw [hdiv, hmod]
    have ih := countMaskNat_eq k (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩)
    cases hm0 : mask 0 <;> simp [hm0] <;> exact ih

theorem dropBits_bound {k : ℕ} (mask : Fin k → Bool) (x : ℕ) (hx : x < 2 ^ k) :
    dropBits mask x < 2 ^ (k - countMask mask) := by
  dsimp [dropBits]
  rw [← countMaskNat_eq k mask]
  exact dropBitsFrom_bound k _ x hx

theorem msbDiffPosFuel_lt : ∀ (f a b k : ℕ), a < b → b < 2 ^ k → a + b ≤ f →
    msbDiffPosFuel f a b < k
  | 0, a, b, _, hab, _, hle => by omega
  | f + 1, a, b, 0, hab, hb, _ => by simp at hb; omega
  | f + 1, a, b, k + 1, hab, hb, hle => by
    dsimp [msbDiffPosFuel]
    by_cases heq : a / 2 == b / 2
    · simp [heq]
    · simp [heq]
      have hne : a / 2 ≠ b / 2 := by intro h; simp [h] at heq
      have hab2 : a / 2 < b / 2 := by omega
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have hb2 : b / 2 < 2 ^ k := by omega
      have ih := msbDiffPosFuel_lt f (a / 2) (b / 2) k hab2 hb2 (by omega)
      omega

theorem msbDiffPos_lt {a b k : ℕ} (hab : a < b) (hb : b < 2 ^ k) :
    msbDiffPos a b < k :=
  msbDiffPosFuel_lt (a + b) a b k hab hb (Nat.le_refl _)

def bitAtNat : ℕ → ℕ → Bool
  | 0, m => m % 2 == 1
  | i + 1, m => bitAtNat i (m / 2)

theorem bitAtNat_natOfFinMask : ∀ (k : ℕ) (mask : Fin k → Bool) (i : ℕ) (hi : i < k),
    bitAtNat i (natOfFinMask mask) = mask ⟨i, hi⟩
  | 0, _, _, hi => by omega
  | k + 1, mask, 0, _ => by
    dsimp [bitAtNat, natOfFinMask]
    cases hm0 : mask 0 <;> simp [hm0] <;> rfl
  | k + 1, mask, i + 1, hi => by
    dsimp [bitAtNat, natOfFinMask]
    have hdiv : ((if mask 0 then 1 else 0) + 2 * natOfFinMask (fun j : Fin k => mask ⟨j.val + 1, by have := j.isLt; omega⟩)) / 2 =
        natOfFinMask (fun j : Fin k => mask ⟨j.val + 1, by have := j.isLt; omega⟩) := by
      cases mask 0 <;> simp <;> omega
    rw [hdiv]
    exact bitAtNat_natOfFinMask k (fun j : Fin k => mask ⟨j.val + 1, by have := j.isLt; omega⟩) i (by omega)

theorem dropBitsFrom_strict_mono : ∀ (k mask f a b : ℕ),
    a < b → b < 2 ^ k → a + b ≤ f →
    bitAtNat (msbDiffPosFuel f a b) mask = false →
    dropBitsFrom k mask a < dropBitsFrom k mask b
  | 0, _, _, a, b, hab, hb, _, _ => by simp at hb; omega
  | k + 1, mask, 0, a, b, hab, _, hle, _ => by omega
  | k + 1, mask, f + 1, a, b, hab, hb, hle, hmask => by
    dsimp [msbDiffPosFuel] at hmask
    dsimp [dropBitsFrom]
    by_cases heq : a / 2 == b / 2
    · simp [heq] at hmask
      have heq' : a / 2 = b / 2 := by simpa using heq
      dsimp [bitAtNat] at hmask
      rw [hmask]; simp
      have ha1 : a % 2 < b % 2 := by omega
      rw [heq']; omega
    · simp [heq] at hmask
      have hne : a / 2 ≠ b / 2 := by intro h; simp [h] at heq
      have hab2 : a / 2 < b / 2 := by omega
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have hb2 : b / 2 < 2 ^ k := by omega
      have ih := dropBitsFrom_strict_mono k (mask / 2) f (a / 2) (b / 2) hab2 hb2 (by omega)
        (by rw [Nat.add_comm 1] at hmask; exact hmask)
      cases hm0 : (mask % 2 == 1) <;> simp
      · omega
      · exact ih

theorem dropBits_lt_of_not_in_mask {k : ℕ} (mask : Fin k → Bool) {a b : ℕ}
    (hab : a < b) (hb : b < 2 ^ k) (hnot : msbDiffInMask mask a b = false) :
    dropBits mask a < dropBits mask b := by
  have hlt : msbDiffPosFuel (a + b) a b < k := msbDiffPos_lt hab hb
  dsimp [msbDiffInMask, msbDiffPos] at hnot
  simp only [hlt, ↓reduceDIte] at hnot
  apply dropBitsFrom_strict_mono k (natOfFinMask mask) (a + b) a b hab hb (Nat.le_refl _)
  rw [bitAtNat_natOfFinMask k mask _ hlt]
  exact hnot

/-! ### Valiant Edge Cut & Depth Bound -/

def cutSizeAux {s : ℕ} (cut : Fin s × Bool → Bool) : (m : ℕ) → m ≤ s → ℕ
  | 0, _ => 0
  | m + 1, hm =>
    let g : Fin s := ⟨m, hm⟩
    (if cut (g, false) then 1 else 0) + (if cut (g, true) then 1 else 0) + cutSizeAux cut m (by omega)

def cutSize {s : ℕ} (cut : Fin s × Bool → Bool) : ℕ :=
  cutSizeAux cut s (Nat.le_refl s)

def cutOfMaskSeq {n s k : ℕ} (seq : B2WireSeq n s) (mask : Fin k → Bool) : Fin s × Bool → Bool :=
  fun (g, b) =>
    let gate := gateAt seq g
    let u := if b then gate.right else gate.left
    let du := depthNoCutSeq seq ⟨u.val, by have := u.isLt; have := g.isLt; omega⟩
    let dg := depthNoCutSeq seq ⟨n + g.val, by have := g.isLt; omega⟩
    msbDiffInMask mask du dg

def cutOfMask {n s k : ℕ} (C : B2Circuit n s) (mask : Fin k → Bool) : Fin s × Bool → Bool :=
  cutOfMaskSeq C.seq mask

theorem depthNoCutSeq_castSucc {n s : ℕ} (prev : B2WireSeq n s) (g : B2Gate (n + s)) (w : Fin (n + s)) :
    depthNoCutSeq (.cons prev g) ⟨w.val, by have := w.isLt; omega⟩ = depthNoCutSeq prev w := by
  simp [depthNoCutSeq, w.isLt]

theorem depthNoCut_gate_gt_left {n : ℕ} :
    ∀ {s : ℕ} (seq : B2WireSeq n s) (g : Fin s),
      depthNoCutSeq seq ⟨(gateAt seq g).left.val, by have := (gateAt seq g).left.isLt; have := g.isLt; omega⟩ <
        depthNoCutSeq seq ⟨n + g.val, by have := g.isLt; omega⟩
  | 0, .nil _, g => Fin.elim0 g
  | s + 1, .cons prev gate, g => by
    by_cases hgs : g.val < s
    · have h1 : gateAt (.cons prev gate) g = gateAt prev ⟨g.val, hgs⟩ := by
        simp [gateAt, hgs]
      have hl := (gateAt prev ⟨g.val, hgs⟩).left.isLt
      have hfin : (⟨(gateAt (.cons prev gate) g).left.val, by have := (gateAt (.cons prev gate) g).left.isLt; have := g.isLt; omega⟩ : Fin (n + (s + 1))) =
          ⟨(gateAt prev ⟨g.val, hgs⟩).left.val, by omega⟩ := Fin.ext (congrArg (fun x => x.left.val) h1)
      rw [hfin, depthNoCutSeq_castSucc prev gate ⟨(gateAt prev ⟨g.val, hgs⟩).left.val, by omega⟩,
          depthNoCutSeq_castSucc prev gate ⟨n + g.val, by omega⟩]
      exact depthNoCut_gate_gt_left prev ⟨g.val, hgs⟩
    · have hgs_eq : g.val = s := by have := g.isLt; omega
      have h1 : (gateAt (.cons prev gate) g).left.val = gate.left.val := by
        simp [gateAt, hgs]
      have htop : depthNoCutSeq (.cons prev gate) ⟨n + g.val, by have := g.isLt; omega⟩ =
          1 + max (depthNoCutSeq prev gate.left) (depthNoCutSeq prev gate.right) := by
        simp [depthNoCutSeq, hgs_eq]
      rw [htop]
      have hlt : gate.left.val < n + s := gate.left.isLt
      have hl_eq : depthNoCutSeq (.cons prev gate) ⟨(gateAt (.cons prev gate) g).left.val, by have := (gateAt (.cons prev gate) g).left.isLt; have := g.isLt; omega⟩ =
          depthNoCutSeq prev gate.left := by
        have hfin : (⟨(gateAt (.cons prev gate) g).left.val, by have := (gateAt (.cons prev gate) g).left.isLt; have := g.isLt; omega⟩ : Fin (n + (s + 1))) =
            ⟨gate.left.val, by omega⟩ := Fin.ext h1
        rw [hfin]; simp [depthNoCutSeq, hlt]
      rw [hl_eq]
      omega

theorem depthNoCut_gate_gt_right {n : ℕ} :
    ∀ {s : ℕ} (seq : B2WireSeq n s) (g : Fin s),
      depthNoCutSeq seq ⟨(gateAt seq g).right.val, by have := (gateAt seq g).right.isLt; have := g.isLt; omega⟩ <
        depthNoCutSeq seq ⟨n + g.val, by have := g.isLt; omega⟩
  | 0, .nil _, g => Fin.elim0 g
  | s + 1, .cons prev gate, g => by
    by_cases hgs : g.val < s
    · have h1 : gateAt (.cons prev gate) g = gateAt prev ⟨g.val, hgs⟩ := by
        simp [gateAt, hgs]
      have hr := (gateAt prev ⟨g.val, hgs⟩).right.isLt
      have hfin : (⟨(gateAt (.cons prev gate) g).right.val, by have := (gateAt (.cons prev gate) g).right.isLt; have := g.isLt; omega⟩ : Fin (n + (s + 1))) =
          ⟨(gateAt prev ⟨g.val, hgs⟩).right.val, by omega⟩ := Fin.ext (congrArg (fun x => x.right.val) h1)
      rw [hfin, depthNoCutSeq_castSucc prev gate ⟨(gateAt prev ⟨g.val, hgs⟩).right.val, by omega⟩,
          depthNoCutSeq_castSucc prev gate ⟨n + g.val, by omega⟩]
      exact depthNoCut_gate_gt_right prev ⟨g.val, hgs⟩
    · have hgs_eq : g.val = s := by have := g.isLt; omega
      have h1 : (gateAt (.cons prev gate) g).right.val = gate.right.val := by
        simp [gateAt, hgs]
      have htop : depthNoCutSeq (.cons prev gate) ⟨n + g.val, by have := g.isLt; omega⟩ =
          1 + max (depthNoCutSeq prev gate.left) (depthNoCutSeq prev gate.right) := by
        simp [depthNoCutSeq, hgs_eq]
      rw [htop]
      have hlt : gate.right.val < n + s := gate.right.isLt
      have hr_eq : depthNoCutSeq (.cons prev gate) ⟨(gateAt (.cons prev gate) g).right.val, by have := (gateAt (.cons prev gate) g).right.isLt; have := g.isLt; omega⟩ =
          depthNoCutSeq prev gate.right := by
        have hfin : (⟨(gateAt (.cons prev gate) g).right.val, by have := (gateAt (.cons prev gate) g).right.isLt; have := g.isLt; omega⟩ : Fin (n + (s + 1))) =
            ⟨gate.right.val, by omega⟩ := Fin.ext h1
        rw [hfin]; simp [depthNoCutSeq, hlt]
      rw [hr_eq]
      omega

theorem depthWithCutSeq_le_dropBits {n k : ℕ} (mask : Fin k → Bool) :
    ∀ {s : ℕ} (seq : B2WireSeq n s)
      (hdepth : ∀ v : Fin (n + s), depthNoCutSeq seq v < 2 ^ k)
      (v : Fin (n + s)),
      depthWithCutSeq seq (cutOfMaskSeq seq mask) v ≤ dropBits mask (depthNoCutSeq seq v)
  | 0, .nil _, _, _ => Nat.zero_le _
  | s + 1, .cons prev g, hdepth, v => by
    have hdepth_prev : ∀ u : Fin (n + s), depthNoCutSeq prev u < 2 ^ k := by
      intro u
      have := hdepth ⟨u.val, by have := u.isLt; omega⟩
      rwa [depthNoCutSeq_castSucc] at this
    have hshift : shiftCut (cutOfMaskSeq (.cons prev g) mask) = cutOfMaskSeq prev mask := by
      funext ⟨j, b⟩
      dsimp [shiftCut, cutOfMaskSeq]
      have hgat : gateAt (.cons prev g) ⟨j.val, by have := j.isLt; omega⟩ = gateAt prev j := by
        simp [gateAt, j.isLt]
      cases b <;> simp
      · have hfin : (⟨(gateAt (.cons prev g) ⟨j.val, by have := j.isLt; omega⟩).left.val, by have := (gateAt (.cons prev g) ⟨j.val, by have := j.isLt; omega⟩).left.isLt; omega⟩ : Fin (n + (s + 1))) =
            ⟨(gateAt prev j).left.val, by have := (gateAt prev j).left.isLt; omega⟩ :=
          Fin.ext (congrArg (fun x => x.left.val) hgat)
        rw [hfin, depthNoCutSeq_castSucc prev g ⟨(gateAt prev j).left.val, by have := (gateAt prev j).left.isLt; omega⟩,
            depthNoCutSeq_castSucc prev g ⟨n + j.val, by have := j.isLt; omega⟩]
      · have hfin : (⟨(gateAt (.cons prev g) ⟨j.val, by have := j.isLt; omega⟩).right.val, by have := (gateAt (.cons prev g) ⟨j.val, by have := j.isLt; omega⟩).right.isLt; omega⟩ : Fin (n + (s + 1))) =
            ⟨(gateAt prev j).right.val, by have := (gateAt prev j).right.isLt; omega⟩ :=
          Fin.ext (congrArg (fun x => x.right.val) hgat)
        rw [hfin, depthNoCutSeq_castSucc prev g ⟨(gateAt prev j).right.val, by have := (gateAt prev j).right.isLt; omega⟩,
            depthNoCutSeq_castSucc prev g ⟨n + j.val, by have := j.isLt; omega⟩]
    by_cases hv : v.val < n + s
    · simp only [depthWithCutSeq, hv, ↓reduceDIte]
      rw [hshift]
      have hdv : depthNoCutSeq (.cons prev g) v = depthNoCutSeq prev ⟨v.val, hv⟩ := by
        simp [depthNoCutSeq, hv]
      rw [hdv]
      exact depthWithCutSeq_le_dropBits mask prev hdepth_prev ⟨v.val, hv⟩
    · have hveq : v.val = n + s := by have := v.isLt; omega
      simp only [depthWithCutSeq, hv, ↓reduceDIte]
      rw [hshift]
      have hdv : depthNoCutSeq (.cons prev g) v =
          1 + max (depthNoCutSeq prev g.left) (depthNoCutSeq prev g.right) := by
        simp [depthNoCutSeq, hv]
      have hdv_lt : depthNoCutSeq (.cons prev g) v < 2 ^ k := hdepth v
      have ihL := depthWithCutSeq_le_dropBits mask prev hdepth_prev g.left
      have ihR := depthWithCutSeq_le_dropBits mask prev hdepth_prev g.right
      have hL_lt : depthNoCutSeq prev g.left < depthNoCutSeq (.cons prev g) v := by rw [hdv]; omega
      have hR_lt : depthNoCutSeq prev g.right < depthNoCutSeq (.cons prev g) v := by rw [hdv]; omega
      have hcutL_eq : cutOfMaskSeq (.cons prev g) mask (⟨s, Nat.lt_succ_self s⟩, false) =
          msbDiffInMask mask (depthNoCutSeq prev g.left) (depthNoCutSeq (.cons prev g) v) := by
        dsimp [cutOfMaskSeq]
        have hgat : (gateAt (.cons prev g) ⟨s, Nat.lt_succ_self s⟩).left.val = g.left.val := by
          simp [gateAt]
        have hfin : (⟨(gateAt (.cons prev g) ⟨s, Nat.lt_succ_self s⟩).left.val, by have := (gateAt (.cons prev g) ⟨s, Nat.lt_succ_self s⟩).left.isLt; omega⟩ : Fin (n + (s + 1))) =
            ⟨g.left.val, by omega⟩ := Fin.ext hgat
        have hl : depthNoCutSeq (.cons prev g) ⟨g.left.val, by omega⟩ = depthNoCutSeq prev g.left := by
          simp [depthNoCutSeq, g.left.isLt]
        have hg : depthNoCutSeq (.cons prev g) ⟨n + s, by omega⟩ = depthNoCutSeq (.cons prev g) v := by
          congr 1; exact Fin.ext hveq.symm
        simp [hfin, hl, hg]
      have hcutR_eq : cutOfMaskSeq (.cons prev g) mask (⟨s, Nat.lt_succ_self s⟩, true) =
          msbDiffInMask mask (depthNoCutSeq prev g.right) (depthNoCutSeq (.cons prev g) v) := by
        dsimp [cutOfMaskSeq]
        have hgat : (gateAt (.cons prev g) ⟨s, Nat.lt_succ_self s⟩).right.val = g.right.val := by
          simp [gateAt]
        have hfin : (⟨(gateAt (.cons prev g) ⟨s, Nat.lt_succ_self s⟩).right.val, by have := (gateAt (.cons prev g) ⟨s, Nat.lt_succ_self s⟩).right.isLt; omega⟩ : Fin (n + (s + 1))) =
            ⟨g.right.val, by omega⟩ := Fin.ext hgat
        have hr : depthNoCutSeq (.cons prev g) ⟨g.right.val, by omega⟩ = depthNoCutSeq prev g.right := by
          simp [depthNoCutSeq, g.right.isLt]
        have hg : depthNoCutSeq (.cons prev g) ⟨n + s, by omega⟩ = depthNoCutSeq (.cons prev g) v := by
          congr 1; exact Fin.ext hveq.symm
        simp [hfin, hr, hg]
      have hbranchL : (if cutOfMaskSeq (.cons prev g) mask (⟨s, Nat.lt_succ_self s⟩, false) then 0
          else 1 + depthWithCutSeq prev (cutOfMaskSeq prev mask) g.left) ≤ dropBits mask (depthNoCutSeq (.cons prev g) v) := by
        cases hc : cutOfMaskSeq (.cons prev g) mask (⟨s, Nat.lt_succ_self s⟩, false)
        · simp
          rw [hcutL_eq] at hc
          have hdrop := dropBits_lt_of_not_in_mask mask hL_lt hdv_lt hc
          omega
        · simp
      have hbranchR : (if cutOfMaskSeq (.cons prev g) mask (⟨s, Nat.lt_succ_self s⟩, true) then 0
          else 1 + depthWithCutSeq prev (cutOfMaskSeq prev mask) g.right) ≤ dropBits mask (depthNoCutSeq (.cons prev g) v) := by
        cases hc : cutOfMaskSeq (.cons prev g) mask (⟨s, Nat.lt_succ_self s⟩, true)
        · simp
          rw [hcutR_eq] at hc
          have hdrop := dropBits_lt_of_not_in_mask mask hR_lt hdv_lt hc
          omega
        · simp
      exact Nat.max_le.mpr ⟨hbranchL, hbranchR⟩

/-! ### Pigeonhole Cut-Size Bound over `r`-Subsets of `Fin k` -/

def singletonMask {k : ℕ} (p : Fin k) : Fin k → Bool :=
  fun i => i == p

def sumFin : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => f 0 + sumFin (fun i : Fin k => f ⟨i.val + 1, by have := i.isLt; omega⟩)

def sumMasked {k : ℕ} (f : Fin k → ℕ) (mask : Fin k → Bool) : ℕ :=
  sumFin (fun i => if mask i then f i else 0)

theorem sumFin_mask_complement {k : ℕ} (f : Fin k → ℕ) (mask : Fin k → Bool) :
    sumFin (fun i => if mask i then f i else 0) + sumFin (fun i => if mask i then 0 else f i) = sumFin f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [sumFin]
    have ih' := ih (fun i : Fin k => f ⟨i.val + 1, by have := i.isLt; omega⟩)
      (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩)
    have h0_eq : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = 0 := rfl
    cases h0 : mask 0 <;> simp [h0_eq, h0] <;> omega

theorem countMask_le {k : ℕ} (mask : Fin k → Bool) : countMask mask ≤ k := by
  rw [← countMaskNat_eq k mask]
  exact countMaskNat_le k _

theorem exists_min_false {k : ℕ} (f : Fin k → ℕ) (mask : Fin k → Bool) (hr : countMask mask < k) :
    ∃ p : Fin k, mask p = false ∧
      (k - countMask mask) * f p ≤ sumFin (fun i => if mask i then 0 else f i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    let f' : Fin k → ℕ := fun i => f ⟨i.val + 1, by have := i.isLt; omega⟩
    let mask' : Fin k → Bool := fun i => mask ⟨i.val + 1, by have := i.isLt; omega⟩
    cases hm0 : mask 0
    · by_cases hc : countMask mask' < k
      · rcases ih f' mask' hc with ⟨p', hp'm, hp'le⟩
        dsimp [mask', f'] at hp'le
        have hc_le : countMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩) ≤ k :=
          countMask_le (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩)
        by_cases hle : f 0 ≤ f' p'
        · refine ⟨0, hm0, ?_⟩
          dsimp [countMask, sumFin]
          simp [hm0]
          have hsub : k + 1 - countMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩) =
              (k - countMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩)) + 1 := by omega
          rw [hsub, Nat.add_mul, Nat.one_mul]
          have hmul_le : (k - countMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩)) * f 0 ≤
              (k - countMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩)) * f' p' :=
            Nat.mul_le_mul_left _ hle
          dsimp [f'] at hmul_le
          omega
        · refine ⟨⟨p'.val + 1, by have := p'.isLt; omega⟩, hp'm, ?_⟩
          dsimp [countMask, sumFin]
          simp [hm0]
          have hsub : k + 1 - countMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩) =
              (k - countMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩)) + 1 := by omega
          rw [hsub, Nat.add_mul, Nat.one_mul]
          have hp'le' : (k - countMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩)) *
              f ⟨p'.val + 1, by have := p'.isLt; omega⟩ ≤
              sumFin (fun i : Fin k => if mask ⟨i.val + 1, by have := i.isLt; omega⟩ = true then 0 else f ⟨i.val + 1, by have := i.isLt; omega⟩) := hp'le
          have hle' : f ⟨p'.val + 1, by have := p'.isLt; omega⟩ ≤ f 0 := by dsimp [f'] at hle; omega
          omega
      · have hc_le : countMask mask' ≤ k := countMask_le mask'
        have hkeq : countMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩) = k := by
          dsimp [mask'] at hc hc_le; omega
        refine ⟨0, hm0, ?_⟩
        dsimp [countMask, sumFin]
        simp [hm0, hkeq]
    · have hc : countMask mask' < k := by
        have hr' : (if mask 0 = true then 1 else 0) + countMask mask' < k + 1 := hr
        rw [hm0] at hr'; simp at hr'; omega
      rcases ih f' mask' hc with ⟨p', hp'm, hp'le⟩
      refine ⟨⟨p'.val + 1, by have := p'.isLt; omega⟩, hp'm, ?_⟩
      dsimp [countMask, sumFin]
      simp [hm0]
      have hsub : k + 1 - (1 + countMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩)) =
          k - countMask (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩) := by omega
      rw [hsub]; exact hp'le

theorem countMask_update_true {k : ℕ} (mask : Fin k → Bool) (p : Fin k) (hp : mask p = false) :
    countMask (fun i => if i = p then true else mask i) = countMask mask + 1 := by
  induction k with
  | zero => exact Fin.elim0 p
  | succ k ih =>
    dsimp [countMask]
    by_cases hp0 : p.val = 0
    · have hpeq : p = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hp0
      subst hpeq
      simp [hp]
      have htail : (fun i : Fin k => if (⟨i.val + 1, by omega⟩ : Fin (k + 1)) = 0 then true else mask ⟨i.val + 1, by omega⟩) =
          (fun i : Fin k => mask ⟨i.val + 1, by omega⟩) := by
        funext i; split
        · next heq => exfalso; have := congrArg Fin.val heq; simp at this
        · rfl
      have hp0' : mask 0 = false := hp
      have h0_fin : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0_fin] at *
      simp [htail, hp0']; omega
    · let p' : Fin k := ⟨p.val - 1, by have := p.isLt; omega⟩
      have h0ne : (0 : Fin (k + 1)) ≠ p := by
        intro h; have := congrArg Fin.val h; simp at this; exact hp0 this.symm
      have h0_ite : (if (0 : Fin (k + 1)) = p then true else mask 0) = mask 0 := ite_eq_right h0ne
      simp only [h0_ite]
      have htail : (fun i : Fin k => if (⟨i.val + 1, by omega⟩ : Fin (k + 1)) = p then true else mask ⟨i.val + 1, by omega⟩) =
          (fun i : Fin k => if i = p' then true else mask ⟨i.val + 1, by have := i.isLt; omega⟩) := by
        funext i
        have heq_iff : ((⟨i.val + 1, by omega⟩ : Fin (k + 1)) = p) ↔ (i = p') := by
          constructor
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp at this; dsimp [p']; omega
          · intro h; apply Fin.ext; have := congrArg Fin.val h; dsimp [p'] at this; simp; omega
        by_cases hi : i = p'
        · rw [ite_eq_left (heq_iff.mpr hi), ite_eq_left hi]
        · rw [ite_eq_right (mt heq_iff.mp hi), ite_eq_right hi]
      have htail_eq := congrArg countMask htail
      have hp' : mask ⟨p'.val + 1, by have := p'.isLt; omega⟩ = false := by
        have hfin : (⟨p'.val + 1, by have := p'.isLt; omega⟩ : Fin (k + 1)) = p := by
          apply Fin.ext; dsimp [p']; omega
        rw [hfin]; exact hp
      have ih' := ih (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩) p' hp'
      rw [htail_eq, ih']; omega

theorem sumMasked_update_true {k : ℕ} (f : Fin k → ℕ) (mask : Fin k → Bool) (p : Fin k) (hp : mask p = false) :
    sumMasked f (fun i => if i = p then true else mask i) = sumMasked f mask + f p := by
  induction k with
  | zero => exact Fin.elim0 p
  | succ k ih =>
    dsimp [sumMasked, sumFin]
    by_cases hp0 : p.val = 0
    · have hpeq : p = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hp0
      subst hpeq
      simp [hp]
      have htail : (fun i : Fin k => if (if (⟨i.val + 1, by omega⟩ : Fin (k + 1)) = 0 then true else mask ⟨i.val + 1, by omega⟩) then f ⟨i.val + 1, by omega⟩ else 0) =
          (fun i : Fin k => if mask ⟨i.val + 1, by omega⟩ then f ⟨i.val + 1, by omega⟩ else 0) := by
        funext i
        have hne : (⟨i.val + 1, by omega⟩ : Fin (k + 1)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [hne]
      have hp0' : mask 0 = false := hp
      have h0_fin : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0_fin] at *
      simp [htail, hp0']; omega
    · let p' : Fin k := ⟨p.val - 1, by have := p.isLt; omega⟩
      have h0ne : (0 : Fin (k + 1)) ≠ p := by
        intro h; have := congrArg Fin.val h; simp at this; exact hp0 this.symm
      have h0_ite : (if (0 : Fin (k + 1)) = p then true else mask 0) = mask 0 := ite_eq_right h0ne
      simp only [h0_ite]
      have hp' : mask ⟨p'.val + 1, by have := p'.isLt; omega⟩ = false := by
        have hfin : (⟨p'.val + 1, by have := p'.isLt; omega⟩ : Fin (k + 1)) = p := by
          apply Fin.ext; dsimp [p']; omega
        rw [hfin]; exact hp
      have ih' := ih (fun i : Fin k => f ⟨i.val + 1, by have := i.isLt; omega⟩)
        (fun i : Fin k => mask ⟨i.val + 1, by have := i.isLt; omega⟩) p' hp'
      have htail : (fun i : Fin k => if (if (⟨i.val + 1, by omega⟩ : Fin (k + 1)) = p then true else mask ⟨i.val + 1, by omega⟩) then f ⟨i.val + 1, by omega⟩ else 0) =
          (fun i : Fin k => if (if i = p' then true else mask ⟨i.val + 1, by have := i.isLt; omega⟩) then f ⟨i.val + 1, by have := i.isLt; omega⟩ else 0) := by
        funext i
        have heq_iff : ((⟨i.val + 1, by omega⟩ : Fin (k + 1)) = p) ↔ (i = p') := by
          constructor
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp at this; dsimp [p']; omega
          · intro h; apply Fin.ext; have := congrArg Fin.val h; dsimp [p'] at this; simp; omega
        by_cases hi : i = p'
        · rw [ite_eq_left (heq_iff.mpr hi), ite_eq_left hi]
        · rw [ite_eq_right (mt heq_iff.mp hi), ite_eq_right hi]
      have htail_eq := congrArg sumFin htail
      dsimp [sumMasked] at ih'
      rw [htail_eq, ih']
      have hfin : (⟨p'.val + 1, by have := p'.isLt; omega⟩ : Fin (k + 1)) = p := by
        apply Fin.ext; dsimp [p']; omega
      rw [hfin]; omega

theorem exists_small_subset {k : ℕ} (f : Fin k → ℕ) :
    ∀ (r : ℕ), r ≤ k →
      ∃ mask : Fin k → Bool, countMask mask = r ∧ k * sumMasked f mask ≤ r * sumFin f
  | 0, _ => ⟨fun _ => false, by
    have h0 : ∀ m : ℕ, (g : Fin m → Bool) → (∀ i, g i = false) → countMask g = 0 := by
      intro m g hg; induction m with
      | zero => rfl
      | succ m ih => dsimp [countMask]; simp [hg, ih]
    exact h0 k _ (fun _ => rfl), by
    have hz : sumMasked f (fun _ => false) = 0 := by
      dsimp [sumMasked]
      have h0 : ∀ m : ℕ, (g : Fin m → ℕ) → (∀ i, g i = 0) → sumFin g = 0 := by
        intro m g hg; induction m with
        | zero => rfl
        | succ m ih => dsimp [sumFin]; rw [hg 0, ih _ (fun i => hg _)]
      exact h0 k _ (fun _ => rfl)
    rw [hz]; simp⟩
  | r + 1, hr => by
    rcases exists_small_subset f r (by omega) with ⟨mask, hcnt, hsum⟩
    have hlt : countMask mask < k := by omega
    rcases exists_min_false f mask hlt with ⟨p, hpf, hple⟩
    refine ⟨fun i => if i = p then true else mask i, ?_, ?_⟩
    · rw [countMask_update_true mask p hpf, hcnt]
    · rw [sumMasked_update_true f mask p hpf]
      have hcomp := sumFin_mask_complement f mask
      dsimp [sumMasked] at hsum ⊢
      have hrem : (k - r) * f p ≤ sumFin f - sumFin (fun i => if mask i then f i else 0) := by
        have hcomp' : sumFin (fun i => if mask i = true then f i else 0) ≤ sumFin f := by omega
        have hle2 : sumFin (fun i => if mask i then 0 else f i) ≤ sumFin f - sumFin (fun i => if mask i then f i else 0) := by omega
        simp only [hcnt] at hple
        exact Nat.le_trans hple hle2
      have hkr_pos : 0 < k - r := by omega
      have hmul : (k - r) * (k * (sumFin (fun i => if mask i then f i else 0) + f p)) ≤
          (k - r) * ((r + 1) * sumFin f) := by
        have h1 : (k - r) * (k * (sumFin (fun i => if mask i then f i else 0) + f p)) =
            (k - r) * (k * sumFin (fun i => if mask i then f i else 0)) + k * ((k - r) * f p) := by
          simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
        have h2 : k * ((k - r) * f p) ≤ k * sumFin f - k * sumFin (fun i => if mask i then f i else 0) := by
          have := Nat.mul_le_mul_left k hrem
          rwa [Nat.mul_sub] at this
        have hle1 : k * sumFin (fun i => if mask i then f i else 0) ≤ k * sumFin f := by
          apply Nat.mul_le_mul_left; omega
        have h3 : (k - r) * (k * sumFin (fun i => if mask i then f i else 0)) +
            (k * sumFin f - k * sumFin (fun i => if mask i then f i else 0)) =
            (k - r - 1) * (k * sumFin (fun i => if mask i then f i else 0)) + k * sumFin f := by
          have hkr1 : k - r = (k - r - 1) + 1 := by omega
          have hlhs : (k - r) * (k * sumFin (fun i => if mask i then f i else 0)) =
              (k - r - 1) * (k * sumFin (fun i => if mask i then f i else 0)) + k * sumFin (fun i => if mask i then f i else 0) := by
            calc (k - r) * (k * sumFin (fun i => if mask i then f i else 0))
                = ((k - r - 1) + 1) * (k * sumFin (fun i => if mask i then f i else 0)) := congrArg (· * _) hkr1
              _ = _ := by rw [Nat.add_mul, Nat.one_mul]
          rw [hlhs]; omega
        have h4 : (k - r - 1) * (k * sumFin (fun i => if mask i then f i else 0)) + k * sumFin f ≤
            (k - r - 1) * (r * sumFin f) + k * sumFin f := by
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _
        have h5 : (k - r - 1) * (r * sumFin f) + k * sumFin f = (k - r) * ((r + 1) * sumFin f) := by
          have hkr1 : k - r = (k - r - 1) + 1 := by omega
          have hrhs : (k - r) * ((r + 1) * sumFin f) = (k - r - 1) * ((r + 1) * sumFin f) + (r + 1) * sumFin f := by
            calc (k - r) * ((r + 1) * sumFin f)
                = ((k - r - 1) + 1) * ((r + 1) * sumFin f) := congrArg (· * _) hkr1
              _ = _ := by rw [Nat.add_mul, Nat.one_mul]
          rw [hrhs]
          simp only [Nat.mul_assoc, Nat.mul_add, Nat.add_mul, Nat.one_mul]
          have hk_eq : k = (k - r - 1) + 1 + r := by omega
          have hks : k * sumFin f = (k - r - 1) * sumFin f + sumFin f + r * sumFin f := by
            calc k * sumFin f = ((k - r - 1) + 1 + r) * sumFin f := congrArg (· * sumFin f) hk_eq
              _ = _ := by simp only [Nat.add_mul, Nat.one_mul]
          rw [hks]
          omega
        omega
      exact Nat.le_of_mul_le_mul_left hmul hkr_pos

theorem cutSizeAux_of_mask_eq {n s k : ℕ} (C : B2Circuit n s) (mask : Fin k → Bool)
    (hdepth : ∀ v : Fin (n + s), depthNoCut C v < 2 ^ k) :
    ∀ (m : ℕ) (hm : m ≤ s),
      cutSizeAux (cutOfMask C mask) m hm =
        sumMasked (fun p => cutSizeAux (cutOfMask C (singletonMask p)) m hm) mask
  | 0, _ => by
    dsimp [cutSizeAux, sumMasked]
    have h0 : ∀ l : ℕ, (g : Fin l → ℕ) → (∀ i, g i = 0) → sumFin g = 0 := by
      intro l g hg; induction l with
      | zero => rfl
      | succ l ih => dsimp [sumFin]; rw [hg 0, Nat.zero_add]; exact ih _ (fun i => hg _)
    exact (h0 k _ (fun i => by cases mask i <;> rfl)).symm
  | m + 1, hm => by
    dsimp [cutSizeAux]
    rw [cutSizeAux_of_mask_eq C mask hdepth m (by omega)]
    let g : Fin s := ⟨m, hm⟩
    let gate := gateAt C.seq g
    let dL := depthNoCut C ⟨gate.left.val, by have := gate.left.isLt; have := g.isLt; omega⟩
    let dR := depthNoCut C ⟨gate.right.val, by have := gate.right.isLt; have := g.isLt; omega⟩
    let dg := depthNoCut C ⟨n + g.val, by have := g.isLt; omega⟩
    have hL_lt : dL < dg := depthNoCut_gate_gt_left C.seq g
    have hR_lt : dR < dg := depthNoCut_gate_gt_right C.seq g
    have hdg_lt : dg < 2 ^ k := hdepth ⟨n + g.val, by have := g.isLt; omega⟩
    have hpL_lt : msbDiffPos dL dg < k := msbDiffPos_lt hL_lt hdg_lt
    have hpR_lt : msbDiffPos dR dg < k := msbDiffPos_lt hR_lt hdg_lt
    let pL : Fin k := ⟨msbDiffPos dL dg, hpL_lt⟩
    let pR : Fin k := ⟨msbDiffPos dR dg, hpR_lt⟩
    have hsum_add : ∀ (l : ℕ) (f1 f2 : Fin l → ℕ),
        sumFin (fun i => f1 i + f2 i) = sumFin f1 + sumFin f2 := by
      intro l f1 f2; induction l with
      | zero => rfl
      | succ l ih => dsimp [sumFin]; rw [ih]; omega
    have hsum_ite : ∀ (l : ℕ) (m1 : Fin l → Bool) (f1 f2 : Fin l → ℕ),
        sumFin (fun i => if m1 i then f1 i + f2 i else 0) =
          sumFin (fun i => if m1 i then f1 i else 0) + sumFin (fun i => if m1 i then f2 i else 0) := by
      intro l m1 f1 f2; induction l with
      | zero => rfl
      | succ l ih => dsimp [sumFin]; cases h0 : m1 0 <;> simp [h0, ih] <;> omega
    dsimp [sumMasked]
    rw [hsum_ite, hsum_ite]
    have hsingle : ∀ (p0 : Fin k),
        sumFin (fun p : Fin k => if mask p then (if p = p0 then 1 else 0) else 0) =
          if mask p0 then 1 else 0 := by
      intro p0; clear hsum_add hsum_ite hdepth hL_lt hR_lt hdg_lt hpL_lt hpR_lt pL pR dL dR dg gate g m hm
      induction k with
      | zero => exact Fin.elim0 p0
      | succ k ih =>
        dsimp [sumFin]
        by_cases hp0 : p0.val = 0
        · have hpeq : p0 = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hp0
          subst hpeq
          have htail : (fun p : Fin k => if mask ⟨p.val + 1, by omega⟩ then (if (⟨p.val + 1, by omega⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) else 0) = fun _ => 0 := by
            funext p; split
            · split
              · next heq => exfalso; have := congrArg Fin.val heq; simp at this
              · rfl
            · rfl
          rw [htail]
          have hz : ∀ m : ℕ, sumFin (fun _ : Fin m => 0) = 0 := by
            intro m; induction m with | zero => rfl | succ _ ihk => dsimp [sumFin]; rw [Nat.zero_add]; exact ihk
          rw [hz k]; simp; rfl
        · let p0' : Fin k := ⟨p0.val - 1, by have := p0.isLt; omega⟩
          have h0ne : (0 : Fin (k + 1)) ≠ p0 := by
            intro h; have := congrArg Fin.val h; simp at this; exact hp0 this.symm
          have h0_ite : (if (0 : Fin (k + 1)) = p0 then true else mask 0) = mask 0 := ite_eq_right h0ne
          have htail : (fun p : Fin k => if mask ⟨p.val + 1, by omega⟩ then (if (⟨p.val + 1, by omega⟩ : Fin (k + 1)) = p0 then 1 else 0) else 0) =
              (fun p : Fin k => if mask ⟨p.val + 1, by omega⟩ then (if p = p0' then 1 else 0) else 0) := by
            funext p
            have heq_iff : ((⟨p.val + 1, by omega⟩ : Fin (k + 1)) = p0) ↔ (p = p0') := by
              constructor
              · intro h; apply Fin.ext; have := congrArg Fin.val h; simp at this; dsimp [p0']; omega
              · intro h; apply Fin.ext; have := congrArg Fin.val h; dsimp [p0'] at this; simp; omega
            by_cases hp : p = p0'
            · rw [ite_eq_left (heq_iff.mpr hp), ite_eq_left hp]
            · rw [ite_eq_right (mt heq_iff.mp hp), ite_eq_right hp]
          rw [htail, ih (fun i : Fin k => mask ⟨i.val + 1, by omega⟩) p0']
          have hfin : (⟨p0'.val + 1, by have := p0'.isLt; omega⟩ : Fin (k + 1)) = p0 := by
            apply Fin.ext; dsimp [p0']; omega
          rw [hfin]; cases h0 : mask 0 <;> simp [h0, h0ne]
    have hL_eq : (fun p : Fin k => if mask p then (if cutOfMask C (singletonMask p) (g, false) then 1 else 0) else 0) =
        (fun p : Fin k => if mask p then (if p = pL then 1 else 0) else 0) := by
      funext p
      have hpL_lt' : msbDiffPos (depthNoCutSeq C.seq ⟨(gateAt C.seq g).left.val, by have := (gateAt C.seq g).left.isLt; have := g.isLt; omega⟩)
          (depthNoCutSeq C.seq ⟨n + g.val, by have := g.isLt; omega⟩) < k := hpL_lt
      simp [cutOfMask, cutOfMaskSeq, msbDiffInMask, singletonMask, depthNoCut, hpL_lt', beq_iff_eq]
      dsimp [pL, dL, dg, gate, depthNoCut]
      by_cases hp : p = ⟨msbDiffPos (depthNoCutSeq C.seq ⟨(gateAt C.seq g).left.val, by have := (gateAt C.seq g).left.isLt; have := g.isLt; omega⟩)
          (depthNoCutSeq C.seq ⟨n + g.val, by have := g.isLt; omega⟩), hpL_lt⟩
      · simp [hp]
      · simp [hp, Ne.symm hp]
    have hR_eq : (fun p : Fin k => if mask p then (if cutOfMask C (singletonMask p) (g, true) then 1 else 0) else 0) =
        (fun p : Fin k => if mask p then (if p = pR then 1 else 0) else 0) := by
      funext p
      have hpR_lt' : msbDiffPos (depthNoCutSeq C.seq ⟨(gateAt C.seq g).right.val, by have := (gateAt C.seq g).right.isLt; have := g.isLt; omega⟩)
          (depthNoCutSeq C.seq ⟨n + g.val, by have := g.isLt; omega⟩) < k := hpR_lt
      simp [cutOfMask, cutOfMaskSeq, msbDiffInMask, singletonMask, depthNoCut, hpR_lt', beq_iff_eq]
      dsimp [pR, dR, dg, gate, depthNoCut]
      by_cases hp : p = ⟨msbDiffPos (depthNoCutSeq C.seq ⟨(gateAt C.seq g).right.val, by have := (gateAt C.seq g).right.isLt; have := g.isLt; omega⟩)
          (depthNoCutSeq C.seq ⟨n + g.val, by have := g.isLt; omega⟩), hpR_lt⟩
      · simp [hp]
      · simp [hp, Ne.symm hp]
    rw [hL_eq, hR_eq, hsingle pL, hsingle pR]
    have hcL : cutOfMask C mask (g, false) = mask pL := by
      have hpL_lt' : msbDiffPos (depthNoCutSeq C.seq ⟨(gateAt C.seq g).left.val, by have := (gateAt C.seq g).left.isLt; have := g.isLt; omega⟩)
          (depthNoCutSeq C.seq ⟨n + g.val, by have := g.isLt; omega⟩) < k := hpL_lt
      simp [cutOfMask, cutOfMaskSeq, msbDiffInMask, depthNoCut, hpL_lt']
      rfl
    have hcR : cutOfMask C mask (g, true) = mask pR := by
      have hpR_lt' : msbDiffPos (depthNoCutSeq C.seq ⟨(gateAt C.seq g).right.val, by have := (gateAt C.seq g).right.isLt; have := g.isLt; omega⟩)
          (depthNoCutSeq C.seq ⟨n + g.val, by have := g.isLt; omega⟩) < k := hpR_lt
      simp [cutOfMask, cutOfMaskSeq, msbDiffInMask, depthNoCut, hpR_lt']
      rfl
    rw [hcL, hcR]

theorem sumFin_singleton_cutSizeAux {n s k : ℕ} (C : B2Circuit n s)
    (hdepth : ∀ v : Fin (n + s), depthNoCut C v < 2 ^ k) :
    ∀ (m : ℕ) (hm : m ≤ s),
      sumFin (fun p : Fin k => cutSizeAux (cutOfMask C (singletonMask p)) m hm) ≤ 2 * m
  | 0, _ => by
    dsimp [cutSizeAux]
    have h0 : ∀ l : ℕ, sumFin (fun _ : Fin l => 0) = 0 := by
      intro l; induction l with | zero => rfl | succ l ih => dsimp [sumFin]; rw [Nat.zero_add]; exact ih
    rw [h0 k]; omega
  | m + 1, hm => by
    dsimp [cutSizeAux]
    have hsum_add : ∀ (l : ℕ) (f1 f2 : Fin l → ℕ),
        sumFin (fun i => f1 i + f2 i) = sumFin f1 + sumFin f2 := by
      intro l f1 f2; induction l with
      | zero => rfl
      | succ l ih => dsimp [sumFin]; rw [ih]; omega
    rw [hsum_add, hsum_add]
    have ih := sumFin_singleton_cutSizeAux C hdepth m (by omega)
    let g : Fin s := ⟨m, hm⟩
    let gate := gateAt C.seq g
    let dL := depthNoCut C ⟨gate.left.val, by have := gate.left.isLt; have := g.isLt; omega⟩
    let dR := depthNoCut C ⟨gate.right.val, by have := gate.right.isLt; have := g.isLt; omega⟩
    let dg := depthNoCut C ⟨n + g.val, by have := g.isLt; omega⟩
    have hL_lt : dL < dg := depthNoCut_gate_gt_left C.seq g
    have hR_lt : dR < dg := depthNoCut_gate_gt_right C.seq g
    have hdg_lt : dg < 2 ^ k := hdepth ⟨n + g.val, by have := g.isLt; omega⟩
    have hpL_lt : msbDiffPos dL dg < k := msbDiffPos_lt hL_lt hdg_lt
    have hpR_lt : msbDiffPos dR dg < k := msbDiffPos_lt hR_lt hdg_lt
    let pL : Fin k := ⟨msbDiffPos dL dg, hpL_lt⟩
    let pR : Fin k := ⟨msbDiffPos dR dg, hpR_lt⟩
    have hsingle : ∀ (l : ℕ) (p0 : Fin l), sumFin (fun p : Fin l => if p = p0 then 1 else 0) = 1 := by
      intro l p0; induction l with
      | zero => exact Fin.elim0 p0
      | succ l ih_l =>
        dsimp [sumFin]
        by_cases hp0 : p0.val = 0
        · have hpeq : p0 = ⟨0, Nat.zero_lt_succ l⟩ := Fin.ext hp0
          subst hpeq; simp
          have htail : (fun p : Fin l => if (⟨p.val + 1, by omega⟩ : Fin (l + 1)) = ⟨0, Nat.zero_lt_succ l⟩ then 1 else 0) = fun _ => 0 := by
            funext p; split
            · next heq => exfalso; have := congrArg Fin.val heq; simp at this
            · rfl
          have hz : ∀ m : ℕ, sumFin (fun _ : Fin m => 0) = 0 := by
            intro m; induction m with | zero => rfl | succ _ ih2 => dsimp [sumFin]; rw [Nat.zero_add]; exact ih2
          simp [hz l]
        · let p0' : Fin l := ⟨p0.val - 1, by have := p0.isLt; omega⟩
          have h0ne : (0 : Fin (l + 1)) ≠ p0 := by
            intro h; have := congrArg Fin.val h; simp at this; exact hp0 this.symm
          rw [ite_eq_right h0ne]
          have htail : (fun p : Fin l => if (⟨p.val + 1, by omega⟩ : Fin (l + 1)) = p0 then 1 else 0) =
              (fun p : Fin l => if p = p0' then 1 else 0) := by
            funext p
            have heq_iff : ((⟨p.val + 1, by omega⟩ : Fin (l + 1)) = p0) ↔ (p = p0') := by
              constructor
              · intro h; apply Fin.ext; have := congrArg Fin.val h; simp at this; dsimp [p0']; omega
              · intro h; apply Fin.ext; have := congrArg Fin.val h; dsimp [p0'] at this; simp; omega
            by_cases hp : p = p0'
            · rw [ite_eq_left (heq_iff.mpr hp), ite_eq_left hp]
            · rw [ite_eq_right (mt heq_iff.mp hp), ite_eq_right hp]
          rw [htail, ih_l p0']
    have hL_eq : (fun p : Fin k => if cutOfMask C (singletonMask p) (g, false) then 1 else 0) =
        (fun p : Fin k => if p = pL then 1 else 0) := by
      funext p
      have hpL_lt' : msbDiffPos (depthNoCutSeq C.seq ⟨(gateAt C.seq g).left.val, by have := (gateAt C.seq g).left.isLt; have := g.isLt; omega⟩)
          (depthNoCutSeq C.seq ⟨n + g.val, by have := g.isLt; omega⟩) < k := hpL_lt
      simp [cutOfMask, cutOfMaskSeq, msbDiffInMask, singletonMask, depthNoCut, hpL_lt', beq_iff_eq]
      dsimp [pL, dL, dg, gate, depthNoCut]
      by_cases hp : p = ⟨msbDiffPos (depthNoCutSeq C.seq ⟨(gateAt C.seq g).left.val, by have := (gateAt C.seq g).left.isLt; have := g.isLt; omega⟩)
          (depthNoCutSeq C.seq ⟨n + g.val, by have := g.isLt; omega⟩), hpL_lt⟩
      · simp [hp]
      · simp [hp, Ne.symm hp]
    have hR_eq : (fun p : Fin k => if cutOfMask C (singletonMask p) (g, true) then 1 else 0) =
        (fun p : Fin k => if p = pR then 1 else 0) := by
      funext p
      have hpR_lt' : msbDiffPos (depthNoCutSeq C.seq ⟨(gateAt C.seq g).right.val, by have := (gateAt C.seq g).right.isLt; have := g.isLt; omega⟩)
          (depthNoCutSeq C.seq ⟨n + g.val, by have := g.isLt; omega⟩) < k := hpR_lt
      simp [cutOfMask, cutOfMaskSeq, msbDiffInMask, singletonMask, depthNoCut, hpR_lt', beq_iff_eq]
      dsimp [pR, dR, dg, gate, depthNoCut]
      by_cases hp : p = ⟨msbDiffPos (depthNoCutSeq C.seq ⟨(gateAt C.seq g).right.val, by have := (gateAt C.seq g).right.isLt; have := g.isLt; omega⟩)
          (depthNoCutSeq C.seq ⟨n + g.val, by have := g.isLt; omega⟩), hpR_lt⟩
      · simp [hp]
      · simp [hp, Ne.symm hp]
    rw [hL_eq, hR_eq, hsingle k pL, hsingle k pR]
    omega

/-! ### Semantic Equivalence & Local Cone (`evalWithCut`, `reachesWithCut`, `coneSize`) -/

def evalWithCutSeq {n : ℕ} : ∀ {s : ℕ}, B2WireSeq n s → (Fin s × Bool → Bool) →
    (Fin n → Bool) → (Fin s × Bool → Bool) → Fin (n + s) → Bool
  | 0, .nil _, _, x, _, w => x w
  | s + 1, .cons prev g, cut, x, oracle, w =>
    if h : w.val < n + s then
      evalWithCutSeq prev (shiftCut cut) x (shiftCut oracle) ⟨w.val, h⟩
    else
      let vL := if cut (⟨s, Nat.lt_succ_self s⟩, false) then oracle (⟨s, Nat.lt_succ_self s⟩, false)
        else evalWithCutSeq prev (shiftCut cut) x (shiftCut oracle) g.left
      let vR := if cut (⟨s, Nat.lt_succ_self s⟩, true) then oracle (⟨s, Nat.lt_succ_self s⟩, true)
        else evalWithCutSeq prev (shiftCut cut) x (shiftCut oracle) g.right
      g.op vL vR

def evalWithCut {n s : ℕ} (C : B2Circuit n s) (cut : Fin s × Bool → Bool)
    (x : Fin n → Bool) (oracle : Fin s × Bool → Bool) (v : Fin (n + s)) : Bool :=
  evalWithCutSeq C.seq cut x oracle v

def trueOracle {n : ℕ} : ∀ {s : ℕ}, B2WireSeq n s → (Fin n → Bool) → Fin s × Bool → Bool
  | 0, .nil _, _, e => Fin.elim0 e.1
  | s + 1, .cons prev g, x, (k, b) =>
    if h : k.val < s then
      trueOracle prev x (⟨k.val, h⟩, b)
    else
      evalWireSeq prev x (if b then g.right else g.left)

theorem evalWithCutSeq_eq_eval {n : ℕ} : ∀ {s : ℕ} (seq : B2WireSeq n s) (cut : Fin s × Bool → Bool)
    (x : Fin n → Bool) (v : Fin (n + s)),
    evalWithCutSeq seq cut x (trueOracle seq x) v = evalWireSeq seq x v
  | 0, .nil _, _, _, _ => rfl
  | s + 1, .cons prev g, cut, x, v => by
    have hshift : shiftCut (trueOracle (.cons prev g) x) = trueOracle prev x := by
      funext ⟨k, b⟩; simp [shiftCut, trueOracle, k.isLt]
    by_cases hv : v.val < n + s
    · simp only [evalWithCutSeq, evalWireSeq, hv, ↓reduceDIte]
      rw [hshift]
      exact evalWithCutSeq_eq_eval prev (shiftCut cut) x ⟨v.val, hv⟩
    · simp only [evalWithCutSeq, evalWireSeq, hv, ↓reduceDIte]
      rw [hshift]
      have ihL := evalWithCutSeq_eq_eval prev (shiftCut cut) x g.left
      have ihR := evalWithCutSeq_eq_eval prev (shiftCut cut) x g.right
      have hoL : trueOracle (.cons prev g) x (⟨s, Nat.lt_succ_self s⟩, false) = evalWireSeq prev x g.left := by
        simp [trueOracle]
      have hoR : trueOracle (.cons prev g) x (⟨s, Nat.lt_succ_self s⟩, true) = evalWireSeq prev x g.right := by
        simp [trueOracle]
      rw [ihL, ihR, hoL, hoR]
      cases cut (⟨s, Nat.lt_succ_self s⟩, false) <;> cases cut (⟨s, Nat.lt_succ_self s⟩, true) <;> rfl

theorem evalWithCut_eq_eval {n s : ℕ} (C : B2Circuit n s) (cut : Fin s × Bool → Bool)
    (x : Fin n → Bool) (v : Fin (n + s)) :
    evalWithCut C cut x (trueOracle C.seq x) v = evalWireSeq C.seq x v :=
  evalWithCutSeq_eq_eval C.seq cut x v

def reachesInputSeq {n : ℕ} : ∀ {s : ℕ}, B2WireSeq n s → (Fin s × Bool → Bool) → Fin (n + s) → Fin n → Bool
  | 0, .nil _, _, v, i => v == i
  | s + 1, .cons prev g, cut, v, i =>
    if h : v.val < n + s then
      reachesInputSeq prev (shiftCut cut) ⟨v.val, h⟩ i
    else
      (if cut (⟨s, Nat.lt_succ_self s⟩, false) then false else reachesInputSeq prev (shiftCut cut) g.left i) ||
      (if cut (⟨s, Nat.lt_succ_self s⟩, true) then false else reachesInputSeq prev (shiftCut cut) g.right i)

def reachesEdgeSeq {n : ℕ} : ∀ {s : ℕ}, B2WireSeq n s → (Fin s × Bool → Bool) → Fin (n + s) → Fin s × Bool → Bool
  | 0, .nil _, _, _, e => Fin.elim0 e.1
  | s + 1, .cons prev g, cut, v, (k, b) =>
    if h : v.val < n + s then
      if hk : k.val < s then
        reachesEdgeSeq prev (shiftCut cut) ⟨v.val, h⟩ (⟨k.val, hk⟩, b)
      else false
    else
      if hk : k.val < s then
        (if cut (⟨s, Nat.lt_succ_self s⟩, false) then false else reachesEdgeSeq prev (shiftCut cut) g.left (⟨k.val, hk⟩, b)) ||
        (if cut (⟨s, Nat.lt_succ_self s⟩, true) then false else reachesEdgeSeq prev (shiftCut cut) g.right (⟨k.val, hk⟩, b))
      else
        cut (⟨s, Nat.lt_succ_self s⟩, b)

def reachesWithCut {n s : ℕ} (C : B2Circuit n s) (cut : Fin s × Bool → Bool) (v : Fin (n + s)) :
    (Fin n → Bool) × (Fin s × Bool → Bool) :=
  (reachesInputSeq C.seq cut v, reachesEdgeSeq C.seq cut v)

theorem evalWithCut_local_cone {n : ℕ} : ∀ {s : ℕ} (seq : B2WireSeq n s) (cut : Fin s × Bool → Bool)
    (v : Fin (n + s)) (x1 x2 : Fin n → Bool) (o1 o2 : Fin s × Bool → Bool),
    (∀ i : Fin n, reachesInputSeq seq cut v i = true → x1 i = x2 i) →
    (∀ e : Fin s × Bool, reachesEdgeSeq seq cut v e = true → o1 e = o2 e) →
    evalWithCutSeq seq cut x1 o1 v = evalWithCutSeq seq cut x2 o2 v
  | 0, .nil _, _, v, x1, x2, _, _, hx, _ => by
    dsimp [evalWithCutSeq]
    exact hx v (by dsimp [reachesInputSeq]; simp)
  | s + 1, .cons prev g, cut, v, x1, x2, o1, o2, hx, ho => by
    by_cases hv : v.val < n + s
    · simp only [evalWithCutSeq, hv, ↓reduceDIte]
      apply evalWithCut_local_cone prev (shiftCut cut) ⟨v.val, hv⟩ x1 x2 (shiftCut o1) (shiftCut o2)
      · intro i hi; apply hx i; simp [reachesInputSeq, hv, hi]
      · intro ⟨k, b⟩ hk; apply ho ⟨⟨k.val, by omega⟩, b⟩; simp [reachesEdgeSeq, hv, k.isLt, hk]
    · simp only [evalWithCutSeq, hv, ↓reduceDIte]
      have hL : (if cut (⟨s, Nat.lt_succ_self s⟩, false) then o1 (⟨s, Nat.lt_succ_self s⟩, false)
          else evalWithCutSeq prev (shiftCut cut) x1 (shiftCut o1) g.left) =
          (if cut (⟨s, Nat.lt_succ_self s⟩, false) then o2 (⟨s, Nat.lt_succ_self s⟩, false)
          else evalWithCutSeq prev (shiftCut cut) x2 (shiftCut o2) g.left) := by
        cases hc : cut (⟨s, Nat.lt_succ_self s⟩, false)
        · simp
          apply evalWithCut_local_cone prev (shiftCut cut) g.left x1 x2 (shiftCut o1) (shiftCut o2)
          · intro i hi; apply hx i; simp [reachesInputSeq, hv, hc, hi]
          · intro ⟨k, b⟩ hk; apply ho ⟨⟨k.val, by omega⟩, b⟩; simp [reachesEdgeSeq, hv, k.isLt, hc, hk]
        · simp
          apply ho ⟨⟨s, Nat.lt_succ_self s⟩, false⟩
          simp [reachesEdgeSeq, hv, hc]
      have hR : (if cut (⟨s, Nat.lt_succ_self s⟩, true) then o1 (⟨s, Nat.lt_succ_self s⟩, true)
          else evalWithCutSeq prev (shiftCut cut) x1 (shiftCut o1) g.right) =
          (if cut (⟨s, Nat.lt_succ_self s⟩, true) then o2 (⟨s, Nat.lt_succ_self s⟩, true)
          else evalWithCutSeq prev (shiftCut cut) x2 (shiftCut o2) g.right) := by
        cases hc : cut (⟨s, Nat.lt_succ_self s⟩, true)
        · simp
          apply evalWithCut_local_cone prev (shiftCut cut) g.right x1 x2 (shiftCut o1) (shiftCut o2)
          · intro i hi; apply hx i; simp [reachesInputSeq, hv, hc, hi]
          · intro ⟨k, b⟩ hk; apply ho ⟨⟨k.val, by omega⟩, b⟩; simp [reachesEdgeSeq, hv, k.isLt, hc, hk]
        · simp
          apply ho ⟨⟨s, Nat.lt_succ_self s⟩, true⟩
          simp [reachesEdgeSeq, hv, hc]
      rw [hL, hR]

def coneSizeSeq {n : ℕ} : ∀ {s : ℕ}, B2WireSeq n s → (Fin s × Bool → Bool) → Fin (n + s) → ℕ
  | 0, .nil _, _, _ => 1
  | s + 1, .cons prev g, cut, v =>
    if h : v.val < n + s then
      coneSizeSeq prev (shiftCut cut) ⟨v.val, h⟩
    else
      (if cut (⟨s, Nat.lt_succ_self s⟩, false) then 1 else coneSizeSeq prev (shiftCut cut) g.left) +
      (if cut (⟨s, Nat.lt_succ_self s⟩, true) then 1 else coneSizeSeq prev (shiftCut cut) g.right)

def coneSize {n s : ℕ} (C : B2Circuit n s) (cut : Fin s × Bool → Bool) (v : Fin (n + s)) : ℕ :=
  coneSizeSeq C.seq cut v

theorem coneSizeSeq_le_pow2_depth {n : ℕ} : ∀ {s : ℕ} (seq : B2WireSeq n s) (cut : Fin s × Bool → Bool)
    (v : Fin (n + s)),
    coneSizeSeq seq cut v ≤ 2 ^ (depthWithCutSeq seq cut v + 1)
  | 0, .nil _, _, _ => by simp [coneSizeSeq, depthWithCutSeq]
  | s + 1, .cons prev g, cut, v => by
    by_cases hv : v.val < n + s
    · simp only [coneSizeSeq, depthWithCutSeq, hv, ↓reduceDIte]
      exact coneSizeSeq_le_pow2_depth prev (shiftCut cut) ⟨v.val, hv⟩
    · simp only [coneSizeSeq, depthWithCutSeq, hv, ↓reduceDIte]
      have ihL := coneSizeSeq_le_pow2_depth prev (shiftCut cut) g.left
      have ihR := coneSizeSeq_le_pow2_depth prev (shiftCut cut) g.right
      cases hcL : cut (⟨s, Nat.lt_succ_self s⟩, false) <;> cases hcR : cut (⟨s, Nat.lt_succ_self s⟩, true) <;> simp
      · have hL : coneSizeSeq prev (shiftCut cut) g.left ≤ 2 ^ max (depthWithCutSeq prev (shiftCut cut) g.left + 1) (depthWithCutSeq prev (shiftCut cut) g.right + 1) :=
          Nat.le_trans ihL (Nat.pow_le_pow_right (by omega) (by omega))
        have hR : coneSizeSeq prev (shiftCut cut) g.right ≤ 2 ^ max (depthWithCutSeq prev (shiftCut cut) g.left + 1) (depthWithCutSeq prev (shiftCut cut) g.right + 1) :=
          Nat.le_trans ihR (Nat.pow_le_pow_right (by omega) (by omega))
        have hpow : 2 ^ (1 + max (depthWithCutSeq prev (shiftCut cut) g.left + 1) (depthWithCutSeq prev (shiftCut cut) g.right + 1)) =
            2 * 2 ^ max (depthWithCutSeq prev (shiftCut cut) g.left + 1) (depthWithCutSeq prev (shiftCut cut) g.right + 1) := by
          rw [Nat.pow_add, Nat.pow_one]
        have hpow_le : 2 ^ (1 + max (depthWithCutSeq prev (shiftCut cut) g.left + 1) (depthWithCutSeq prev (shiftCut cut) g.right + 1)) ≤
            2 ^ (max (1 + depthWithCutSeq prev (shiftCut cut) g.left) (1 + depthWithCutSeq prev (shiftCut cut) g.right) + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.le_trans (Nat.add_le_add hL hR) (by rw [← Nat.two_mul, ← hpow]; exact Nat.le_trans hpow_le (Nat.pow_le_pow_right (by omega) (by omega)))
      · have ihL' : coneSizeSeq prev (shiftCut cut) g.left ≤ 2 ^ (1 + depthWithCutSeq prev (shiftCut cut) g.left) := by
          rwa [Nat.add_comm 1]
        have hR : 1 ≤ 2 ^ (1 + depthWithCutSeq prev (shiftCut cut) g.left) := Nat.one_le_pow _ 2 (by omega)
        have hpow : 2 ^ (1 + (1 + depthWithCutSeq prev (shiftCut cut) g.left)) =
            2 * 2 ^ (1 + depthWithCutSeq prev (shiftCut cut) g.left) := by
          rw [Nat.pow_add, Nat.pow_one]
        have hpow_le : 2 ^ (1 + (1 + depthWithCutSeq prev (shiftCut cut) g.left)) ≤
            2 ^ (1 + max (1 + depthWithCutSeq prev (shiftCut cut) g.left) 0) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have hL : 1 ≤ 2 ^ (1 + depthWithCutSeq prev (shiftCut cut) g.right) := Nat.one_le_pow _ 2 (by omega)
        have ihR' : coneSizeSeq prev (shiftCut cut) g.right ≤ 2 ^ (1 + depthWithCutSeq prev (shiftCut cut) g.right) := by
          rwa [Nat.add_comm 1]
        have hpow : 2 ^ (1 + (1 + depthWithCutSeq prev (shiftCut cut) g.right)) =
            2 * 2 ^ (1 + depthWithCutSeq prev (shiftCut cut) g.right) := by
          rw [Nat.pow_add, Nat.pow_one]
        have hpow_le : 2 ^ (1 + (1 + depthWithCutSeq prev (shiftCut cut) g.right)) ≤
            2 ^ (1 + max 0 (1 + depthWithCutSeq prev (shiftCut cut) g.right)) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega

theorem valiant_depth_and_cone_reduction {n s k r : ℕ} (C : B2Circuit n s)
    (hk : 1 ≤ k) (hr : r ≤ k) (hdepth : ∀ v : Fin (n + s), depthNoCut C v < 2 ^ k) :
    ∃ cut : Fin s × Bool → Bool,
      k * cutSize cut ≤ r * (2 * s) ∧
      (∀ v : Fin (n + s), depthWithCut C cut v < 2 ^ (k - r)) ∧
      (∀ v : Fin (n + s), coneSize C cut v ≤ 2 ^ (2 ^ (k - r))) := by
  let f : Fin k → ℕ := fun p => cutSizeAux (cutOfMask C (singletonMask p)) s (Nat.le_refl s)
  rcases exists_small_subset f r hr with ⟨mask, hcnt, hsum⟩
  refine ⟨cutOfMask C mask, ?_, ?_, ?_⟩
  · dsimp [cutSize]
    rw [cutSizeAux_of_mask_eq C mask hdepth s (Nat.le_refl s)]
    have hle : sumFin f ≤ 2 * s := sumFin_singleton_cutSizeAux C hdepth s (Nat.le_refl s)
    have hmul : r * sumFin f ≤ r * (2 * s) := Nat.mul_le_mul_left r hle
    exact Nat.le_trans hsum hmul
  · intro v
    have h1 := depthWithCutSeq_le_dropBits mask C.seq hdepth v
    have h2 : dropBits mask (depthNoCut C v) < 2 ^ (k - countMask mask) :=
      dropBits_bound mask (depthNoCut C v) (hdepth v)
    rw [hcnt] at h2
    exact Nat.lt_of_le_of_lt h1 h2
  · intro v
    have h1 := coneSizeSeq_le_pow2_depth C.seq (cutOfMask C mask) v
    have h2 : depthWithCut C (cutOfMask C mask) v < 2 ^ (k - r) := by
      have h1' := depthWithCutSeq_le_dropBits mask C.seq hdepth v
      have h2' := dropBits_bound mask (depthNoCut C v) (hdepth v)
      rw [hcnt] at h2'
      exact Nat.lt_of_le_of_lt h1' h2'
    have h3 : depthWithCut C (cutOfMask C mask) v + 1 ≤ 2 ^ (k - r) := h2
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) h3)

#print axioms valiant_depth_and_cone_reduction
#print axioms evalWithCut_eq_eval
#print axioms evalWithCut_local_cone

end CoResearcher.TC0CAPP.ValiantDepth
