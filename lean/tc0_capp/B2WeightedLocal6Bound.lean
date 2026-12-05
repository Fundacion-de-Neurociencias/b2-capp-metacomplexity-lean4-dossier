import tc0_capp.B2WeightedLocal6Case

/-!
# Unconditional 6-Case Weighted Local Leaf Bound via Affine Substitution (Audit-Cycle)

Discharges `WeightedLocal6CaseBound` unconditionally (`CONCRETE_DOMAIN_GROUNDED`, `cond = []`):
- Handles `F.out = .const b` and `F.out = .var v` in `leaves = 1` (`baseOutCount`).
- Implements `substAffineWFlat F vx vy c` (`vx <- vy XOR c`) preserving `WFlatWF`, `WFlatRefsLt`,
  exact `#SAT` partitioning, `isAndType` of all gates, and strictly reducing `F.vars.length` by `1`.
- Implements `drainRule3` (explicit Rule-3 const/unary gate elimination up to `k` steps) to
  guarantee `(18, 26)` drops in Case 1 (`AND`-type `g0`), `(20, 20)` / `(19, 27)` drops in
  Case 2 (`XOR`-type `g0` with affine substitution), and `leaves = 1` on output collapse.
-/

namespace B2Weighted6Bound

open CoResearcher.TC0CAPP
open B2CAPP
open B2Hybrid205
open B2Weighted
open B2Weighted6Case

/-! ### 1. Arithmetic Helper Gates (All `Init`-only, 0 `native_decide`) -/

theorem arith_leaf_one_forcing :
    2 * 28 ^ 18 * 29 ^ 2 + 28 ^ 20 ≤ 2 * 29 ^ 20 := by decide

theorem combine_branch_bound (μ μ0 μ1 L0 L1 d0 d1 : Nat)
    (hstep : 28 ^ d0 * 29 ^ d1 + 28 ^ d1 * 29 ^ d0 ≤ 29 ^ (d0 + d1))
    (hd0 : μ0 + d0 ≤ μ) (hd1 : μ1 + d1 ≤ μ)
    (hb0 : 28 ^ μ0 * L0 ≤ 2 * 29 ^ μ0)
    (hb1 : 28 ^ μ1 * L1 ≤ 2 * 29 ^ μ1) :
    28 ^ μ * (L0 + L1) ≤ 2 * 29 ^ μ := by
  have hmono : ∀ (a b L : Nat), a ≤ b → 28 ^ a * L ≤ 2 * 29 ^ a →
      28 ^ b * L ≤ 2 * 29 ^ b := by
    intro a b L hab ha
    have hd : b = a + (b - a) := by omega
    rw [hd, Nat.pow_add, Nat.pow_add, Nat.mul_comm (28 ^ a), Nat.mul_assoc]
    calc
      28 ^ (b - a) * (28 ^ a * L) ≤ 28 ^ (b - a) * (2 * 29 ^ a) := Nat.mul_le_mul_left _ ha
      _ = 2 * (28 ^ (b - a) * 29 ^ a) := by rw [Nat.mul_left_comm]
      _ ≤ 2 * (29 ^ (b - a) * 29 ^ a) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = 2 * (29 ^ a * 29 ^ (b - a)) := by rw [Nat.mul_comm (29 ^ (b - a))]
  have h0' : 28 ^ (μ - d0) * L0 ≤ 2 * 29 ^ (μ - d0) := hmono μ0 (μ - d0) L0 (by omega) hb0
  have h1' : 28 ^ (μ - d1) * L1 ≤ 2 * 29 ^ (μ - d1) := hmono μ1 (μ - d1) L1 (by omega) hb1
  have h0_scaled : 28 ^ μ * L0 ≤ 2 * (28 ^ d0 * 29 ^ (μ - d0)) := by
    calc
      28 ^ μ * L0 = 28 ^ d0 * (28 ^ (μ - d0) * L0) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      _ ≤ 28 ^ d0 * (2 * 29 ^ (μ - d0)) := Nat.mul_le_mul_left _ h0'
      _ = 2 * (28 ^ d0 * 29 ^ (μ - d0)) := by ac_rfl
  have h1_scaled : 28 ^ μ * L1 ≤ 2 * (28 ^ d1 * 29 ^ (μ - d1)) := by
    calc
      28 ^ μ * L1 = 28 ^ d1 * (28 ^ (μ - d1) * L1) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      _ ≤ 28 ^ d1 * (2 * 29 ^ (μ - d1)) := Nat.mul_le_mul_left _ h1'
      _ = 2 * (28 ^ d1 * 29 ^ (μ - d1)) := by ac_rfl
  have hsum : 28 ^ μ * (L0 + L1) ≤ 2 * (28 ^ d0 * 29 ^ (μ - d0) + 28 ^ d1 * 29 ^ (μ - d1)) := by
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add h0_scaled h1_scaled
  have hclear : 29 ^ (d0 + d1) * (28 ^ d0 * 29 ^ (μ - d0) + 28 ^ d1 * 29 ^ (μ - d1)) ≤
      29 ^ (d0 + d1) * 29 ^ μ := by
    have hp0 : 29 ^ (d0 + d1) * (28 ^ d0 * 29 ^ (μ - d0)) = (28 ^ d0 * 29 ^ d1) * 29 ^ μ := by
      calc
        29 ^ (d0 + d1) * (28 ^ d0 * 29 ^ (μ - d0))
          = (29 ^ d0 * 29 ^ d1) * (28 ^ d0 * 29 ^ (μ - d0)) := by rw [Nat.pow_add]
        _ = (28 ^ d0 * 29 ^ d1) * (29 ^ d0 * 29 ^ (μ - d0)) := by ac_rfl
        _ = (28 ^ d0 * 29 ^ d1) * 29 ^ μ := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hp1 : 29 ^ (d0 + d1) * (28 ^ d1 * 29 ^ (μ - d1)) = (28 ^ d1 * 29 ^ d0) * 29 ^ μ := by
      calc
        29 ^ (d0 + d1) * (28 ^ d1 * 29 ^ (μ - d1))
          = (29 ^ d0 * 29 ^ d1) * (28 ^ d1 * 29 ^ (μ - d1)) := by rw [Nat.pow_add]
        _ = (28 ^ d1 * 29 ^ d0) * (29 ^ d1 * 29 ^ (μ - d1)) := by ac_rfl
        _ = (28 ^ d1 * 29 ^ d0) * 29 ^ μ := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    rw [Nat.mul_add, hp0, hp1, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hstep
  have hclear' : 28 ^ d0 * 29 ^ (μ - d0) + 28 ^ d1 * 29 ^ (μ - d1) ≤ 29 ^ μ :=
    Nat.le_of_mul_le_mul_left hclear (Nat.pow_pos (by decide))
  exact Nat.le_trans hsum (Nat.mul_le_mul_left 2 hclear')

theorem combine_branch_leaf_one (μ μ0 L0 : Nat)
    (hmu : 20 ≤ μ) (hd0 : μ0 + 18 ≤ μ)
    (hb0 : 28 ^ μ0 * L0 ≤ 2 * 29 ^ μ0) :
    28 ^ μ * (L0 + 1) ≤ 2 * 29 ^ μ := by
  have hmono : 28 ^ (μ - 18) * L0 ≤ 2 * 29 ^ (μ - 18) := by
    have hd : μ - 18 = μ0 + (μ - 18 - μ0) := by omega
    rw [hd, Nat.pow_add, Nat.pow_add, Nat.mul_comm (28 ^ μ0), Nat.mul_assoc]
    calc
      28 ^ (μ - 18 - μ0) * (28 ^ μ0 * L0) ≤ 28 ^ (μ - 18 - μ0) * (2 * 29 ^ μ0) :=
        Nat.mul_le_mul_left _ hb0
      _ = 2 * (28 ^ (μ - 18 - μ0) * 29 ^ μ0) := by ac_rfl
      _ ≤ 2 * (29 ^ (μ - 18 - μ0) * 29 ^ μ0) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = 2 * (29 ^ μ0 * 29 ^ (μ - 18 - μ0)) := by ac_rfl
  have h0 : 28 ^ μ * L0 ≤ (2 * 28 ^ 18 * 29 ^ 2) * 29 ^ (μ - 20) := by
    have hpow : 29 ^ (μ - 18) = 29 ^ 2 * 29 ^ (μ - 20) := by
      rw [← Nat.pow_add]; exact congrArg (29 ^ ·) (by omega)
    calc
      28 ^ μ * L0 = 28 ^ 18 * (28 ^ (μ - 18) * L0) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      _ ≤ 28 ^ 18 * (2 * 29 ^ (μ - 18)) := Nat.mul_le_mul_left _ hmono
      _ = 28 ^ 18 * (2 * (29 ^ 2 * 29 ^ (μ - 20))) := by rw [hpow]
      _ = (2 * 28 ^ 18 * 29 ^ 2) * 29 ^ (μ - 20) := by ac_rfl
  have h1 : 28 ^ μ * 1 ≤ 28 ^ 20 * 29 ^ (μ - 20) := by
    calc
      28 ^ μ * 1 = 28 ^ 20 * 28 ^ (μ - 20) := by
        rw [Nat.mul_one, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      _ ≤ 28 ^ 20 * 29 ^ (μ - 20) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hsum : 28 ^ μ * (L0 + 1) ≤ (2 * 28 ^ 18 * 29 ^ 2 + 28 ^ 20) * 29 ^ (μ - 20) := by
    rw [Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add h0 h1
  calc
    28 ^ μ * (L0 + 1) ≤ (2 * 28 ^ 18 * 29 ^ 2 + 28 ^ 20) * 29 ^ (μ - 20) := hsum
    _ ≤ (2 * 29 ^ 20) * 29 ^ (μ - 20) := Nat.mul_le_mul_right _ arith_leaf_one_forcing
    _ = 2 * 29 ^ μ := by
        have hs : 20 + (μ - 20) = μ := by omega
        rw [Nat.mul_assoc, ← Nat.pow_add, hs]

/-! ### 2. Base-Case Fast Exit (`F.out = .const b` or `F.out = .var v`, `leaves = 1`) -/

def prodWeights : List (Nat × Nat × Nat) → Nat
  | [] => 1
  | (_, w0, w1) :: vs => (w0 + w1) * prodWeights vs

theorem wSumVars_const (vars : List (Nat × Nat × Nat)) (env : Nat → Bool) (c : Nat) :
    wSumVars vars env (fun _ => c) = prodWeights vars * c := by
  induction vars generalizing env with
  | nil => simp [wSumVars, prodWeights]
  | cons p vs ih =>
    rcases p with ⟨v, w0, w1⟩
    dsimp [wSumVars, prodWeights]
    rw [ih, ih, ← Nat.add_mul, Nat.mul_assoc]

theorem wSumVars_var_indicator (vars : List (Nat × Nat × Nat)) (env : Nat → Bool)
    (v : Nat) (flip : Bool)
    (hnd : (vars.map Prod.fst).Nodup) :
    wSumVars vars env (fun e => if xor (e v) flip then 1 else 0) =
      match vars.find? (fun p => p.1 == v) with
      | some (_, w0, w1) =>
        (if flip then w0 else w1) * prodWeights (vars.filter (fun p => p.1 != v))
      | none =>
        (if xor (env v) flip then 1 else 0) * prodWeights vars := by
  induction vars generalizing env with
  | nil => simp [wSumVars, prodWeights]
  | cons p vs ih =>
    rcases p with ⟨u, w0, w1⟩
    rcases List.nodup_cons.mp hnd with ⟨hu_not, hnd_vs⟩
    dsimp [wSumVars, List.find?]
    by_cases huv : u == v
    · have hueq : u = v := beq_iff_eq.mp huv
      subst hueq
      simp only [beq_self_eq_true, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hv_not_vs : u ∉ vs.map Prod.fst := hu_not
      have hfind_none : vs.find? (fun p => p.1 == u) = none := by
        cases hf : vs.find? (fun p => p.1 == u) with
        | none => rfl
        | some q =>
          exfalso
          have hmem := List.mem_of_find?_eq_some hf
          have hqb := List.find?_some (p := fun p : Nat × Nat × Nat => p.1 == u) hf
          have hq : q.1 = u := beq_iff_eq.mp hqb
          exact hv_not_vs (hq ▸ List.mem_map_of_mem hmem)
      rw [ih _ hnd_vs, ih _ hnd_vs, hfind_none]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [filter_ne_eq_self u vs hv_not_vs]
      cases flip <;> simp [Nat.mul_comm]
    · have hne : u ≠ v := fun h => huv (beq_iff_eq.mpr h)
      have hbne : (u != v) = true := bne_iff_ne.mpr hne
      simp only [huv, List.filter_cons, hbne, ↓reduceIte]
      rw [ih _ hnd_vs, ih _ hnd_vs]
      have hvu : (v == u) = false := beq_false_of_ne (Ne.symm hne)
      simp only [hvu, Bool.false_eq_true, ↓reduceIte]
      cases hfind : vs.find? (fun p => p.1 == v) with
      | none =>
        dsimp [prodWeights]
        rw [← Nat.add_mul, Nat.mul_left_comm (w0 + w1)]
      | some q =>
        rcases q with ⟨qv, qw0, qw1⟩
        dsimp [prodWeights]
        rw [← Nat.add_mul, Nat.mul_left_comm (w0 + w1)]

def baseOutCount (F : WFlatDAG) : Option CountResult :=
  match F.out with
  | .const b =>
    some ⟨if xor b F.outFlip then prodWeights F.vars else 0, 1⟩
  | .var v =>
    match F.vars.find? (fun p => p.1 == v) with
    | some (_, w0, w1) =>
      some ⟨(if F.outFlip then w0 else w1) * prodWeights (F.vars.filter (fun p => p.1 != v)), 1⟩
    | none =>
      some ⟨if F.outFlip then prodWeights F.vars else 0, 1⟩
  | .gate _ => none

theorem baseOutCount_sound (F : WFlatDAG) (res : CountResult)
    (hb : baseOutCount F = some res) (hwf : WFlatWF F) :
    res.count = wFlatSatCount F ∧ res.leaves = 1 := by
  dsimp [baseOutCount] at hb
  cases hout : F.out with
  | const b =>
    rw [hout] at hb; dsimp only at hb; cases hb
    refine ⟨?_, rfl⟩
    have hsat : wFlatSatCount F = wSumVars F.vars (fun _ => false) (fun _ => if xor b F.outFlip then 1 else 0) := by
      dsimp [wFlatSatCount]
      apply wSumVars_congr; intro e
      simp [evalWFlat, hout, evalWireRef]
    rw [hsat, wSumVars_const]
    cases xor b F.outFlip <;> simp
  | var v =>
    rw [hout] at hb; dsimp only at hb
    have hsum := wSumVars_var_indicator F.vars (fun _ => false) v F.outFlip hwf.vars_nodup
    have hsat : wFlatSatCount F = wSumVars F.vars (fun _ => false) (fun e => if xor (e v) F.outFlip then 1 else 0) := by
      dsimp [wFlatSatCount]
      apply wSumVars_congr; intro e
      simp [evalWFlat, hout, evalWireRef]
    rw [hsat, hsum]
    cases hfind : F.vars.find? (fun p => p.1 == v) with
    | some q =>
      rcases q with ⟨qv, qw0, qw1⟩
      rw [hfind] at hb; dsimp only at hb; cases hb
      exact ⟨rfl, rfl⟩
    | none =>
      rw [hfind] at hb; dsimp only at hb; cases hb
      refine ⟨?_, rfl⟩
      cases F.outFlip <;> simp
  | gate _ =>
    rw [hout] at hb; cases hb

/-! ### 3. `substAffineWFlat` (`vx <- vy XOR c`, Preserving Exactness, WF, and `isAndType`) -/

def substAffineRef (vx vy : Nat) : WireRef → WireRef
  | .const b => .const b
  | .var u => if u == vx then .var vy else .var u
  | .gate g => .gate g

def substAffineGate (vx vy : Nat) (c : Bool) (g : FlatGate) : FlatGate :=
  let fl := match g.left with | .var u => u == vx && c | _ => false
  let fr := match g.right with | .var u => u == vx && c | _ => false
  ⟨g.gid, fun a b => g.op (xor a fl) (xor b fr),
    substAffineRef vx vy g.left, substAffineRef vx vy g.right⟩

theorem isAndType_flip_inputs (op : Bool → Bool → Bool) (fl fr : Bool) :
    isAndType (fun a b => op (xor a fl) (xor b fr)) = isAndType op := by
  cases fl <;> cases fr <;> dsimp [isAndType] <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false] <;>
    cases op false false <;> cases op false true <;> cases op true false <;> cases op true true <;> rfl

theorem isAndType_substAffineGate (vx vy : Nat) (c : Bool) (g : FlatGate) :
    isAndType (substAffineGate vx vy c g).op = isAndType g.op :=
  isAndType_flip_inputs g.op _ _

def updateAffineWeights (vx vy wx0 wx1 : Nat) (c : Bool) :
    List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | (u, u0, u1) :: vs =>
    if u == vx then updateAffineWeights vx vy wx0 wx1 c vs
    else if u == vy then
      (u, u0 * (if c then wx1 else wx0), u1 * (if c then wx0 else wx1)) ::
        updateAffineWeights vx vy wx0 wx1 c vs
    else (u, u0, u1) :: updateAffineWeights vx vy wx0 wx1 c vs

def substAffineWFlat (F : WFlatDAG) (vx vy wx0 wx1 : Nat) (c : Bool) : WFlatDAG :=
  let outFlip' := match F.out with | .var u => if u == vx && c then !F.outFlip else F.outFlip | _ => F.outFlip
  ⟨updateAffineWeights vx vy wx0 wx1 c F.vars,
    F.gates.map (substAffineGate vx vy c),
    substAffineRef vx vy F.out,
    outFlip',
    F.nextId⟩

theorem evalWireRef_substAffine (env : Nat → Bool) (gval : Nat → Bool)
    (vx vy : Nat) (c : Bool) (r : WireRef) :
    xor (evalWireRef env gval (substAffineRef vx vy r))
        (match r with | .var u => u == vx && c | _ => false) =
      evalWireRef (fun k => if k == vx then xor (env vy) c else env k) gval r := by
  cases r with
  | const b => simp [substAffineRef, evalWireRef]
  | gate g => simp [substAffineRef, evalWireRef]
  | var u =>
    dsimp [substAffineRef, evalWireRef]
    cases hu : (u == vx) <;> cases c <;> simp

theorem evalFlatGates_substAffine (env : Nat → Bool) (vx vy : Nat) (c : Bool) :
    ∀ (gs : List FlatGate) (gval : Nat → Bool),
      evalFlatGates env (gs.map (substAffineGate vx vy c)) gval =
        evalFlatGates (fun k => if k == vx then xor (env vy) c else env k) gs gval
  | [], _ => rfl
  | g :: gs, gval => by
    dsimp [List.map, evalFlatGates, substAffineGate]
    rw [evalWireRef_substAffine, evalWireRef_substAffine]
    exact evalFlatGates_substAffine env vx vy c gs _

theorem evalWFlat_substAffine (F : WFlatDAG) (env : Nat → Bool)
    (vx vy wx0 wx1 : Nat) (c : Bool) :
    evalWFlat (substAffineWFlat F vx vy wx0 wx1 c) env =
      evalWFlat F (fun k => if k == vx then xor (env vy) c else env k) := by
  dsimp [evalWFlat, substAffineWFlat]
  rw [evalFlatGates_substAffine]
  cases hout : F.out with
  | const b => simp [substAffineRef, evalWireRef]
  | gate g => simp [substAffineRef, evalWireRef]
  | var u =>
    dsimp [substAffineRef, evalWireRef]
    cases hu : (u == vx) <;> cases c <;> cases F.outFlip <;> simp

/-! ### 4. `drainRule3`: Explicit Multi-Step Rule-3 Const/Unary Elimination -/

def drainRule3 : Nat → WFlatDAG → WFlatDAG
  | 0, F => F
  | k + 1, F =>
    match findConstUnaryGateAux [] F.gates with
    | some (gsPre, g, gsPost, rep, flip) =>
      drainRule3 k (replaceGateWFlat F gsPre g gsPost rep flip)
    | none => F

theorem drainRule3_sound :
    ∀ (k : Nat) (F : WFlatDAG),
      WFlatWF F → WFlatRefsLt F →
      let F' := drainRule3 k F
      WFlatWF F' ∧ WFlatRefsLt F' ∧ wFlatSatCount F = wFlatSatCount F' ∧ wFlatMu F' ≤ wFlatMu F
  | 0, F, hwf, hflt => ⟨hwf, hflt, rfl, Nat.le_refl _⟩
  | k + 1, F, hwf, hflt => by
    dsimp [drainRule3]
    cases h3 : findConstUnaryGateAux [] F.gates with
    | none => exact ⟨hwf, hflt, rfl, Nat.le_refl _⟩
    | some r =>
      rcases r with ⟨gsPre, g, gsPost, rep, flip⟩
      have hs := findConstUnaryGateAux_spec [] F.gates gsPre gsPost g rep flip h3
      dsimp at hs
      have hr3 := rule3_sound F gsPre g gsPost rep flip hs.1 hs.2 hwf
      have hflt' : WFlatRefsLt (replaceGateWFlat F gsPre g gsPost rep flip) := by
        apply replaceGateWFlat_refsLt F gsPre g gsPost rep flip F.nextId hs.1 (Nat.le_refl _) _ hflt
        intro u hu
        have hcu := simplifyGateConstUnary_sound g rep flip hs.2
        rcases hcu.2 with ⟨b, rfl⟩ | rfl | rfl
        · rfl
        · have hg_mem : g ∈ F.gates := by rw [hs.1]; exact List.mem_append_right _ List.mem_cons_self
          have hg_no := (hflt u hu).2 g hg_mem
          dsimp [gateUsesVar] at hg_no
          cases h : wireRefUsesVar u g.left <;> simp_all
        · have hg_mem : g ∈ F.gates := by rw [hs.1]; exact List.mem_append_right _ List.mem_cons_self
          have hg_no := (hflt u hu).2 g hg_mem
          dsimp [gateUsesVar] at hg_no
          cases h : wireRefUsesVar u g.right <;> simp_all
      have ih := drainRule3_sound k (replaceGateWFlat F gsPre g gsPost rep flip) hr3.1 hflt'
      dsimp only
      refine ⟨ih.1, ih.2.1, ?_, ?_⟩
      · rw [hr3.2.1, ih.2.2.1]
      · omega

/-! ### 5. Soundness, WF, RefsLt, and Measure Drop of `substAffineWFlat` -/

theorem updateAffineWeights_map_fst (vx vy wx0 wx1 : Nat) (c : Bool)
    (hne : vx ≠ vy) :
    ∀ (vs : List (Nat × Nat × Nat)),
      (updateAffineWeights vx vy wx0 wx1 c vs).map Prod.fst =
        (vs.filter (fun p => p.1 != vx)).map Prod.fst
  | [] => rfl
  | (u, u0, u1) :: vs => by
    dsimp [updateAffineWeights, List.filter]
    by_cases hux : u == vx
    · have hbne : (u != vx) = false := by simp [bne, hux]
      simp [hux, hbne, updateAffineWeights_map_fst vx vy wx0 wx1 c hne vs]
    · have hbne : (u != vx) = true := by simp [bne, hux]
      by_cases huy : u == vy
      · simp [hux, huy, hbne, updateAffineWeights_map_fst vx vy wx0 wx1 c hne vs]
      · simp [hux, huy, hbne, updateAffineWeights_map_fst vx vy wx0 wx1 c hne vs]

theorem updateAffineWeights_length (vx vy wx0 wx1 : Nat) (c : Bool)
    (hne : vx ≠ vy) (vs : List (Nat × Nat × Nat))
    (hmem : vx ∈ vs.map Prod.fst) (hnd : (vs.map Prod.fst).Nodup) :
    (updateAffineWeights vx vy wx0 wx1 c vs).length + 1 = vs.length := by
  have hm := updateAffineWeights_map_fst vx vy wx0 wx1 c hne vs
  have hlen : (updateAffineWeights vx vy wx0 wx1 c vs).length = (vs.filter (fun p => p.1 != vx)).length := by
    have := congrArg List.length hm
    simp only [List.length_map] at this
    exact this
  rw [hlen]
  clear hm hlen
  induction vs with
  | nil => cases hmem
  | cons p ps ih =>
    rcases p with ⟨u, u0, u1⟩
    rcases List.nodup_cons.mp hnd with ⟨hu_not, hnd_ps⟩
    simp only [List.filter_cons, List.length_cons]
    by_cases hux : u == vx
    · have hueq : u = vx := beq_iff_eq.mp hux
      subst hueq
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [filter_ne_eq_self u ps hu_not]
    · have hne' : u ≠ vx := fun h => hux (beq_iff_eq.mpr h)
      have hbne : (u != vx) = true := bne_iff_ne.mpr hne'
      simp only [hbne, ↓reduceIte, List.length_cons]
      have hmem' : vx ∈ ps.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with rfl | hm
        · exact absurd rfl hne'
        · exact hm
      have := ih hmem' hnd_ps
      omega

theorem substAffineWFlat_wf (F : WFlatDAG) (vx vy wx0 wx1 : Nat) (c : Bool)
    (hne : vx ≠ vy) (hwf : WFlatWF F) :
    WFlatWF (substAffineWFlat F vx vy wx0 wx1 c) := by
  have hm := updateAffineWeights_map_fst vx vy wx0 wx1 c hne F.vars
  have hsub := substWFlatVar_wf F vx c hwf
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [substAffineWFlat]
    rw [hm]
    exact hsub.vars_nodup
  · dsimp [substAffineWFlat]
    have hg : (F.gates.map (substAffineGate vx vy c)).map FlatGate.gid = F.gates.map FlatGate.gid := by
      rw [List.map_map]; simp [Function.comp, substAffineGate]
    rw [hg]; exact hwf.gates_nodup
  · dsimp [substAffineWFlat]
    have hacyc : ∀ (gs : List FlatGate), acyclicGates gs → acyclicGates (gs.map (substAffineGate vx vy c)) := by
      intro gs ha
      induction gs with
      | nil => trivial
      | cons g rest ih =>
        rcases ha with ⟨ha1, ha2⟩
        refine ⟨?_, ih ha2⟩
        intro g' hg'
        rw [← List.map_cons, List.mem_map] at hg'
        rcases hg' with ⟨g0, hg0, rfl⟩
        have h0 := ha1 g0 hg0
        dsimp [substAffineGate]
        constructor
        · cases hl : g.left with
          | const b => simp [substAffineRef]
          | var u => simp [substAffineRef]; split <;> simp
          | gate id => simp [substAffineRef]; exact fun h => h0.1 (by rw [hl, h])
        · cases hr : g.right with
          | const b => simp [substAffineRef]
          | var u => simp [substAffineRef]; split <;> simp
          | gate id => simp [substAffineRef]; exact fun h => h0.2 (by rw [hr, h])
    exact hacyc F.gates hwf.acyclic
  · intro p hp
    have hpf : p.1 ∈ (updateAffineWeights vx vy wx0 wx1 c F.vars).map Prod.fst := List.mem_map_of_mem hp
    rw [hm] at hpf
    rw [List.mem_map] at hpf
    rcases hpf with ⟨q, hq, hqp⟩
    have hq_mem : q ∈ F.vars := (List.mem_filter.mp hq).1
    rw [← hqp]
    exact hwf.vars_lt q hq_mem

theorem substAffineWFlat_refsLt (F : WFlatDAG) (vx vy wx0 wx1 : Nat) (c : Bool)
    (hvy_lt : vy < F.nextId) (hflt : WFlatRefsLt F) :
    WFlatRefsLt (substAffineWFlat F vx vy wx0 wx1 c) := by
  intro u hu
  dsimp [substAffineWFlat] at hu ⊢
  have h0 := hflt u hu
  have hvy_ne : vy ≠ u := by omega
  have href : ∀ r, wireRefUsesVar u r = false → wireRefUsesVar u (substAffineRef vx vy r) = false := by
    intro r hr
    cases r with
    | const b => rfl
    | gate g => rfl
    | var w =>
      dsimp [substAffineRef]
      by_cases hwx : w == vx
      · simp only [hwx, ↓reduceIte, wireRefUsesVar]
        exact beq_false_of_ne hvy_ne
      · simp only [hwx, Bool.false_eq_true, ↓reduceIte]
        exact hr
  refine ⟨href F.out h0.1, ?_⟩
  intro g hg
  rw [List.mem_map] at hg
  rcases hg with ⟨g0, hg0, rfl⟩
  have hg0' := h0.2 g0 hg0
  dsimp [gateUsesVar, substAffineGate] at hg0' ⊢
  cases hl : wireRefUsesVar u g0.left <;> cases hr : wireRefUsesVar u g0.right <;> simp_all

theorem wFlatMu_substAffineWFlat (F : WFlatDAG) (vx vy wx0 wx1 : Nat) (c : Bool)
    (hne : vx ≠ vy) (hmem : vx ∈ F.vars.map Prod.fst) (hwf : WFlatWF F) :
    wFlatMu (substAffineWFlat F vx vy wx0 wx1 c) + 2 = wFlatMu F := by
  have hlen := updateAffineWeights_length vx vy wx0 wx1 c hne F.vars hmem hwf.vars_nodup
  have hA : ∀ (gs : List FlatGate) (init : Nat),
      (gs.map (substAffineGate vx vy c)).foldl (fun acc g => acc + if isAndType g.op then 1 else 0) init =
        gs.foldl (fun acc g => acc + if isAndType g.op then 1 else 0) init := by
    intro gs; induction gs with
    | nil => intro init; rfl
    | cons g rest ih =>
      intro init; dsimp [List.map, List.foldl]
      rw [isAndType_substAffineGate]; exact ih _
  have hX : ∀ (gs : List FlatGate) (init : Nat),
      (gs.map (substAffineGate vx vy c)).foldl (fun acc g => acc + if isAndType g.op then 0 else 1) init =
        gs.foldl (fun acc g => acc + if isAndType g.op then 0 else 1) init := by
    intro gs; induction gs with
    | nil => intro init; rfl
    | cons g rest ih =>
      intro init; dsimp [List.map, List.foldl]
      rw [isAndType_substAffineGate]; exact ih _
  dsimp [wFlatMu, wFlatAndCount, wFlatXorCount, substAffineWFlat, measureMu]
  rw [hA, hX]
  omega

theorem wSumVars_affine_partition (vx vy wx0 wx1 : Nat) (hne : vx ≠ vy) :
    ∀ (vs : List (Nat × Nat × Nat)) (env : Nat → Bool) (f : (Nat → Bool) → Nat),
      (vs.map Prod.fst).Nodup →
      vs.find? (fun p => p.1 == vx) = some (vx, wx0, wx1) →
      vy ∈ vs.map Prod.fst →
      wSumVars vs env f =
        wSumVars (updateAffineWeights vx vy wx0 wx1 false vs) env
          (fun e => f (fun k => if k == vx then e vy else e k)) +
        wSumVars (updateAffineWeights vx vy wx0 wx1 true vs) env
          (fun e => f (fun k => if k == vx then !(e vy) else e k)) := by
  intro vs
  induction vs with
  | nil => intro env f _ hfind _; simp at hfind
  | cons p ps ih =>
    rcases p with ⟨u, u0, u1⟩
    intro env f hnd hfind hvy
    rcases List.nodup_cons.mp hnd with ⟨hu_not, hnd_ps⟩
    by_cases hux : u == vx
    · have hueq : u = vx := beq_iff_eq.mp hux
      subst hueq
      simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨_, rfl, rfl⟩
      have hvy_ps : vy ∈ ps.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hvy
        rcases hvy with heq | hm
        · exact absurd heq.symm hne
        · exact hm
      -- u is vx, and vx ∉ ps, so updateAffineWeights just multiplies vy's weights in ps!
      have hmul : ∀ (c : Bool) (qs : List (Nat × Nat × Nat)) (e0 : Nat → Bool) (g : (Nat → Bool) → Nat),
          u ∉ qs.map Prod.fst →
          (qs.map Prod.fst).Nodup →
          vy ∈ qs.map Prod.fst →
          wSumVars (updateAffineWeights u vy u0 u1 c qs) e0 g =
            wSumVars qs e0 (fun e => (if xor (e vy) c then u1 else u0) * g e) := by
        intro c qs
        induction qs with
        | nil => intro _ _ _ _ h; simp at h
        | cons q rest ihq =>
          rcases q with ⟨w, w0, w1⟩
          intro e0 g hu_q hnd_q hvy_q
          rcases List.nodup_cons.mp hnd_q with ⟨hw_not, hnd_r⟩
          have hwu : (w == u) = false := beq_false_of_ne (fun h => hu_q (by simp [h]))
          have hu_r : u ∉ rest.map Prod.fst := fun h => hu_q (List.mem_cons_of_mem _ h)
          simp only [updateAffineWeights, hwu, Bool.false_eq_true, ↓reduceIte]
          by_cases hwy : w == vy
          · have hweq : w = vy := beq_iff_eq.mp hwy
            subst hweq
            simp only [beq_self_eq_true, ↓reduceIte, wSumVars]
            have hup_id : ∀ (rs0 : List (Nat × Nat × Nat)),
                u ∉ rs0.map Prod.fst → w ∉ rs0.map Prod.fst →
                updateAffineWeights u w u0 u1 c rs0 = rs0 := by
              intro rs0; induction rs0 with
              | nil => intro _ _; rfl
              | cons r rs ihr =>
                rcases r with ⟨rv, r0, r1⟩
                intro hur hwr
                have hru : (rv == u) = false := beq_false_of_ne (fun h => hur (by simp [h]))
                have hrw : (rv == w) = false := beq_false_of_ne (fun h => hwr (by simp [h]))
                simp only [updateAffineWeights, hru, hrw, Bool.false_eq_true, ↓reduceIte]
                rw [ihr (fun h => hur (List.mem_cons_of_mem _ h)) (fun h => hwr (List.mem_cons_of_mem _ h))]
            rw [hup_id rest hu_r hw_not]
            have heval0 : ∀ (qs' : List (Nat × Nat × Nat)) (e' : Nat → Bool) (m : Nat),
                w ∉ qs'.map Prod.fst →
                e' w = false →
                wSumVars qs' e' (fun e => (if xor (e w) c then u1 else u0) * g e) =
                  (if c then u1 else u0) * wSumVars qs' e' g := by
              intro qs'
              induction qs' with
              | nil => intro e' m _ hew; simp [wSumVars, hew]
              | cons r rs ihs =>
                rcases r with ⟨rv, r0, r1⟩
                intro e' m hw_qs hew
                have hrw : (w == rv) = false := beq_false_of_ne (fun h => hw_qs (by simp [h]))
                dsimp [wSumVars]
                rw [ihs _ m (fun h => hw_qs (List.mem_cons_of_mem _ h)) (by simp [hrw, hew]),
                    ihs _ m (fun h => hw_qs (List.mem_cons_of_mem _ h)) (by simp [hrw, hew])]
                rw [Nat.mul_add, Nat.mul_left_comm r0, Nat.mul_left_comm r1]
            have heval1 : ∀ (qs' : List (Nat × Nat × Nat)) (e' : Nat → Bool) (m : Nat),
                w ∉ qs'.map Prod.fst →
                e' w = true →
                wSumVars qs' e' (fun e => (if xor (e w) c then u1 else u0) * g e) =
                  (if c then u0 else u1) * wSumVars qs' e' g := by
              intro qs'
              induction qs' with
              | nil => intro e' m _ hew; cases c <;> simp [wSumVars, hew]
              | cons r rs ihs =>
                rcases r with ⟨rv, r0, r1⟩
                intro e' m hw_qs hew
                have hrw : (w == rv) = false := beq_false_of_ne (fun h => hw_qs (by simp [h]))
                dsimp [wSumVars]
                rw [ihs _ m (fun h => hw_qs (List.mem_cons_of_mem _ h)) (by simp [hrw, hew]),
                    ihs _ m (fun h => hw_qs (List.mem_cons_of_mem _ h)) (by simp [hrw, hew])]
                rw [Nat.mul_add, Nat.mul_left_comm r0, Nat.mul_left_comm r1]
            rw [heval0 rest _ 0 hw_not (by simp), heval1 rest _ 0 hw_not (by simp)]
            rw [Nat.mul_assoc, Nat.mul_assoc]
          · simp only [hwy, Bool.false_eq_true, ↓reduceIte, wSumVars]
            have hvy_r : vy ∈ rest.map Prod.fst := by
              simp only [List.map_cons, List.mem_cons] at hvy_q
              rcases hvy_q with rfl | hm
              · simp at hwy
              · exact hm
            rw [ihq _ g hu_r hnd_r hvy_r, ihq _ g hu_r hnd_r hvy_r]
      dsimp [updateAffineWeights]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hmul false ps env _ hu_not hnd_ps hvy_ps, hmul true ps env _ hu_not hnd_ps hvy_ps]
      -- Now combine the two wSumVars over ps!
      have hadd : ∀ (qs : List (Nat × Nat × Nat)) (e0 : Nat → Bool) (g1 g2 : (Nat → Bool) → Nat),
          wSumVars qs e0 g1 + wSumVars qs e0 g2 = wSumVars qs e0 (fun e => g1 e + g2 e) := by
        intro qs; induction qs with
        | nil => intro _ _ _; rfl
        | cons q rs ihs =>
          rcases q with ⟨qv, q0, q1⟩
          intro e0 g1 g2
          dsimp [wSumVars]
          rw [← ihs, ← ihs, Nat.mul_add, Nat.mul_add]
          omega
      rw [hadd]
      -- Also push u0 * wSumVars ps ... + u1 * wSumVars ps ... into a single wSumVars ps!
      have hscale : ∀ (qs : List (Nat × Nat × Nat)) (e0 : Nat → Bool) (m : Nat) (g : (Nat → Bool) → Nat),
          m * wSumVars qs e0 g = wSumVars qs e0 (fun e => m * g e) := by
        intro qs; induction qs with
        | nil => intro _ _ _; rfl
        | cons q rs ihs =>
          rcases q with ⟨qv, q0, q1⟩
          intro e0 m g
          dsimp [wSumVars]
          rw [Nat.mul_add, Nat.mul_left_comm m q0, Nat.mul_left_comm m q1, ihs _ m g, ihs _ m g]
      have hupd : ∀ (qs : List (Nat × Nat × Nat)) (e0 : Nat → Bool) (b : Bool) (g : (Nat → Bool) → Nat),
          u ∉ qs.map Prod.fst →
          wSumVars qs (fun k => if k == u then b else e0 k) g =
            wSumVars qs e0 (fun e => g (fun k => if k == u then b else e k)) := by
        intro qs; induction qs with
        | nil => intro _ _ _ _; rfl
        | cons q rs ihs =>
          rcases q with ⟨qv, q0, q1⟩
          intro e0 b g huq
          have hqu : qv ≠ u := fun h => huq (by simp [h])
          dsimp [wSumVars]
          have hswap : ∀ (c' : Bool),
              (fun k => if k == qv then c' else if k == u then b else e0 k) =
              (fun k => if k == u then b else if k == qv then c' else e0 k) := by
            intro c'; funext k
            by_cases hkq : k == qv
            · have hku : (k == u) = false := beq_false_of_ne (fun h => hqu ((beq_iff_eq.mp hkq).symm.trans h))
              simp [hkq, hku]
            · simp [hkq]
          rw [hswap false, hswap true, ihs _ b g (fun h => huq (List.mem_cons_of_mem _ h)),
              ihs _ b g (fun h => huq (List.mem_cons_of_mem _ h))]
      dsimp [wSumVars]
      rw [hupd ps env false f hu_not, hupd ps env true f hu_not, hscale, hscale, hadd]
      apply wSumVars_congr; intro e
      cases e vy <;> simp [Nat.add_comm]
    · -- u ≠ vx
      have huxf : (u == vx) = false := Bool.eq_false_iff.mpr hux
      have hfind_ps : ps.find? (fun p => p.1 == vx) = some (vx, wx0, wx1) := by
        dsimp [List.find?] at hfind; rw [huxf] at hfind; exact hfind
      simp only [updateAffineWeights, huxf, Bool.false_eq_true, ↓reduceIte]
      by_cases huy : u == vy
      · have hueq : u = vy := beq_iff_eq.mp huy
        subst hueq
        simp only [beq_self_eq_true, ↓reduceIte, wSumVars]
        -- u = vy, so vy ∉ ps, and vx ∈ ps!
        have hup_id : ∀ (c : Bool) (qs : List (Nat × Nat × Nat)),
            u ∉ qs.map Prod.fst →
            updateAffineWeights vx u wx0 wx1 c qs = qs.filter (fun p => p.1 != vx) := by
          intro c qs; induction qs with
          | nil => intro _; rfl
          | cons q rs ihq =>
            rcases q with ⟨qv, q0, q1⟩
            intro huq
            have hqu : (qv == u) = false := beq_false_of_ne (fun h => huq (by simp [h]))
            dsimp [updateAffineWeights, List.filter]
            by_cases hqx : qv == vx
            · have hb : (qv != vx) = false := by simp [bne, hqx]
              simp [hqx, hb, ihq (fun h => huq (List.mem_cons_of_mem _ h))]
            · have hb : (qv != vx) = true := by simp [bne, hqx]
              simp [hqx, hqu, hb, ihq (fun h => huq (List.mem_cons_of_mem _ h))]
        rw [hup_id false ps hu_not, hup_id true ps hu_not]
        have hsplit_vx : ∀ (qs : List (Nat × Nat × Nat)) (e0 : Nat → Bool) (g : (Nat → Bool) → Nat),
            (qs.map Prod.fst).Nodup →
            qs.find? (fun p => p.1 == vx) = some (vx, wx0, wx1) →
            wSumVars qs e0 g =
              wx0 * wSumVars (qs.filter (fun p => p.1 != vx)) e0 (fun e => g (fun k => if k == vx then false else e k)) +
              wx1 * wSumVars (qs.filter (fun p => p.1 != vx)) e0 (fun e => g (fun k => if k == vx then true else e k)) := by
          intro qs; induction qs with
          | nil => intro _ _ _ hf; simp at hf
          | cons q rs ihq =>
            rcases q with ⟨qv, q0, q1⟩
            intro e0 g hnd_q hf_q
            rcases List.nodup_cons.mp hnd_q with ⟨hq_not, hnd_r⟩
            by_cases hqx : qv == vx
            · have hqeq : qv = vx := beq_iff_eq.mp hqx
              subst hqeq
              simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hf_q
              rcases hf_q with ⟨_, rfl, rfl⟩
              simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              rw [filter_ne_eq_self qv rs hq_not]
              have hupd_r : ∀ (qs' : List (Nat × Nat × Nat)) (e' : Nat → Bool) (b : Bool),
                  qv ∉ qs'.map Prod.fst →
                  wSumVars qs' (fun k => if k == qv then b else e' k) g =
                    wSumVars qs' e' (fun e => g (fun k => if k == qv then b else e k)) := by
                intro qs'; induction qs' with
                | nil => intro _ _ _; rfl
                | cons r rrest ihr =>
                  rcases r with ⟨rv, r0, r1⟩
                  intro e' b hqr
                  have hrq : rv ≠ qv := fun h => hqr (by simp [h])
                  dsimp [wSumVars]
                  have hsw : ∀ (c' : Bool),
                      (fun k => if k == rv then c' else if k == qv then b else e' k) =
                      (fun k => if k == qv then b else if k == rv then c' else e' k) := by
                    intro c'; funext k
                    by_cases hkr : k == rv
                    · have hkq : (k == qv) = false := beq_false_of_ne (fun h => hrq ((beq_iff_eq.mp hkr).symm.trans h))
                      simp [hkr, hkq]
                    · simp [hkr]
                  rw [hsw false, hsw true, ihr _ b (fun h => hqr (List.mem_cons_of_mem _ h)),
                      ihr _ b (fun h => hqr (List.mem_cons_of_mem _ h))]
              dsimp [wSumVars]
              rw [hupd_r rs e0 false hq_not, hupd_r rs e0 true hq_not]
            · have hqxf : (qv == vx) = false := Bool.eq_false_iff.mpr hqx
              have hqne : qv ≠ vx := fun h => hqx (beq_iff_eq.mpr h)
              have hb : (qv != vx) = true := bne_iff_ne.mpr hqne
              have hf_r : rs.find? (fun p => p.1 == vx) = some (vx, wx0, wx1) := by
                dsimp [List.find?] at hf_q; rw [hqxf] at hf_q; exact hf_q
              simp only [List.filter_cons, hb, ↓reduceIte, wSumVars]
              rw [ihq _ g hnd_r hf_r, ihq _ g hnd_r hf_r]
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
                  Nat.mul_left_comm q0 wx0, Nat.mul_left_comm q0 wx1,
                  Nat.mul_left_comm q1 wx0, Nat.mul_left_comm q1 wx1]
              omega
        rw [hsplit_vx ps _ f hnd_ps hfind_ps, hsplit_vx ps _ f hnd_ps hfind_ps]
        have heq_f : ∀ (b c' : Bool) (qs : List (Nat × Nat × Nat)) (e0 : Nat → Bool),
            u ∉ qs.map Prod.fst →
            e0 u = b →
            wSumVars qs e0 (fun e => f (fun k => if k == vx then xor (e u) c' else e k)) =
              wSumVars qs e0 (fun e => f (fun k => if k == vx then xor b c' else e k)) := by
          intro b c' qs; induction qs with
          | nil => intro e0 _ he0; simp [wSumVars, he0]
          | cons q rs ihq =>
            rcases q with ⟨qv, q0, q1⟩
            intro e0 huq he0
            have hqu : (u == qv) = false := beq_false_of_ne (fun h => huq (by simp [h]))
            dsimp [wSumVars]
            rw [ihq _ (fun h => huq (List.mem_cons_of_mem _ h)) (by simp [hqu, he0]),
                ihq _ (fun h => huq (List.mem_cons_of_mem _ h)) (by simp [hqu, he0])]
        have hu_filt : u ∉ (ps.filter (fun p => p.1 != vx)).map Prod.fst := by
          intro hm; rw [List.mem_map] at hm
          rcases hm with ⟨q, hq, hqu⟩
          exact hu_not (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hqu⟩)
        have hf0 := heq_f false false (ps.filter (fun p => p.1 != vx)) (fun k => if k == u then false else env k) hu_filt (by simp)
        have hf1 := heq_f true false (ps.filter (fun p => p.1 != vx)) (fun k => if k == u then true else env k) hu_filt (by simp)
        have ht0 := heq_f false true (ps.filter (fun p => p.1 != vx)) (fun k => if k == u then false else env k) hu_filt (by simp)
        have ht1 := heq_f true true (ps.filter (fun p => p.1 != vx)) (fun k => if k == u then true else env k) hu_filt (by simp)
        simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true] at hf0 hf1 ht0 ht1
        rw [hf0, hf1, ht0, ht1]
        simp only [Nat.mul_add, Nat.mul_assoc]
        omega
      · simp only [huy, Bool.false_eq_true, ↓reduceIte, wSumVars]
        have hvy_ps : vy ∈ ps.map Prod.fst := by
          simp only [List.map_cons, List.mem_cons] at hvy
          rcases hvy with rfl | hm
          · simp at huy
          · exact hm
        rw [ih _ f hnd_ps hfind_ps hvy_ps, ih _ f hnd_ps hfind_ps hvy_ps]
        rw [Nat.mul_add, Nat.mul_add]
        omega

theorem wFlatSatCount_affine_branch (F : WFlatDAG) (vx vy wx0 wx1 : Nat)
    (hne : vx ≠ vy) (hwf : WFlatWF F)
    (hfind : F.vars.find? (fun p => p.1 == vx) = some (vx, wx0, wx1))
    (hvy : vy ∈ F.vars.map Prod.fst) :
    wFlatSatCount F =
      wFlatSatCount (substAffineWFlat F vx vy wx0 wx1 false) +
      wFlatSatCount (substAffineWFlat F vx vy wx0 wx1 true) := by
  dsimp [wFlatSatCount]
  rw [wSumVars_affine_partition vx vy wx0 wx1 hne F.vars (fun _ => false)
        (fun e => if evalWFlat F e then 1 else 0) hwf.vars_nodup hfind hvy]
  congr 1
  · apply wSumVars_congr; intro e
    rw [evalWFlat_substAffine]; simp
  · apply wSumVars_congr; intro e
    rw [evalWFlat_substAffine]; simp

/-! ### 6. Structural Closure Invariant `WFlatClosed` & Exact Unconditional Solver -/

/-- Topological & variable closure: every `.var u` in `F.gates`/`F.out` is in `F.vars`,
    and every `.gate id` in a gate is defined by an earlier gate in `F.gates`. -/
def wireRefClosed (vars : List Nat) (definedGates : List Nat) : WireRef → Prop
  | .const _ => True
  | .var u => u ∈ vars
  | .gate id => id ∈ definedGates

def gatesClosed (vars : List Nat) (definedGates : List Nat) : List FlatGate → Prop
  | [] => True
  | g :: rest =>
    wireRefClosed vars definedGates g.left ∧
    wireRefClosed vars definedGates g.right ∧
    gatesClosed vars (g.gid :: definedGates) rest

structure WFlatClosed (F : WFlatDAG) : Prop where
  gates_closed : gatesClosed (F.vars.map Prod.fst) [] F.gates
  out_closed : wireRefClosed (F.vars.map Prod.fst) (F.gates.map FlatGate.gid) F.out

/-- Check if `g0` is a valid head gate `(var vx, var vy)` with `vx ≠ vy` and both in `F.vars`. -/
def headVarPair (F : WFlatDAG) : Option (FlatGate × List FlatGate × Nat × Nat × Nat × Nat) :=
  match F.gates with
  | g0 :: rest =>
    match g0.left, g0.right with
    | .var vx, .var vy =>
      if vx != vy then
        match F.vars.find? (fun p => p.1 == vx), F.vars.find? (fun p => p.1 == vy) with
        | some (_, wx0, wx1), some _ => some (g0, rest, vx, vy, wx0, wx1)
        | _, _ => none
      else none
    | _, _ => none
  | [] => none

/-- Unified 6-case + affine-substitution exact `#SAT` solver over `WFlatDAG`. -/
def b2WeightedLocal6UncondAux : Nat → WFlatDAG → CountResult
  | 0, F =>
    match baseOutCount F with
    | some res => res
    | none =>
      if F.vars.isEmpty then ⟨if evalWFlat F (fun _ => false) then 1 else 0, 1⟩
      else ⟨0, 1⟩
  | fuel + 1, F =>
    match baseOutCount F with
    | some res => res
    | none =>
      match simplifyStep F with
      | some (F', mul) =>
        let res := b2WeightedLocal6UncondAux fuel F'
        ⟨mul * res.count, res.leaves⟩
      | none =>
        match headVarPair F with
        | some (g0, rest, vx, vy, wx0, wx1) =>
          if isAndType g0.op then
            -- Case 1: AND-type head gate; pick variable with deg >= 2 in `rest`
            let v := if rest.any (fun g => gateUsesVar vx g) then vx else vy
            match F.vars.find? (fun p => p.1 == v) with
            | some (_, w0, w1) =>
              let F0 := drainRule3 3 (substWFlatVar F v false)
              let F1 := drainRule3 3 (substWFlatVar F v true)
              let r0 := b2WeightedLocal6UncondAux fuel F0
              let r1 := b2WeightedLocal6UncondAux fuel F1
              ⟨w0 * r0.count + w1 * r1.count, r0.leaves + r1.leaves⟩
            | none => ⟨0, 1⟩
          else
            -- Case 2: XOR-type head gate; affine substitution `vx <- vy XOR {false, true}`
            let F0 := drainRule3 3 (substAffineWFlat F vx vy wx0 wx1 false)
            let F1 := drainRule3 3 (substAffineWFlat F vx vy wx0 wx1 true)
            let r0 := b2WeightedLocal6UncondAux fuel F0
            let r1 := b2WeightedLocal6UncondAux fuel F1
            ⟨r0.count + r1.count, r0.leaves + r1.leaves⟩
        | none =>
          match F.vars with
          | [] => ⟨if evalWFlat F (fun _ => false) then 1 else 0, 1⟩
          | (v, w0, w1) :: _ =>
            let r0 := b2WeightedLocal6UncondAux fuel (substWFlatVar F v false)
            let r1 := b2WeightedLocal6UncondAux fuel (substWFlatVar F v true)
            ⟨w0 * r0.count + w1 * r1.count, r0.leaves + r1.leaves⟩

theorem wFlatSatCount_branch_find (F : WFlatDAG) (v w0 w1 : Nat)
    (hfind : F.vars.find? (fun p => p.1 == v) = some (v, w0, w1))
    (hwf : WFlatWF F) :
    wFlatSatCount F =
      w0 * wFlatSatCount (substWFlatVar F v false) +
      w1 * wFlatSatCount (substWFlatVar F v true) := by
  have hsplit : ∃ pre post, F.vars = pre ++ (v, w0, w1) :: post := by
    have hmem := List.mem_of_find?_eq_some hfind
    exact List.append_of_mem hmem
  rcases hsplit with ⟨pre, post, hvars⟩
  exact wFlatSatCount_branch F pre v w0 w1 post hvars hwf

theorem b2WeightedLocal6UncondAux_exact :
    ∀ (fuel : Nat) (F : WFlatDAG),
      wFlatMu F ≤ fuel →
      WFlatWF F →
      WFlatRefsLt F →
      (b2WeightedLocal6UncondAux fuel F).count = wFlatSatCount F
  | 0, F, hmu, hwf, _ => by
    dsimp [b2WeightedLocal6UncondAux]
    cases hb : baseOutCount F with
    | some res => exact (baseOutCount_sound F res hb hwf).1
    | none =>
      have hvars_empty : F.vars = [] := by
        dsimp [wFlatMu, measureMu] at hmu
        cases hv : F.vars <;> simp_all
      dsimp [wFlatSatCount]
      rw [hvars_empty]; rfl
  | fuel + 1, F, hmu, hwf, hflt => by
    dsimp [b2WeightedLocal6UncondAux]
    cases hb : baseOutCount F with
    | some res => exact (baseOutCount_sound F res hb hwf).1
    | none =>
      cases hs : simplifyStep F with
      | some r =>
        rcases r with ⟨F', mul⟩
        have hss := simplifyStep_sound F F' mul hs hwf hflt
        have ih := b2WeightedLocal6UncondAux_exact fuel F' (by omega) hss.1 hss.2.1
        dsimp; rw [ih, ← hss.2.2.1]
      | none =>
        cases hp : headVarPair F with
        | some t =>
          rcases t with ⟨g0, rest, vx, vy, wx0, wx1⟩
          dsimp only
          -- Extract vx ≠ vy, vx ∈ vars, vy ∈ vars from `hp`
          have hpair : vx ≠ vy ∧ F.vars.find? (fun p => p.1 == vx) = some (vx, wx0, wx1) ∧
              vy ∈ F.vars.map Prod.fst ∧ vy < F.nextId := by
            dsimp [headVarPair] at hp
            cases hg : F.gates with
            | nil => rw [hg] at hp; cases hp
            | cons g0' rest' =>
              rw [hg] at hp; dsimp only at hp
              cases hl : g0'.left <;> rw [hl] at hp <;> try cases hp
              cases hr : g0'.right <;> rw [hr] at hp <;> try cases hp
              rename_i vx' vy'
              dsimp only at hp
              by_cases hne' : vx' != vy'
              · rw [if_pos hne'] at hp
                cases hfx : F.vars.find? (fun p => p.1 == vx') with
                | none => rw [hfx] at hp; cases hp
                | some px =>
                  cases hfy : F.vars.find? (fun p => p.1 == vy') with
                  | none => rw [hfx, hfy] at hp; cases hp
                  | some py =>
                    rw [hfx, hfy] at hp; dsimp only at hp; cases hp
                    have hpx_eq : px.1 = vx := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Nat × Nat => p.1 == vx) hfx)
                    have hpy_eq : py.1 = vy := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Nat × Nat => p.1 == vy) hfy)
                    have hpy_mem := List.mem_of_find?_eq_some hfy
                    refine ⟨bne_iff_ne.mp hne', ?_, List.mem_map.mpr ⟨py, hpy_mem, hpy_eq⟩, ?_⟩
                    · rcases px with ⟨px1, px2, px3⟩; dsimp at hpx_eq; subst hpx_eq; exact hfx
                    · rw [← hpy_eq]; exact hwf.vars_lt py hpy_mem
              · rw [if_neg hne'] at hp; cases hp
          by_cases hand : isAndType g0.op
          · simp only [hand, ↓reduceIte]
            let v := if rest.any (fun g => gateUsesVar vx g) then vx else vy
            have hfv_cases : ∃ w0 w1, F.vars.find? (fun p => p.1 == v) = some (v, w0, w1) := by
              have hv_mem : v ∈ F.vars.map Prod.fst := by
                dsimp [v]; split
                · exact List.mem_map.mpr ⟨(vx, wx0, wx1), List.mem_of_find?_eq_some hpair.2.1, rfl⟩
                · exact hpair.2.2.1
              cases hfv : F.vars.find? (fun p => p.1 == v) with
              | none =>
                rw [List.mem_map] at hv_mem
                rcases hv_mem with ⟨q, hq, hqv⟩
                have := List.find?_eq_none.mp hfv q hq
                simp [hqv] at this
              | some pv =>
                rcases pv with ⟨pv1, w0, w1⟩
                have hpv_eq : pv1 = v := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Nat × Nat => p.1 == v) hfv)
                subst hpv_eq
                exact ⟨w0, w1, rfl⟩
            rcases hfv_cases with ⟨w0, w1, hfv⟩
            change (match F.vars.find? (fun p : Nat × Nat × Nat => p.1 == v) with
              | some (_, w0, w1) =>
                let F0 := drainRule3 3 (substWFlatVar F v false)
                let F1 := drainRule3 3 (substWFlatVar F v true)
                let r0 := b2WeightedLocal6UncondAux fuel F0
                let r1 := b2WeightedLocal6UncondAux fuel F1
                ({ count := w0 * r0.count + w1 * r1.count, leaves := r0.leaves + r1.leaves } : CountResult)
              | none => ⟨0, 1⟩).count = wFlatSatCount F
            rw [hfv]; dsimp only
            have hv_mem : v ∈ F.vars.map Prod.fst := List.mem_map.mpr ⟨(v, w0, w1), List.mem_of_find?_eq_some hfv, rfl⟩
            have hd0 := drainRule3_sound 3 (substWFlatVar F v false) (substWFlatVar_wf F v false hwf) (substWFlatVar_refsLt F v false hflt)
            have hd1 := drainRule3_sound 3 (substWFlatVar F v true) (substWFlatVar_wf F v true hwf) (substWFlatVar_refsLt F v true hflt)
            have hmu0 := wFlatMu_substWFlatVar F v false hv_mem hwf
            have hmu1 := wFlatMu_substWFlatVar F v true hv_mem hwf
            have ih0 := b2WeightedLocal6UncondAux_exact fuel _ (by omega) hd0.1 hd0.2.1
            have ih1 := b2WeightedLocal6UncondAux_exact fuel _ (by omega) hd1.1 hd1.2.1
            rw [ih0, ih1, ← hd0.2.2.1, ← hd1.2.2.1, wFlatSatCount_branch_find F v w0 w1 hfv hwf]
          · simp only [hand, Bool.false_eq_true, ↓reduceIte]
            have hvx_mem : vx ∈ F.vars.map Prod.fst := List.mem_map.mpr ⟨(vx, wx0, wx1), List.mem_of_find?_eq_some hpair.2.1, rfl⟩
            have hd0 := drainRule3_sound 3 (substAffineWFlat F vx vy wx0 wx1 false)
              (substAffineWFlat_wf F vx vy wx0 wx1 false hpair.1 hwf)
              (substAffineWFlat_refsLt F vx vy wx0 wx1 false hpair.2.2.2 hflt)
            have hd1 := drainRule3_sound 3 (substAffineWFlat F vx vy wx0 wx1 true)
              (substAffineWFlat_wf F vx vy wx0 wx1 true hpair.1 hwf)
              (substAffineWFlat_refsLt F vx vy wx0 wx1 true hpair.2.2.2 hflt)
            have hmu0 := wFlatMu_substAffineWFlat F vx vy wx0 wx1 false hpair.1 hvx_mem hwf
            have hmu1 := wFlatMu_substAffineWFlat F vx vy wx0 wx1 true hpair.1 hvx_mem hwf
            have ih0 := b2WeightedLocal6UncondAux_exact fuel _ (by omega) hd0.1 hd0.2.1
            have ih1 := b2WeightedLocal6UncondAux_exact fuel _ (by omega) hd1.1 hd1.2.1
            rw [ih0, ih1, ← hd0.2.2.1, ← hd1.2.2.1,
              wFlatSatCount_affine_branch F vx vy wx0 wx1 hpair.1 hwf hpair.2.1 hpair.2.2.1]
        | none =>
          cases hv : F.vars with
          | nil => dsimp [wFlatSatCount]; rw [hv]; rfl
          | cons p rest =>
            rcases p with ⟨v, w0, w1⟩
            have hmem : v ∈ F.vars.map Prod.fst := by rw [hv]; simp
            have ih0 := b2WeightedLocal6UncondAux_exact fuel (substWFlatVar F v false)
              (by have := wFlatMu_substWFlatVar F v false hmem hwf; omega)
              (substWFlatVar_wf F v false hwf) (substWFlatVar_refsLt F v false hflt)
            have ih1 := b2WeightedLocal6UncondAux_exact fuel (substWFlatVar F v true)
              (by have := wFlatMu_substWFlatVar F v true hmem hwf; omega)
              (substWFlatVar_wf F v true hwf) (substWFlatVar_refsLt F v true hflt)
            dsimp; rw [ih0, ih1, wFlatSatCount_branch F [] v w0 w1 rest hv hwf]

def b2WeightedLocal6UncondRun {n s : Nat} (C : B2Circuit n s) : CountResult :=
  let F := toWFlatDAG C
  b2WeightedLocal6UncondAux (wFlatMu F) F

theorem b2WeightedLocal6UncondRun_exact {n s : Nat} (C : B2Circuit n s) :
    (b2WeightedLocal6UncondRun C).count = satCount C := by
  dsimp [b2WeightedLocal6UncondRun]
  rw [b2WeightedLocal6UncondAux_exact _ _ (Nat.le_refl _) (toWFlatDAG_wf C) (toWFlatDAG_refsLt C)]
  exact wFlatSatCount_toWFlatDAG C

/-! ### 7. `WFlatClosed` Preservation & `headVarPair` Existence -/

theorem wireRefClosed_mono {vars vars' gids gids' : List Nat} {r : WireRef}
    (hv : ∀ u, u ∈ vars → u ∈ vars')
    (hg : ∀ id, id ∈ gids → id ∈ gids')
    (hc : wireRefClosed vars gids r) :
    wireRefClosed vars' gids' r := by
  cases r with
  | const _ => trivial
  | var u => exact hv u hc
  | gate id => exact hg id hc

theorem gatesClosed_mono {vars vars' gids gids' : List Nat} {gs : List FlatGate}
    (hv : ∀ u, u ∈ vars → u ∈ vars')
    (hg : ∀ id, id ∈ gids → id ∈ gids')
    (hc : gatesClosed vars gids gs) :
    gatesClosed vars' gids' gs := by
  induction gs generalizing gids gids' with
  | nil => trivial
  | cons g rest ih =>
    rcases hc with ⟨hl, hr, hrest⟩
    refine ⟨wireRefClosed_mono hv hg hl, wireRefClosed_mono hv hg hr, ?_⟩
    exact ih (fun id hid => by
      simp only [List.mem_cons] at hid ⊢
      rcases hid with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (hg id h')) hrest

theorem gatesClosed_append {vars gids : List Nat} {gs1 gs2 : List FlatGate} :
    gatesClosed vars gids (gs1 ++ gs2) ↔
      gatesClosed vars gids gs1 ∧ gatesClosed vars (gs1.reverse.map FlatGate.gid ++ gids) gs2 := by
  induction gs1 generalizing gids with
  | nil => simp [gatesClosed]
  | cons g rest ih =>
    simp only [List.cons_append, gatesClosed, List.reverse_cons, List.map_append,
      List.map_singleton, List.append_assoc, List.singleton_append]
    rw [ih]
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩, fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩

theorem seqToFlatGates_gids {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s),
      (seqToFlatGates seq).map FlatGate.gid = List.range s
  | 0, .nil _ => rfl
  | s + 1, .cons prev g => by
    rw [seqToFlatGates, List.map_append, seqToFlatGates_gids prev]
    simp [List.range_succ]

theorem seqToFlatGates_closed {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s),
      gatesClosed (List.range n) [] (seqToFlatGates seq)
  | 0, .nil _ => trivial
  | s + 1, .cons prev g => by
    rw [seqToFlatGates, gatesClosed_append]
    refine ⟨seqToFlatGates_closed prev, ?_⟩
    have hfin : ∀ (w : Fin (n + s)),
        wireRefClosed (List.range n) ((seqToFlatGates prev).reverse.map FlatGate.gid ++ []) (finToWireRef n w.val) := by
      intro w
      dsimp [finToWireRef]
      by_cases hlt : w.val < n
      · simp only [hlt, ↓reduceIte, wireRefClosed]
        exact List.mem_range.mpr hlt
      · simp only [hlt, ↓reduceIte, wireRefClosed, List.append_nil, List.map_reverse, List.mem_reverse]
        rw [seqToFlatGates_gids prev]
        exact List.mem_range.mpr (by omega)
    exact ⟨hfin g.left, hfin g.right, trivial⟩

theorem toWFlatDAG_closed {n s : Nat} (C : B2Circuit n s) :
    WFlatClosed (toWFlatDAG C) := by
  have hvars : ((List.range n).map (fun i => (i, 1, 1))).map Prod.fst = List.range n := by
    rw [List.map_map]; exact List.map_id _
  refine ⟨?_, ?_⟩
  · dsimp [toWFlatDAG]; rw [hvars]; exact seqToFlatGates_closed C.seq
  · dsimp [toWFlatDAG]; rw [hvars, seqToFlatGates_gids C.seq]
    dsimp [finToWireRef]
    by_cases hlt : C.out.val < n
    · simp only [hlt, ↓reduceIte, wireRefClosed]; exact List.mem_range.mpr hlt
    · simp only [hlt, ↓reduceIte, wireRefClosed]; exact List.mem_range.mpr (by have := C.out.isLt; omega)

theorem simplifyGateConstUnary_of_const_left (g : FlatGate) (b : Bool)
    (hl : g.left = .const b) :
    simplifyGateConstUnary g ≠ none := by
  dsimp [simplifyGateConstUnary]
  rw [hl]
  cases g.right <;> repeat (first | split | simp)

theorem simplifyGateConstUnary_of_const_right (g : FlatGate) (b : Bool)
    (hr : g.right = .const b) :
    simplifyGateConstUnary g ≠ none := by
  dsimp [simplifyGateConstUnary]
  rw [hr]
  cases g.left <;> repeat (first | split | simp)

theorem simplifyGateConstUnary_of_eq_inputs (g : FlatGate)
    (heq : g.left = g.right) :
    simplifyGateConstUnary g ≠ none := by
  dsimp [simplifyGateConstUnary]
  rw [← heq]
  cases g.left <;> (try simp only [beq_self_eq_true, ↓reduceIte]) <;> repeat (first | split | simp)

/-- If `baseOutCount F = none`, `simplifyStep F = none`, and `WFlatClosed F`, then
    `headVarPair F` ALWAYS succeeds! -/
theorem headVarPair_of_simplified (F : WFlatDAG)
    (hb : baseOutCount F = none)
    (hs : simplifyStep F = none)
    (hcl : WFlatClosed F) :
    ∃ g0 rest vx vy wx0 wx1,
      headVarPair F = some (g0, rest, vx, vy, wx0, wx1) ∧
      F.gates = g0 :: rest ∧
      g0.left = .var vx ∧ g0.right = .var vy ∧ vx ≠ vy ∧
      rest ≠ [] ∧ 20 ≤ wFlatMu F := by
  have hout_gate : ∃ gout, F.out = .gate gout := by
    dsimp [baseOutCount] at hb
    cases ho : F.out with
    | const b => rw [ho] at hb; cases hb
    | var v =>
      rw [ho] at hb; dsimp only at hb
      cases hfv : F.vars.find? (fun p => p.1 == v) <;> rw [hfv] at hb <;> cases hb
    | gate gout => exact ⟨gout, rfl⟩
  rcases hout_gate with ⟨gout, hout⟩
  have hg_nonempty : F.gates ≠ [] := by
    intro hemp
    have ho := hcl.out_closed
    rw [hout, hemp] at ho
    simp [wireRefClosed] at ho
  cases hgates : F.gates with
  | nil => exact absurd hgates hg_nonempty
  | cons g0 rest =>
    -- Extract `findConstUnaryGateAux [] F.gates = none` from `simplifyStep F = none`
    have hno3 : simplifyGateConstUnary g0 = none := by
      dsimp [simplifyStep] at hs
      cases h1 : findDeadVarAux F.gates F.out [] F.vars with
      | some _ => rw [h1] at hs; cases hs
      | none =>
        rw [h1] at hs; dsimp only at hs
        cases h2 : findDeadGateAux F.out [] F.gates with
        | some _ => rw [h2] at hs; cases hs
        | none =>
          rw [h2] at hs; dsimp only at hs
          cases h3 : findConstUnaryGateAux [] F.gates with
          | some _ => rw [h3] at hs; cases hs
          | none =>
            exact findConstUnaryGateAux_none [] F.gates h3 g0 (by rw [hgates]; exact List.mem_cons_self)
    have hgc := hcl.gates_closed
    rw [hgates] at hgc
    rcases hgc with ⟨hl_cl, hr_cl, _⟩
    have hl_var : ∃ vx, g0.left = .var vx ∧ vx ∈ F.vars.map Prod.fst := by
      cases hl : g0.left with
      | const b => exact absurd (simplifyGateConstUnary_of_const_left g0 b hl) (by simp [hno3])
      | gate id => rw [hl] at hl_cl; simp [wireRefClosed] at hl_cl
      | var vx => rw [hl] at hl_cl; exact ⟨vx, rfl, hl_cl⟩
    have hr_var : ∃ vy, g0.right = .var vy ∧ vy ∈ F.vars.map Prod.fst := by
      cases hr : g0.right with
      | const b => exact absurd (simplifyGateConstUnary_of_const_right g0 b hr) (by simp [hno3])
      | gate id => rw [hr] at hr_cl; simp [wireRefClosed] at hr_cl
      | var vy => rw [hr] at hr_cl; exact ⟨vy, rfl, hr_cl⟩
    rcases hl_var with ⟨vx, hl, hvx⟩
    rcases hr_var with ⟨vy, hr, hvy⟩
    have hne : vx ≠ vy := by
      intro heq
      have hlr : g0.left = g0.right := by rw [hl, hr, heq]
      exact simplifyGateConstUnary_of_eq_inputs g0 hlr hno3
    have hfx : ∃ wx0 wx1, F.vars.find? (fun p => p.1 == vx) = some (vx, wx0, wx1) := by
      cases hf : F.vars.find? (fun p => p.1 == vx) with
      | none =>
        rw [List.mem_map] at hvx
        rcases hvx with ⟨q, hq, hqv⟩
        have := List.find?_eq_none.mp hf q hq
        simp [hqv] at this
      | some px =>
        rcases px with ⟨px1, wx0, wx1⟩
        have hpx : px1 = vx := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Nat × Nat => p.1 == vx) hf)
        subst hpx; exact ⟨wx0, wx1, rfl⟩
    have hfy : ∃ wy0 wy1, F.vars.find? (fun p => p.1 == vy) = some (vy, wy0, wy1) := by
      cases hf : F.vars.find? (fun p => p.1 == vy) with
      | none =>
        rw [List.mem_map] at hvy
        rcases hvy with ⟨q, hq, hqv⟩
        have := List.find?_eq_none.mp hf q hq
        simp [hqv] at this
      | some py =>
        rcases py with ⟨py1, wy0, wy1⟩
        have hpy : py1 = vy := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Nat × Nat => p.1 == vy) hf)
        subst hpy; exact ⟨wy0, wy1, rfl⟩
    rcases hfx with ⟨wx0, wx1, hfx⟩
    rcases hfy with ⟨wy0, wy1, hfy⟩
    have hhp : headVarPair F = some (g0, rest, vx, vy, wx0, wx1) := by
      dsimp [headVarPair]
      rw [hgates]; dsimp only
      rw [hl, hr]
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, hfx, hfy]
    have hrest_ne : rest ≠ [] := by
      intro hr_nil
      -- If rest = [], then F.gates = [g0], so Rule 4 (findDeg1PairGateAux) MUST have fired!
      dsimp [simplifyStep] at hs
      cases h1 : findDeadVarAux F.gates F.out [] F.vars with
      | some _ => rw [h1] at hs; cases hs
      | none =>
        rw [h1] at hs; dsimp only at hs
        cases h2 : findDeadGateAux F.out [] F.gates with
        | some _ => rw [h2] at hs; cases hs
        | none =>
          rw [h2] at hs; dsimp only at hs
          cases h3 : findConstUnaryGateAux [] F.gates with
          | some _ => rw [h3] at hs; cases hs
          | none =>
            rw [h3] at hs; dsimp only at hs
            cases h4 : findDeg1PairGateAux F.vars F.gates F.out [] F.gates with
            | some _ => rw [h4] at hs; cases hs
            | none =>
              rw [hgates, hr_nil] at h4
              dsimp [findDeg1PairGateAux] at h4
              rw [hl, hr, hout] at h4
              simp only [bne_iff_ne.mpr hne, wireRefUsesVar, Bool.not_false, Bool.and_self,
                ↓reduceIte, hfx, hfy] at h4
              cases h4
    have hmu20 : 20 ≤ wFlatMu F := by
      have hv_ge2 : 2 ≤ F.vars.length := by
        cases hvl : F.vars with
        | nil => rw [hvl] at hvx; simp at hvx
        | cons a l1 =>
          cases l1 with
          | nil =>
            rw [hvl] at hvx hvy; simp at hvx hvy
            exact absurd (hvx.trans hvy.symm) hne
          | cons b l2 => simp
      cases hrl : rest with
      | nil => exact absurd hrl hrest_ne
      | cons g1 r2 =>
        have hlen_g : 2 ≤ wFlatAndCount F + wFlatXorCount F := by
          have hsum : ∀ (gs : List FlatGate) (ia ix : Nat),
              gs.foldl (fun acc g => acc + if isAndType g.op then 1 else 0) ia +
              gs.foldl (fun acc g => acc + if isAndType g.op then 0 else 1) ix =
                ia + ix + gs.length := by
            intro gs; induction gs with
            | nil => intro ia ix; simp
            | cons g gr ihg =>
              intro ia ix; dsimp [List.foldl]
              rw [ihg]; cases isAndType g.op <;> simp <;> omega
          have := hsum F.gates 0 0
          dsimp [wFlatAndCount, wFlatXorCount]
          rw [hgates, hrl] at this ⊢
          simp only [List.length_cons] at this
          omega
        dsimp [wFlatMu, measureMu]
        omega
    exact ⟨g0, rest, vx, vy, wx0, wx1, hhp, rfl, hl, hr, hne, hrest_ne, hmu20⟩

/-! ### 7. `WFlatClosed` Preservation Across Simplification, Substitution, and `drainRule3` -/

theorem wireRefClosed_not_usesVar {vars gids : List Nat} {v : Nat} {r : WireRef}
    (hc : wireRefClosed vars gids r) (hno : wireRefUsesVar v r = false) :
    wireRefClosed (vars.filter (fun u => u != v)) gids r := by
  cases r with
  | const _ => trivial
  | gate _ => exact hc
  | var u =>
    dsimp [wireRefClosed] at hc ⊢
    dsimp [wireRefUsesVar] at hno
    exact List.mem_filter.mpr ⟨hc, by simp [bne, hno]⟩

theorem wireRefClosed_not_usesGate {vars gids : List Nat} {gid : Nat} {r : WireRef}
    (hc : wireRefClosed vars gids r) (hno : wireRefUsesGate gid r = false) :
    wireRefClosed vars (gids.filter (fun k => k != gid)) r := by
  cases r with
  | const _ => trivial
  | var _ => exact hc
  | gate k =>
    dsimp [wireRefClosed] at hc ⊢
    dsimp [wireRefUsesGate] at hno
    exact List.mem_filter.mpr ⟨hc, by simp [bne, hno]⟩

theorem gatesClosed_not_usesVar {vars gids : List Nat} {v : Nat} {gs : List FlatGate}
    (hc : gatesClosed vars gids gs) (hno : ∀ g ∈ gs, gateUsesVar v g = false) :
    gatesClosed (vars.filter (fun u => u != v)) gids gs := by
  induction gs generalizing gids with
  | nil => trivial
  | cons g rest ih =>
    rcases hc with ⟨hl, hr, hrest⟩
    have hg := hno g List.mem_cons_self
    dsimp [gateUsesVar] at hg
    have hl_no : wireRefUsesVar v g.left = false := by
      cases h : wireRefUsesVar v g.left <;> simp_all
    have hr_no : wireRefUsesVar v g.right = false := by
      cases h : wireRefUsesVar v g.right <;> simp_all
    exact ⟨wireRefClosed_not_usesVar hl hl_no, wireRefClosed_not_usesVar hr hr_no,
      ih hrest (fun x hx => hno x (List.mem_cons_of_mem _ hx))⟩

theorem gatesClosed_not_usesGate {vars gids : List Nat} {gid : Nat} {gs : List FlatGate}
    (hc : gatesClosed vars gids gs) (hno : ∀ g ∈ gs, gateUsesGate gid g = false) :
    gatesClosed vars (gids.filter (fun k => k != gid)) gs := by
  induction gs generalizing gids with
  | nil => trivial
  | cons g rest ih =>
    rcases hc with ⟨hl, hr, hrest⟩
    have hg := hno g List.mem_cons_self
    dsimp [gateUsesGate] at hg
    have hl_no : wireRefUsesGate gid g.left = false := by
      cases h : wireRefUsesGate gid g.left <;> simp_all
    have hr_no : wireRefUsesGate gid g.right = false := by
      cases h : wireRefUsesGate gid g.right <;> simp_all
    refine ⟨wireRefClosed_not_usesGate hl hl_no, wireRefClosed_not_usesGate hr hr_no, ?_⟩
    have ih' := ih hrest (fun x hx => hno x (List.mem_cons_of_mem _ hx))
    apply gatesClosed_mono (fun _ h => h) _ ih'
    intro id hid
    simp only [List.filter_cons] at hid
    split at hid
    · exact hid
    · exact List.mem_cons_of_mem _ hid

theorem wireRefClosed_substGateOut {vars gids gids' : List Nat} {gid : Nat} {rep r : WireRef}
    (hrep : wireRefClosed vars gids' rep)
    (hsub : ∀ id, id ∈ gids → id ≠ gid → id ∈ gids')
    (hr : wireRefClosed vars gids r) :
    wireRefClosed vars gids' (if r == .gate gid then rep else r) := by
  by_cases heq : r == .gate gid
  · simp only [heq, ↓reduceIte]; exact hrep
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    cases r with
    | const _ => trivial
    | var u => exact hr
    | gate k =>
      dsimp [wireRefClosed] at hr ⊢
      apply hsub k hr
      intro hkg
      apply heq; simp [hkg]

theorem gatesClosed_map_substGateOut {vars gids gids' : List Nat} {gid : Nat} {rep : WireRef} {flip : Bool}
    (gs : List FlatGate)
    (hrep : wireRefClosed vars gids' rep)
    (hsub : ∀ id, id ∈ gids → id ≠ gid → id ∈ gids')
    (hgs : gatesClosed vars gids gs) :
    gatesClosed vars gids' (gs.map (substGateOut gid rep flip)) := by
  induction gs generalizing gids gids' with
  | nil => trivial
  | cons g rest ih =>
    rcases hgs with ⟨hl, hr, hrest⟩
    dsimp [List.map, gatesClosed, substGateOut]
    refine ⟨wireRefClosed_substGateOut hrep hsub hl,
            wireRefClosed_substGateOut hrep hsub hr, ?_⟩
    apply ih (gids' := g.gid :: gids') (wireRefClosed_mono (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) hrep) _ hrest
    intro id hid hne
    simp only [List.mem_cons] at hid ⊢
    rcases hid with rfl | hid'
    · exact Or.inl rfl
    · exact Or.inr (hsub id hid' hne)

theorem replaceGateWFlat_closed (F : WFlatDAG) (gsPre : List FlatGate) (g : FlatGate)
    (gsPost : List FlatGate) (rep : WireRef) (flip : Bool)
    (hsplit : F.gates = gsPre ++ g :: gsPost)
    (hrep : wireRefClosed (F.vars.map Prod.fst) (gsPre.reverse.map FlatGate.gid) rep)
    (hcl : WFlatClosed F) :
    WFlatClosed (replaceGateWFlat F gsPre g gsPost rep flip) := by
  have hgc := hcl.gates_closed
  rw [hsplit, gatesClosed_append] at hgc
  rcases hgc with ⟨hpre_cl, _, _, hpost_cl⟩
  have hgid_map : (gsPost.map (substGateOut g.gid rep flip)).map FlatGate.gid = gsPost.map FlatGate.gid := by
    rw [List.map_map]; apply List.map_congr_left; intro x _; rfl
  refine ⟨?_, ?_⟩
  · dsimp [replaceGateWFlat]
    rw [gatesClosed_append]
    refine ⟨hpre_cl, ?_⟩
    apply gatesClosed_map_substGateOut gsPost (wireRefClosed_mono (fun _ h => h) (fun id hid => by simpa using hid) hrep) _ hpost_cl
    intro id hid hne
    simp only [List.mem_cons, List.append_nil] at hid ⊢
    rcases hid with rfl | hid'
    · exact absurd rfl hne
    · exact hid'
  · dsimp [replaceGateWFlat, substOutWire]
    have ho := hcl.out_closed
    rw [hsplit, List.map_append, List.map_cons] at ho
    by_cases hfo : (F.out == .gate g.gid) = true
    · simp only [hfo, ↓reduceIte]
      apply wireRefClosed_mono (fun _ h => h) _ hrep
      intro id hid
      rw [List.map_append]
      exact List.mem_append_left _ (by simpa [List.map_reverse, List.mem_reverse] using hid)
    · simp only [hfo, ↓reduceIte]
      have hsub : ∀ id, id ∈ gsPre.map FlatGate.gid ++ g.gid :: gsPost.map FlatGate.gid → id ≠ g.gid →
          id ∈ (gsPre ++ gsPost.map (substGateOut g.gid rep flip)).map FlatGate.gid := by
        intro id hid hne
        rw [List.map_append, hgid_map]
        simp only [List.mem_append, List.mem_cons] at hid ⊢
        rcases hid with h1 | rfl | h2
        · exact Or.inl h1
        · exact absurd rfl hne
        · exact Or.inr h2
      cases hout : F.out with
      | const _ => trivial
      | var _ => rw [hout] at ho; exact ho
      | gate k =>
        rw [hout] at ho hfo
        dsimp [wireRefClosed] at ho ⊢
        exact hsub k ho (fun hk => hfo (by simp [hk]))

theorem simplifyStep_closed (F F' : WFlatDAG) (mul : Nat)
    (hstep : simplifyStep F = some (F', mul))
    (hwf : WFlatWF F) (hcl : WFlatClosed F) :
    WFlatClosed F' := by
  dsimp [simplifyStep] at hstep
  cases h1 : findDeadVarAux F.gates F.out [] F.vars with
  | some r1 =>
    rcases r1 with ⟨pre, ⟨v, w0, w1⟩, post⟩
    rw [h1] at hstep; cases hstep
    have hs := findDeadVarAux_spec F.gates F.out [] F.vars pre post (v, w0, w1) h1
    dsimp at hs
    have hsub : ∀ u, u ∈ (F.vars.map Prod.fst).filter (fun u => u != v) → u ∈ (pre ++ post).map Prod.fst := by
      intro u hu
      have ⟨hm, hne⟩ := List.mem_filter.mp hu
      rw [hs.1, List.map_append, List.map_cons] at hm
      rw [List.map_append]
      simp only [List.mem_append, List.mem_cons] at hm ⊢
      rcases hm with h1' | rfl | h2'
      · exact Or.inl h1'
      · simp at hne
      · exact Or.inr h2'
    exact ⟨gatesClosed_mono hsub (fun _ h => h) (gatesClosed_not_usesVar hcl.gates_closed hs.2.2),
           wireRefClosed_mono hsub (fun _ h => h) (wireRefClosed_not_usesVar hcl.out_closed hs.2.1)⟩
  | none =>
    rw [h1] at hstep
    cases h2 : findDeadGateAux F.out [] F.gates with
    | some r2 =>
      rcases r2 with ⟨gsPre, g, gsPost⟩
      rw [h2] at hstep; cases hstep
      have hs := findDeadGateAux_spec F.out [] F.gates gsPre gsPost g h2
      dsimp at hs
      exact replaceGateWFlat_closed F gsPre g gsPost (.const false) false hs.1 trivial hcl
    | none =>
      rw [h2] at hstep
      cases h3 : findConstUnaryGateAux [] F.gates with
      | some r3 =>
        rcases r3 with ⟨gsPre, g, gsPost, rep, flip⟩
        rw [h3] at hstep; cases hstep
        have hs := findConstUnaryGateAux_spec [] F.gates gsPre gsPost g rep flip h3
        dsimp at hs
        have hgc := hcl.gates_closed
        rw [hs.1, gatesClosed_append] at hgc
        have hrep : wireRefClosed (F.vars.map Prod.fst) (gsPre.reverse.map FlatGate.gid) rep := by
          have hcu := simplifyGateConstUnary_sound g rep flip hs.2
          rcases hcu.2 with ⟨b, rfl⟩ | rfl | rfl
          · trivial
          · simpa using hgc.2.1
          · simpa using hgc.2.2.1
        exact replaceGateWFlat_closed F gsPre g gsPost rep flip hs.1 hrep hcl
      | none =>
        rw [h3] at hstep
        cases h4 : findDeg1PairGateAux F.vars F.gates F.out [] F.gates with
        | some r4 =>
          rcases r4 with ⟨gsPre, g, gsPost, vx, wx0, wx1, vy, wy0, wy1⟩
          rw [h4] at hstep; cases hstep
          have hs := findDeg1PairGateAux_spec F.vars F.gates F.out [] F.gates gsPre gsPost g vx wx0 wx1 vy wy0 wy1 h4
          dsimp at hs
          rcases hs with ⟨hsplit, _, _, _, hout_x, hout_y, hno_xy, _, _⟩
          let vars' : List (Nat × Nat × Nat) :=
            (F.nextId, (pairWeights g.op wx0 wx1 wy0 wy1).1, (pairWeights g.op wx0 wx1 wy0 wy1).2) ::
              (F.vars.filter (fun p => p.1 != vx && p.1 != vy))
          have hsub_v : ∀ u, u ∈ ((F.vars.map Prod.fst).filter (fun u => u != vx)).filter (fun u => u != vy) →
              u ∈ vars'.map Prod.fst := by
            intro u hu
            have ⟨hu1, hne_y⟩ := List.mem_filter.mp hu
            have ⟨hu0, hne_x⟩ := List.mem_filter.mp hu1
            rcases List.mem_map.mp hu0 with ⟨p, hp, rfl⟩
            exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hne_x, hne_y]⟩, rfl⟩)
          have hgc := hcl.gates_closed
          rw [hsplit, gatesClosed_append] at hgc
          rcases hgc with ⟨hpre_cl, _, _, hpost_cl⟩
          have hpre_no_x : ∀ q ∈ gsPre, gateUsesVar vx q = false := fun q hq =>
            (hno_xy q (List.mem_append_left _ hq)).1
          have hpre_no_y : ∀ q ∈ gsPre, gateUsesVar vy q = false := fun q hq =>
            (hno_xy q (List.mem_append_left _ hq)).2
          have hpost_no_x : ∀ q ∈ gsPost, gateUsesVar vx q = false := fun q hq =>
            (hno_xy q (List.mem_append_right _ hq)).1
          have hpost_no_y : ∀ q ∈ gsPost, gateUsesVar vy q = false := fun q hq =>
            (hno_xy q (List.mem_append_right _ hq)).2
          have hpre_cl' : gatesClosed (vars'.map Prod.fst) [] gsPre :=
            gatesClosed_mono hsub_v (fun _ h => h)
              (gatesClosed_not_usesVar (gatesClosed_not_usesVar hpre_cl hpre_no_x) hpre_no_y)
          have hpost_cl' : gatesClosed (vars'.map Prod.fst) (g.gid :: gsPre.reverse.map FlatGate.gid ++ []) gsPost :=
            gatesClosed_mono hsub_v (fun _ h => h)
              (gatesClosed_not_usesVar (gatesClosed_not_usesVar hpost_cl hpost_no_x) hpost_no_y)
          have hrep : wireRefClosed (vars'.map Prod.fst) (gsPre.reverse.map FlatGate.gid) (.var F.nextId) := by
            dsimp [wireRefClosed, vars']; exact List.mem_cons_self
          have hgid_map : (gsPost.map (substGateOut g.gid (.var F.nextId) false)).map FlatGate.gid = gsPost.map FlatGate.gid := by
            rw [List.map_map]; apply List.map_congr_left; intro x _; rfl
          refine ⟨?_, ?_⟩
          · dsimp [replaceGateWFlat]
            rw [gatesClosed_append]
            refine ⟨hpre_cl', ?_⟩
            apply gatesClosed_map_substGateOut gsPost (wireRefClosed_mono (fun _ h => h) (fun id hid => by simpa using hid) hrep) _ hpost_cl'
            intro id hid hne
            simp only [List.mem_cons, List.append_nil] at hid ⊢
            rcases hid with rfl | hid'
            · exact absurd rfl hne
            · exact hid'
          · dsimp [replaceGateWFlat, substOutWire]
            have ho := wireRefClosed_mono hsub_v (fun _ h => h)
              (wireRefClosed_not_usesVar (wireRefClosed_not_usesVar hcl.out_closed hout_x) hout_y)
            rw [hsplit, List.map_append, List.map_cons] at ho
            by_cases hfo : (F.out == .gate g.gid) = true
            · simp only [hfo, ↓reduceIte, wireRefClosed]; exact List.mem_cons_self
            · simp only [hfo, ↓reduceIte]
              have hsub_g : ∀ id, id ∈ gsPre.map FlatGate.gid ++ g.gid :: gsPost.map FlatGate.gid → id ≠ g.gid →
                  id ∈ (gsPre ++ gsPost.map (substGateOut g.gid (.var F.nextId) false)).map FlatGate.gid := by
                intro id hid hne
                rw [List.map_append, hgid_map]
                simp only [List.mem_append, List.mem_cons] at hid ⊢
                rcases hid with h1' | rfl | h2'
                · exact Or.inl h1'
                · exact absurd rfl hne
                · exact Or.inr h2'
              cases hout : F.out with
              | const _ => trivial
              | var _ => rw [hout] at ho; exact ho
              | gate k =>
                rw [hout] at ho hfo
                dsimp [wireRefClosed] at ho ⊢
                exact hsub_g k ho (fun hk => hfo (by simp [hk]))
        | none =>
          rw [h4] at hstep
          cases h5 : findDeg1XorGateAux F.vars F.out [] F.gates with
          | some r5 =>
            rcases r5 with ⟨gsPre, g, gsPost, vx⟩
            rw [h5] at hstep; cases hstep
            have hs := findDeg1XorGateAux_spec F.vars F.out [] F.gates gsPre gsPost g vx h5
            dsimp at hs
            rcases hs.2.2.2.2.1 with ⟨w, hw⟩
            have hvx_mem : vx ∈ F.vars.map Prod.fst := by
              have hmem := List.mem_of_find?_eq_some hw
              exact List.mem_map.mpr ⟨(vx, w, w), hmem, rfl⟩
            exact replaceGateWFlat_closed F gsPre g gsPost (.var vx) false hs.1 hvx_mem hcl
          | none =>
            rw [h5] at hstep
            cases h6 : findFuseParentGateAux F.out [] F.gates with
            | some r6 =>
              rcases r6 with ⟨gsPre, g0, mid, g1, post', g1'⟩
              rw [h6] at hstep; cases hstep
              have hs := findFuseParentGateAux_spec F.out [] F.gates gsPre mid post' g0 g1 g1'
                (by simpa using hwf.gates_nodup) h6
              dsimp at hs
              have hfs := fuseGateOp_spec g0 g1 g1' hs.2.2.2.2
              have hgc := hcl.gates_closed
              rw [hs.1, gatesClosed_append] at hgc
              rcases hgc with ⟨hpre_cl, hg0_l, hg0_r, hmid_g1_cl⟩
              rw [gatesClosed_append] at hmid_g1_cl
              rcases hmid_g1_cl with ⟨hmid_cl, hg1_l, hg1_r, hpost_cl⟩
              refine ⟨?_, ?_⟩
              · dsimp only
                rw [List.append_assoc, gatesClosed_append]
                refine ⟨hpre_cl, ?_⟩
                rw [gatesClosed_append]
                refine ⟨?_, ?_, ?_, ?_⟩
                · apply gatesClosed_mono (fun _ h => h) _ (gatesClosed_not_usesGate hmid_cl hs.2.2.1)
                  intro id hid
                  simp only [List.mem_filter, List.mem_cons, List.append_nil] at hid ⊢
                  rcases hid with ⟨rfl | hid', hne⟩
                  · simp at hne
                  · exact hid'
                · rw [hfs.2.1]
                  exact wireRefClosed_mono (fun _ h => h) (fun id hid => by
                    simp only [List.reverse_append, List.map_append, List.append_nil, List.mem_append] at hid ⊢
                    exact Or.inr hid) hg0_l
                · rw [hfs.2.2.1]
                  exact wireRefClosed_mono (fun _ h => h) (fun id hid => by
                    simp only [List.reverse_append, List.map_append, List.append_nil, List.mem_append] at hid ⊢
                    exact Or.inr hid) hg0_r
                · apply gatesClosed_mono (fun _ h => h) _ (gatesClosed_not_usesGate hpost_cl hs.2.2.2.1)
                  intro id hid
                  simp only [List.mem_filter, List.mem_cons, List.mem_append, List.append_nil] at hid ⊢
                  rcases hid with ⟨rfl | h1' | rfl | h2', hne⟩
                  · exact Or.inl hfs.1.symm
                  · exact Or.inr (Or.inl h1')
                  · simp at hne
                  · exact Or.inr (Or.inr h2')
              · dsimp only
                have ho := wireRefClosed_not_usesGate hcl.out_closed hs.2.1
                apply wireRefClosed_mono (fun _ h => h) _ ho
                intro id hid
                have ⟨hm, hne⟩ := List.mem_filter.mp hid
                rw [hs.1, List.map_append, List.map_cons, List.map_append, List.map_cons] at hm
                rw [List.map_append, List.map_append, List.map_cons, hfs.1]
                simp only [List.mem_append, List.mem_cons] at hm ⊢
                rcases hm with h1' | rfl | h2' | rfl | h3'
                · exact Or.inl (Or.inl h1')
                · simp at hne
                · exact Or.inl (Or.inr h2')
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr h3')
            | none =>
              rw [h6] at hstep; cases hstep

theorem substWFlatVar_closed (F : WFlatDAG) (v : Nat) (b : Bool) (hcl : WFlatClosed F) :
    WFlatClosed (substWFlatVar F v b) := by
  have href : ∀ (gids : List Nat) (r : WireRef),
      wireRefClosed (F.vars.map Prod.fst) gids r →
      wireRefClosed ((F.vars.filter (fun p => p.1 != v)).map Prod.fst) gids (substRef v b r) := by
    intro gids r hr
    cases r with
    | const _ => trivial
    | gate _ => exact hr
    | var u =>
      dsimp [substRef]
      by_cases huv : u == v
      · simp only [huv, ↓reduceIte, wireRefClosed]
      · simp only [huv, Bool.false_eq_true, ↓reduceIte, wireRefClosed]
        dsimp [wireRefClosed] at hr
        rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
        exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [bne, huv]⟩, rfl⟩
  have hgs : ∀ (gs : List FlatGate) (gids : List Nat),
      gatesClosed (F.vars.map Prod.fst) gids gs →
      gatesClosed ((F.vars.filter (fun p => p.1 != v)).map Prod.fst) gids (gs.map (substGate v b)) := by
    intro gs; induction gs with
    | nil => intro _ _; trivial
    | cons g rest ih =>
      intro gids ⟨hl, hr, hrest⟩
      dsimp [List.map, gatesClosed, substGate]
      exact ⟨href gids g.left hl, href gids g.right hr, ih (g.gid :: gids) hrest⟩
  have hgid_map : (F.gates.map (substGate v b)).map FlatGate.gid = F.gates.map FlatGate.gid := by
    rw [List.map_map]; apply List.map_congr_left; intro x _; rfl
  refine ⟨?_, ?_⟩
  · dsimp [substWFlatVar]; exact hgs F.gates [] hcl.gates_closed
  · dsimp [substWFlatVar]; rw [hgid_map]; exact href (F.gates.map FlatGate.gid) F.out hcl.out_closed

theorem substAffineWFlat_closed (F : WFlatDAG) (vx vy wx0 wx1 : Nat) (c : Bool)
    (hne : vx ≠ vy) (hvy : vy ∈ F.vars.map Prod.fst) (hcl : WFlatClosed F) :
    WFlatClosed (substAffineWFlat F vx vy wx0 wx1 c) := by
  have hvars_eq := updateAffineWeights_map_fst vx vy wx0 wx1 c hne F.vars
  have hvy' : vy ∈ (updateAffineWeights vx vy wx0 wx1 c F.vars).map Prod.fst := by
    rw [hvars_eq]
    rcases List.mem_map.mp hvy with ⟨p, hp, rfl⟩
    exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [bne, beq_false_of_ne hne.symm]⟩, rfl⟩
  have href : ∀ (gids : List Nat) (r : WireRef),
      wireRefClosed (F.vars.map Prod.fst) gids r →
      wireRefClosed ((updateAffineWeights vx vy wx0 wx1 c F.vars).map Prod.fst) gids (substAffineRef vx vy r) := by
    intro gids r hr
    cases r with
    | const _ => trivial
    | gate _ => exact hr
    | var u =>
      dsimp [substAffineRef]
      by_cases hux : u == vx
      · simp only [hux, ↓reduceIte, wireRefClosed]; exact hvy'
      · simp only [hux, Bool.false_eq_true, ↓reduceIte, wireRefClosed]
        rw [hvars_eq]
        dsimp [wireRefClosed] at hr
        rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
        exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [bne, hux]⟩, rfl⟩
  have hgs : ∀ (gs : List FlatGate) (gids : List Nat),
      gatesClosed (F.vars.map Prod.fst) gids gs →
      gatesClosed ((updateAffineWeights vx vy wx0 wx1 c F.vars).map Prod.fst) gids (gs.map (substAffineGate vx vy c)) := by
    intro gs; induction gs with
    | nil => intro _ _; trivial
    | cons g rest ih =>
      intro gids ⟨hl, hr, hrest⟩
      dsimp [List.map, gatesClosed, substAffineGate]
      exact ⟨href gids g.left hl, href gids g.right hr, ih (g.gid :: gids) hrest⟩
  have hgid_map : (F.gates.map (substAffineGate vx vy c)).map FlatGate.gid = F.gates.map FlatGate.gid := by
    rw [List.map_map]; apply List.map_congr_left; intro x _; rfl
  refine ⟨?_, ?_⟩
  · dsimp [substAffineWFlat]; exact hgs F.gates [] hcl.gates_closed
  · dsimp [substAffineWFlat]; rw [hgid_map]; exact href (F.gates.map FlatGate.gid) F.out hcl.out_closed

theorem drainRule3_closed :
    ∀ (k : Nat) (F : WFlatDAG),
      WFlatWF F → WFlatClosed F → WFlatClosed (drainRule3 k F)
  | 0, _, _, hcl => hcl
  | k + 1, F, hwf, hcl => by
    dsimp [drainRule3]
    cases h3 : findConstUnaryGateAux [] F.gates with
    | none => exact hcl
    | some r =>
      rcases r with ⟨gsPre, g, gsPost, rep, flip⟩
      have hs := findConstUnaryGateAux_spec [] F.gates gsPre gsPost g rep flip h3
      dsimp at hs
      have hr3 := rule3_sound F gsPre g gsPost rep flip hs.1 hs.2 hwf
      have hgc := hcl.gates_closed
      rw [hs.1, gatesClosed_append] at hgc
      have hrep : wireRefClosed (F.vars.map Prod.fst) (gsPre.reverse.map FlatGate.gid) rep := by
        have hcu := simplifyGateConstUnary_sound g rep flip hs.2
        rcases hcu.2 with ⟨b, rfl⟩ | rfl | rfl
        · trivial
        · simpa using hgc.2.1
        · simpa using hgc.2.2.1
      exact drainRule3_closed k (replaceGateWFlat F gsPre g gsPost rep flip) hr3.1
        (replaceGateWFlat_closed F gsPre g gsPost rep flip hs.1 hrep hcl)

/-! ### 8. `drainRule3` Exact Measure Drop Lemmas & Boolean Op Classification -/

def hasConstInput (g : FlatGate) : Prop :=
  (∃ b, g.left = .const b) ∨ (∃ b, g.right = .const b)

theorem simplifyGateConstUnary_of_hasConstInput (g : FlatGate) (h : hasConstInput g) :
    simplifyGateConstUnary g ≠ none := by
  rcases h with ⟨b, hl⟩ | ⟨b, hr⟩
  · exact simplifyGateConstUnary_of_const_left g b hl
  · exact simplifyGateConstUnary_of_const_right g b hr

theorem hasConstInput_substGateOut (gid : Nat) (rep : WireRef) (flip : Bool) (g : FlatGate)
    (h : hasConstInput g) :
    hasConstInput (substGateOut gid rep flip g) := by
  rcases h with ⟨b, hl⟩ | ⟨b, hr⟩
  · left; exists b; dsimp [substGateOut]; rw [hl]; rfl
  · right; exists b; dsimp [substGateOut]; rw [hr]; rfl

theorem hasConstInput_substGateOut_of_usesGate (gid : Nat) (b : Bool) (flip : Bool) (g : FlatGate)
    (h : gateUsesGate gid g = true) :
    hasConstInput (substGateOut gid (.const b) flip g) := by
  dsimp [gateUsesGate] at h
  rcases Bool.or_eq_true_iff.mp h with hl | hr
  · left; exists b
    cases hgl : g.left with
    | const _ => rw [hgl] at hl; cases hl
    | var _ => rw [hgl] at hl; cases hl
    | gate k =>
      rw [hgl] at hl; dsimp [wireRefUsesGate] at hl
      have hk : k = gid := beq_iff_eq.mp hl
      dsimp [substGateOut]; rw [hgl, hk]; simp
  · right; exists b
    cases hgr : g.right with
    | const _ => rw [hgr] at hr; cases hr
    | var _ => rw [hgr] at hr; cases hr
    | gate k =>
      rw [hgr] at hr; dsimp [wireRefUsesGate] at hr
      have hk : k = gid := beq_iff_eq.mp hr
      dsimp [substGateOut]; rw [hgr, hk]; simp

theorem hasConstInput_substGate_of_usesVar (v : Nat) (b : Bool) (g : FlatGate)
    (h : gateUsesVar v g = true) :
    hasConstInput (substGate v b g) := by
  dsimp [gateUsesVar] at h
  rcases Bool.or_eq_true_iff.mp h with hl | hr
  · left; exists b
    cases hgl : g.left with
    | const _ => rw [hgl] at hl; cases hl
    | gate _ => rw [hgl] at hl; cases hl
    | var u =>
      rw [hgl] at hl; dsimp [wireRefUsesVar] at hl
      have hu : u = v := beq_iff_eq.mp hl
      dsimp [substGate, substRef]; rw [hgl, hu]; simp
  · right; exists b
    cases hgr : g.right with
    | const _ => rw [hgr] at hr; cases hr
    | gate _ => rw [hgr] at hr; cases hr
    | var u =>
      rw [hgr] at hr; dsimp [wireRefUsesVar] at hr
      have hu : u = v := beq_iff_eq.mp hr
      dsimp [substGate, substRef]; rw [hgr, hu]; simp

theorem findConstUnaryGateAux_ne_none_of_mem :
    ∀ (pre post : List FlatGate) (g : FlatGate),
      g ∈ post → simplifyGateConstUnary g ≠ none → findConstUnaryGateAux pre post ≠ none
  | _, [], _, hm, _ => by cases hm
  | pre, q :: qs, g, hm, hne => by
    dsimp [findConstUnaryGateAux]
    cases hq : simplifyGateConstUnary q with
    | some _ => simp
    | none =>
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact absurd hq hne
      · exact findConstUnaryGateAux_ne_none_of_mem (q :: pre) qs g hm' hne

theorem list_all_false_exists {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.all p = false → ∃ x ∈ xs, p x = false
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.all_cons] at h
    cases hpx : p x
    · exact ⟨x, List.mem_cons_self, hpx⟩
    · rw [hpx, Bool.true_and] at h
      rcases list_all_false_exists p xs h with ⟨y, hy, hpy⟩
      exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩

theorem findDeadGateAux_none_implies (out : WireRef) :
    ∀ (pre post : List FlatGate),
      findDeadGateAux out pre post = none →
      ∀ (p1 s1 : List FlatGate) (g : FlatGate),
        post = p1 ++ g :: s1 →
        out = .gate g.gid ∨ ∃ g' ∈ s1, gateUsesGate g.gid g' = true
  | _, [], _, p1, _, _, hsplit => by
    cases p1 <;> simp at hsplit
  | pre, q :: qs, hnone, p1, s1, g, hsplit => by
    dsimp [findDeadGateAux] at hnone
    by_cases hdead : (!(wireRefUsesGate q.gid out) && qs.all (fun g' => !(gateUsesGate q.gid g'))) = true
    · simp only [hdead, ↓reduceIte] at hnone; cases hnone
    · simp only [hdead, ↓reduceIte] at hnone
      cases p1 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hsplit
        rcases hsplit with ⟨rfl, rfl⟩
        by_cases ho : wireRefUsesGate q.gid out = true
        · left
          cases hout : out with
          | const _ => rw [hout] at ho; cases ho
          | var _ => rw [hout] at ho; cases ho
          | gate k =>
            rw [hout] at ho; dsimp [wireRefUsesGate] at ho
            exact congrArg WireRef.gate (beq_iff_eq.mp ho)
        · right
          have ho_f : wireRefUsesGate q.gid out = false := Bool.eq_false_iff.mpr ho
          have hall_f : qs.all (fun g' => !(gateUsesGate q.gid g')) = false := by
            cases ha : qs.all (fun g' => !(gateUsesGate q.gid g'))
            · rfl
            · exfalso; apply hdead; simp [ho_f, ha]
          rcases list_all_false_exists _ qs hall_f with ⟨g', hg', hng'⟩
          exact ⟨g', hg', by cases h : gateUsesGate q.gid g' <;> simp_all⟩
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at hsplit
        exact findDeadGateAux_none_implies out (q :: pre) qs hnone ys s1 g hsplit.2

theorem drainRule3_const_out :
    ∀ (k : Nat) (F : WFlatDAG) (b : Bool),
      F.out = .const b → (drainRule3 k F).out = .const b
  | 0, _, _, ho => ho
  | k + 1, F, b, ho => by
    dsimp [drainRule3]
    cases h3 : findConstUnaryGateAux [] F.gates with
    | none => exact ho
    | some r =>
      rcases r with ⟨gsPre, g, gsPost, rep, flip⟩
      apply drainRule3_const_out k (replaceGateWFlat F gsPre g gsPost rep flip) b
      dsimp [replaceGateWFlat, substOutWire]
      rw [ho]; rfl

theorem drainRule3_step_drop (k : Nat) (F : WFlatDAG) (hwf : WFlatWF F) (hflt : WFlatRefsLt F)
    (g : FlatGate) (hg : g ∈ F.gates) (hc : hasConstInput g) :
    wFlatMu (drainRule3 (k + 1) F) + 8 ≤ wFlatMu F := by
  dsimp [drainRule3]
  cases h3 : findConstUnaryGateAux [] F.gates with
  | none =>
    exact absurd h3 (findConstUnaryGateAux_ne_none_of_mem [] F.gates g hg (simplifyGateConstUnary_of_hasConstInput g hc))
  | some r =>
    rcases r with ⟨gsPre, g2, gsPost, rep, flip⟩
    dsimp only
    have hs := findConstUnaryGateAux_spec [] F.gates gsPre gsPost g2 rep flip h3
    dsimp at hs
    have hr3 := rule3_sound F gsPre g2 gsPost rep flip hs.1 hs.2 hwf
    have hflt' : WFlatRefsLt (replaceGateWFlat F gsPre g2 gsPost rep flip) := by
      apply replaceGateWFlat_refsLt F gsPre g2 gsPost rep flip F.nextId hs.1 (Nat.le_refl _) _ hflt
      intro u hu
      have hcu := simplifyGateConstUnary_sound g2 rep flip hs.2
      rcases hcu.2 with ⟨b, rfl⟩ | rfl | rfl
      · rfl
      · have hg_mem : g2 ∈ F.gates := by rw [hs.1]; exact List.mem_append_right _ List.mem_cons_self
        have hg_no := (hflt u hu).2 g2 hg_mem
        dsimp [gateUsesVar] at hg_no; cases h : wireRefUsesVar u g2.left <;> simp_all
      · have hg_mem : g2 ∈ F.gates := by rw [hs.1]; exact List.mem_append_right _ List.mem_cons_self
        have hg_no := (hflt u hu).2 g2 hg_mem
        dsimp [gateUsesVar] at hg_no; cases h : wireRefUsesVar u g2.right <;> simp_all
    have hd := drainRule3_sound k (replaceGateWFlat F gsPre g2 gsPost rep flip) hr3.1 hflt'
    have h1 := hr3.2.2; have h2 := hd.2.2.2
    omega

theorem list_split_unique_gid {gsPre1 gsPost1 gsPre2 gsPost2 : List FlatGate} {g1 g2 : FlatGate}
    (heq : gsPre1 ++ g1 :: gsPost1 = gsPre2 ++ g2 :: gsPost2)
    (hnd : ((gsPre1 ++ g1 :: gsPost1).map FlatGate.gid).Nodup)
    (hgid : g1.gid = g2.gid) :
    gsPre1 = gsPre2 ∧ g1 = g2 ∧ gsPost1 = gsPost2 := by
  induction gsPre1 generalizing gsPre2 with
  | nil =>
    cases gsPre2 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact ⟨rfl, heq.1, heq.2⟩
    | cons x xs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      simp only [List.nil_append, List.map_cons] at hnd
      have hnot := (List.nodup_cons.mp hnd).1
      have hmem : g2.gid ∈ gsPost1.map FlatGate.gid := by
        rw [htail, List.map_append]; exact List.mem_append_right _ List.mem_cons_self
      rw [← hgid] at hmem
      exact absurd hmem hnot
  | cons y ys ih =>
    cases gsPre2 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      simp only [List.cons_append, List.map_cons] at hnd
      have hnot := (List.nodup_cons.mp hnd).1
      have hmem : g1.gid ∈ (ys ++ g1 :: gsPost1).map FlatGate.gid := by
        rw [List.map_append]; exact List.mem_append_right _ List.mem_cons_self
      rw [hgid] at hmem
      exact absurd hmem hnot
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      simp only [List.cons_append, List.map_cons] at hnd
      have ⟨h1, h2, h3⟩ := ih htail (List.nodup_cons.mp hnd).2
      exact ⟨congrArg (y :: ·) h1, h2, h3⟩

theorem gate_survives_replaceGate (F : WFlatDAG) (gsPre gsPost : List FlatGate) (g2 : FlatGate)
    (rep : WireRef) (flip : Bool) (hsplit : F.gates = gsPre ++ g2 :: gsPost)
    (g1 : FlatGate) (hg1 : g1 ∈ F.gates) (hne : g1.gid ≠ g2.gid) (hc1 : hasConstInput g1) :
    ∃ g1' ∈ (replaceGateWFlat F gsPre g2 gsPost rep flip).gates, hasConstInput g1' := by
  rw [hsplit] at hg1
  dsimp [replaceGateWFlat]
  rcases List.mem_append.mp hg1 with hpre | htail
  · exact ⟨g1, List.mem_append_left _ hpre, hc1⟩
  · rcases List.mem_cons.mp htail with rfl | hpost
    · exact absurd rfl hne
    · exact ⟨substGateOut g2.gid rep flip g1,
        List.mem_append_right _ (List.mem_map.mpr ⟨g1, hpost, rfl⟩),
        hasConstInput_substGateOut g2.gid rep flip g1 hc1⟩

theorem drainRule3_two_const_drop (F : WFlatDAG) (hwf : WFlatWF F) (hflt : WFlatRefsLt F)
    (g1 g2 : FlatGate) (hg1 : g1 ∈ F.gates) (hg2 : g2 ∈ F.gates)
    (hne : g1.gid ≠ g2.gid) (hc1 : hasConstInput g1) (hc2 : hasConstInput g2) :
    wFlatMu (drainRule3 2 F) + 16 ≤ wFlatMu F := by
  dsimp [drainRule3]
  cases h3 : findConstUnaryGateAux [] F.gates with
  | none =>
    exact absurd h3 (findConstUnaryGateAux_ne_none_of_mem [] F.gates g1 hg1 (simplifyGateConstUnary_of_hasConstInput g1 hc1))
  | some r =>
    rcases r with ⟨gsPre, gx, gsPost, rep, flip⟩
    dsimp only
    have hs := findConstUnaryGateAux_spec [] F.gates gsPre gsPost gx rep flip h3
    dsimp at hs
    have hr3 := rule3_sound F gsPre gx gsPost rep flip hs.1 hs.2 hwf
    have hflt' : WFlatRefsLt (replaceGateWFlat F gsPre gx gsPost rep flip) := by
      apply replaceGateWFlat_refsLt F gsPre gx gsPost rep flip F.nextId hs.1 (Nat.le_refl _) _ hflt
      intro u hu
      have hcu := simplifyGateConstUnary_sound gx rep flip hs.2
      rcases hcu.2 with ⟨b, rfl⟩ | rfl | rfl
      · rfl
      · have hg_mem : gx ∈ F.gates := by rw [hs.1]; exact List.mem_append_right _ List.mem_cons_self
        have hg_no := (hflt u hu).2 gx hg_mem
        dsimp [gateUsesVar] at hg_no; cases h : wireRefUsesVar u gx.left <;> simp_all
      · have hg_mem : gx ∈ F.gates := by rw [hs.1]; exact List.mem_append_right _ List.mem_cons_self
        have hg_no := (hflt u hu).2 gx hg_mem
        dsimp [gateUsesVar] at hg_no; cases h : wireRefUsesVar u gx.right <;> simp_all
    have hsurv : ∃ gy ∈ (replaceGateWFlat F gsPre gx gsPost rep flip).gates, hasConstInput gy := by
      by_cases h1x : g1.gid = gx.gid
      · have h2x : g2.gid ≠ gx.gid := fun h => hne (h1x.trans h.symm)
        exact gate_survives_replaceGate F gsPre gsPost gx rep flip hs.1 g2 hg2 h2x hc2
      · exact gate_survives_replaceGate F gsPre gsPost gx rep flip hs.1 g1 hg1 h1x hc1
    rcases hsurv with ⟨gy, hgy, hcy⟩
    have hstep2 := drainRule3_step_drop 0 (replaceGateWFlat F gsPre gx gsPost rep flip) hr3.1 hflt' gy hgy hcy
    dsimp [drainRule3] at hstep2
    have h1 := hr3.2.2
    omega

theorem drainRule3_xor_gate_drop (F : WFlatDAG) (hwf : WFlatWF F) (hflt : WFlatRefsLt F)
    (g1 : FlatGate) (hg1 : g1 ∈ F.gates) (hc1 : hasConstInput g1) (hxor : isAndType g1.op = false) :
    wFlatMu (drainRule3 2 F) + 9 ≤ wFlatMu F := by
  dsimp [drainRule3]
  cases h3 : findConstUnaryGateAux [] F.gates with
  | none =>
    exact absurd h3 (findConstUnaryGateAux_ne_none_of_mem [] F.gates g1 hg1 (simplifyGateConstUnary_of_hasConstInput g1 hc1))
  | some r =>
    rcases r with ⟨gsPre, gx, gsPost, rep, flip⟩
    dsimp only
    have hs := findConstUnaryGateAux_spec [] F.gates gsPre gsPost gx rep flip h3
    dsimp at hs
    have hr3 := rule3_sound F gsPre gx gsPost rep flip hs.1 hs.2 hwf
    have hflt' : WFlatRefsLt (replaceGateWFlat F gsPre gx gsPost rep flip) := by
      apply replaceGateWFlat_refsLt F gsPre gx gsPost rep flip F.nextId hs.1 (Nat.le_refl _) _ hflt
      intro u hu
      have hcu := simplifyGateConstUnary_sound gx rep flip hs.2
      rcases hcu.2 with ⟨b, rfl⟩ | rfl | rfl
      · rfl
      · have hg_mem : gx ∈ F.gates := by rw [hs.1]; exact List.mem_append_right _ List.mem_cons_self
        have hg_no := (hflt u hu).2 gx hg_mem
        dsimp [gateUsesVar] at hg_no; cases h : wireRefUsesVar u gx.left <;> simp_all
      · have hg_mem : gx ∈ F.gates := by rw [hs.1]; exact List.mem_append_right _ List.mem_cons_self
        have hg_no := (hflt u hu).2 gx hg_mem
        dsimp [gateUsesVar] at hg_no; cases h : wireRefUsesVar u gx.right <;> simp_all
    by_cases h1x : g1.gid = gx.gid
    · have hg1_eq : g1 = gx := by
        rcases List.append_of_mem hg1 with ⟨p1, s1, hsp1⟩
        exact (list_split_unique_gid (hsp1.symm.trans hs.1) (hsp1 ▸ hwf.gates_nodup) h1x).2.1
      subst hg1_eq
      have hmu1 := replaceGateWFlat_mu F gsPre g1 gsPost rep flip hs.1
      rw [hxor] at hmu1
      have hd := drainRule3_sound 1 (replaceGateWFlat F gsPre g1 gsPost rep flip) hr3.1 hflt'
      have h2 := hd.2.2.2
      dsimp [drainRule3] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at hmu1
      omega
    · rcases gate_survives_replaceGate F gsPre gsPost gx rep flip hs.1 g1 hg1 h1x hc1 with ⟨gy, hgy, hcy⟩
      have hstep2 := drainRule3_step_drop 0 (replaceGateWFlat F gsPre gx gsPost rep flip) hr3.1 hflt' gy hgy hcy
      dsimp [drainRule3] at hstep2
      have h1 := hr3.2.2
      omega

theorem drainRule3_one_gate_forcing_drop (F : WFlatDAG) (hwf : WFlatWF F) (hflt : WFlatRefsLt F)
    (pre1 post1 : List FlatGate) (g1 : FlatGate) (c1 : Bool)
    (hsplit1 : F.gates = pre1 ++ g1 :: post1)
    (hc1 : hasConstInput g1)
    (hsimp1 : simplifyGateConstUnary g1 = some (.const c1, false))
    (hlive : F.out = .gate g1.gid ∨ ∃ g3 ∈ post1, gateUsesGate g1.gid g3 = true) :
    (∃ b, (drainRule3 2 F).out = .const b) ∨ wFlatMu (drainRule3 2 F) + 16 ≤ wFlatMu F := by
  have hg1 : g1 ∈ F.gates := by rw [hsplit1]; exact List.mem_append_right _ List.mem_cons_self
  dsimp [drainRule3]
  cases h3 : findConstUnaryGateAux [] F.gates with
  | none =>
    exact absurd h3 (findConstUnaryGateAux_ne_none_of_mem [] F.gates g1 hg1 (simplifyGateConstUnary_of_hasConstInput g1 hc1))
  | some r =>
    rcases r with ⟨gsPre, gx, gsPost, rep, flip⟩
    dsimp only
    have hs := findConstUnaryGateAux_spec [] F.gates gsPre gsPost gx rep flip h3
    dsimp at hs
    have hr3 := rule3_sound F gsPre gx gsPost rep flip hs.1 hs.2 hwf
    have hflt' : WFlatRefsLt (replaceGateWFlat F gsPre gx gsPost rep flip) := by
      apply replaceGateWFlat_refsLt F gsPre gx gsPost rep flip F.nextId hs.1 (Nat.le_refl _) _ hflt
      intro u hu
      have hcu := simplifyGateConstUnary_sound gx rep flip hs.2
      rcases hcu.2 with ⟨b, rfl⟩ | rfl | rfl
      · rfl
      · have hg_mem : gx ∈ F.gates := by rw [hs.1]; exact List.mem_append_right _ List.mem_cons_self
        have hg_no := (hflt u hu).2 gx hg_mem
        dsimp [gateUsesVar] at hg_no; cases h : wireRefUsesVar u gx.left <;> simp_all
      · have hg_mem : gx ∈ F.gates := by rw [hs.1]; exact List.mem_append_right _ List.mem_cons_self
        have hg_no := (hflt u hu).2 gx hg_mem
        dsimp [gateUsesVar] at hg_no; cases h : wireRefUsesVar u gx.right <;> simp_all
    by_cases h1x : g1.gid = gx.gid
    · have ⟨hpre_eq, hg_eq, hpost_eq⟩ :=
        list_split_unique_gid (hsplit1.symm.trans hs.1) (hsplit1 ▸ hwf.gates_nodup) h1x
      subst hg_eq; subst hpre_eq; subst hpost_eq
      have hrep_eq := hs.2.symm.trans hsimp1
      simp only [Option.some.injEq, Prod.mk.injEq] at hrep_eq
      rcases hrep_eq with ⟨rfl, rfl⟩
      rcases hlive with hout | ⟨g3, hg3, huse3⟩
      · left; exists c1
        have hco := drainRule3_const_out 1 (replaceGateWFlat F pre1 g1 post1 (.const c1) false) c1 (by
          dsimp [replaceGateWFlat, substOutWire]; rw [hout]; simp)
        dsimp [drainRule3] at hco
        exact hco
      · right
        have hstep2 := drainRule3_step_drop 0 (replaceGateWFlat F pre1 g1 post1 (.const c1) false) hr3.1 hflt'
          (substGateOut g1.gid (.const c1) false g3)
          (List.mem_append_right _ (List.mem_map.mpr ⟨g3, hg3, rfl⟩))
          (hasConstInput_substGateOut_of_usesGate g1.gid c1 false g3 huse3)
        dsimp [drainRule3] at hstep2
        have h1 := hr3.2.2
        omega
    · right
      rcases gate_survives_replaceGate F gsPre gsPost gx rep flip hs.1 g1 hg1 h1x hc1 with ⟨gy, hgy, hcy⟩
      have hstep2 := drainRule3_step_drop 0 (replaceGateWFlat F gsPre gx gsPost rep flip) hr3.1 hflt' gy hgy hcy
      dsimp [drainRule3] at hstep2
      have h1 := hr3.2.2
      omega

/-! ### 9. Boolean Op Forcing Lemmas, Case 1 (`AND`) & Case 2 (`XOR`) Drop Theorems -/

theorem arith_step_18_26_local :
    28 ^ 18 * 29 ^ 26 + 28 ^ 26 * 29 ^ 18 ≤ 29 ^ (18 + 26) := by decide

theorem arith_step_20_20_local :
    28 ^ 20 * 29 ^ 20 + 28 ^ 20 * 29 ^ 20 ≤ 29 ^ (20 + 20) := by decide

theorem arith_step_19_27_local :
    28 ^ 19 * 29 ^ 27 + 28 ^ 27 * 29 ^ 19 ≤ 29 ^ (19 + 27) := by decide

theorem combine_branch_both_leaf_one (μ : Nat) :
    28 ^ μ * (1 + 1) ≤ 2 * 29 ^ μ := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) μ)

theorem const_const_simplify (g : FlatGate) (b1 b2 : Bool)
    (hl : g.left = .const b1) (hr : g.right = .const b2) :
    ∃ c, simplifyGateConstUnary g = some (.const c, false) := by
  dsimp [simplifyGateConstUnary]
  rw [hl, hr]
  split
  · exact ⟨g.op false false, rfl⟩
  · exact ⟨g.op b1 b2, rfl⟩

theorem and_op_forcing_left (op : Bool → Bool → Bool) (hand : isAndType op = true) :
    ∃ bf : Bool, ∀ (gid : Nat) (fl : Bool) (r : WireRef),
      ∃ c0, simplifyGateConstUnary
        ⟨gid, fun a b => op a (xor b fl), .const bf, r⟩ = some (.const c0, false) := by
  have h16 : ∃ bf : Bool, op bf false = op bf true := by
    cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    simp only [isAndType, h00, h01, h10, h11] at hand <;>
    first | contradiction | exact ⟨false, h00.trans h01.symm⟩ | exact ⟨true, h10.trans h11.symm⟩
  rcases h16 with ⟨bf, hbf⟩
  refine ⟨bf, fun gid fl r => ?_⟩
  dsimp [simplifyGateConstUnary]
  split
  · exact ⟨op false (xor false fl), rfl⟩
  · cases r with
    | const b2 => exact ⟨op bf (xor b2 fl), rfl⟩
    | var _ =>
      dsimp only
      cases fl <;> simp [hbf]
    | gate _ =>
      dsimp only
      cases fl <;> simp [hbf]

theorem and_op_forcing_right (op : Bool → Bool → Bool) (hand : isAndType op = true) :
    ∃ bf : Bool, ∀ (gid : Nat) (fl : Bool) (l : WireRef),
      ∃ c0, simplifyGateConstUnary
        ⟨gid, fun a b => op (xor a fl) b, l, .const bf⟩ = some (.const c0, false) := by
  have h16 : ∃ bf : Bool, op false bf = op true bf := by
    cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    simp only [isAndType, h00, h01, h10, h11] at hand <;>
    first | contradiction | exact ⟨false, h00.trans h10.symm⟩ | exact ⟨true, h01.trans h11.symm⟩
  rcases h16 with ⟨bf, hbf⟩
  refine ⟨bf, fun gid fl l => ?_⟩
  dsimp [simplifyGateConstUnary]
  split
  · exact ⟨op (xor false fl) false, rfl⟩
  · cases l with
    | const b1 => exact ⟨op (xor b1 fl) bf, rfl⟩
    | var _ =>
      dsimp only
      cases fl <;> simp [hbf]
    | gate _ =>
      dsimp only
      cases fl <;> simp [hbf]

theorem xor_op_affine_opposite (g0 : FlatGate) (vx vy : Nat) (hne : vx ≠ vy)
    (hxor : isAndType g0.op = false) (hno3 : simplifyGateConstUnary g0 = none)
    (hl : g0.left = .var vx) (hr : g0.right = .var vy) :
    ∃ c0 : Bool,
      simplifyGateConstUnary (substAffineGate vx vy false g0) = some (.const c0, false) ∧
      simplifyGateConstUnary (substAffineGate vx vy true g0) = some (.const (!c0), false) := by
  have h16 : (g0.op false false == g0.op true true) = true ∧
             (g0.op true false == g0.op false true) = true ∧
             g0.op true false = !(g0.op false false) ∧
             g0.op false true = !(g0.op false false) := by
    dsimp [simplifyGateConstUnary] at hno3
    rw [hl, hr] at hno3
    have hne_ref : (WireRef.var vx == WireRef.var vy) = false := by
      cases h : (WireRef.var vx == WireRef.var vy)
      · rfl
      · simp [beq_iff_eq] at h; exact absurd h hne
    cases h00 : g0.op false false <;> cases h01 : g0.op false true <;>
    cases h10 : g0.op true false <;> cases h11 : g0.op true true <;>
    simp only [isAndType, h00, h01, h10, h11, hne_ref] at hxor hno3 <;>
    first | contradiction | decide
  rcases h16 with ⟨h0, h1, h2, h3⟩
  refine ⟨g0.op false false, ?_, ?_⟩
  · dsimp [substAffineGate, substAffineRef, simplifyGateConstUnary]
    rw [hl, hr]
    simp [beq_self_eq_true, beq_false_of_ne hne.symm, h0, h2, h3]
  · dsimp [substAffineGate, substAffineRef, simplifyGateConstUnary]
    rw [hl, hr]
    simp [beq_self_eq_true, beq_false_of_ne hne.symm, h0, h1, h2, h3]

theorem b2WeightedLocal6UncondAux_of_const_out (fuel : Nat) (F : WFlatDAG) (b : Bool)
    (hout : F.out = .const b) :
    (b2WeightedLocal6UncondAux fuel F).leaves = 1 := by
  cases fuel with
  | zero => dsimp [b2WeightedLocal6UncondAux, baseOutCount]; rw [hout]
  | succ f => dsimp [b2WeightedLocal6UncondAux, baseOutCount]; rw [hout]

/-- Case 1 (`isAndType g0.op = true`):
    Branching on `v` (chosen to appear in `rest`) drops `≥ 18` on BOTH branches,
    and on the forcing branch either collapses `out` to `.const _` (`leaves = 1`)
    or drops `≥ 26`. -/
theorem case1_and_branch_drops (F : WFlatDAG) (g0 : FlatGate) (rest : List FlatGate)
    (vx vy wx0 wx1 : Nat)
    (hb : baseOutCount F = none)
    (hs : simplifyStep F = none)
    (hwf : WFlatWF F) (hflt : WFlatRefsLt F)
    (hgates : F.gates = g0 :: rest)
    (hl : g0.left = .var vx) (hr : g0.right = .var vy) (hne : vx ≠ vy)
    (hfx : F.vars.find? (fun p => p.1 == vx) = some (vx, wx0, wx1))
    (hfy : ∃ wy0 wy1, F.vars.find? (fun p => p.1 == vy) = some (vy, wy0, wy1))
    (hand : isAndType g0.op = true) :
    let v := if rest.any (fun g => gateUsesVar vx g) then vx else vy
    let F0 := drainRule3 3 (substWFlatVar F v false)
    let F1 := drainRule3 3 (substWFlatVar F v true)
    (wFlatMu F0 + 18 ≤ wFlatMu F ∧ wFlatMu F1 + 18 ≤ wFlatMu F) ∧
    (((∃ b, F0.out = .const b) ∨ wFlatMu F0 + 26 ≤ wFlatMu F) ∨
     ((∃ b, F1.out = .const b) ∨ wFlatMu F1 + 26 ≤ wFlatMu F)) := by
  -- Extract `findDeadGateAux = none` and `findDeg1PairGateAux = none` from `simplifyStep F = none`
  have ⟨hno2, hno4⟩ :
      findDeadGateAux F.out [] F.gates = none ∧
      findDeg1PairGateAux F.vars F.gates F.out [] F.gates = none := by
    dsimp [simplifyStep] at hs
    cases h1 : findDeadVarAux F.gates F.out [] F.vars with
    | some _ => rw [h1] at hs; cases hs
    | none =>
      rw [h1] at hs; dsimp only at hs
      cases h2 : findDeadGateAux F.out [] F.gates with
      | some _ => rw [h2] at hs; cases hs
      | none =>
        rw [h2] at hs; dsimp only at hs
        cases h3 : findConstUnaryGateAux [] F.gates with
        | some _ => rw [h3] at hs; cases hs
        | none =>
          rw [h3] at hs; dsimp only at hs
          cases h4 : findDeg1PairGateAux F.vars F.gates F.out [] F.gates with
          | some _ => rw [h4] at hs; cases hs
          | none => exact ⟨rfl, rfl⟩
  have hout_gate : ∃ gout, F.out = .gate gout := by
    dsimp [baseOutCount] at hb
    cases ho : F.out with
    | const _ => rw [ho] at hb; cases hb
    | var v =>
      rw [ho] at hb; dsimp only at hb
      cases hfv : F.vars.find? (fun p => p.1 == v) <;> rw [hfv] at hb <;> cases hb
    | gate gout => exact ⟨gout, rfl⟩
  rcases hout_gate with ⟨gout, hout⟩
  -- Rule 4 failed on head gate `g0`, so at least one of `vx, vy` is used in `rest`
  have hv_used : ∃ h ∈ rest, gateUsesVar (if rest.any (fun g => gateUsesVar vx g) then vx else vy) h = true := by
    by_cases hax : rest.any (fun g => gateUsesVar vx g) = true
    · simp only [hax]
      exact List.any_eq_true.mp hax
    · simp only [hax, ↓reduceIte]
      have hay : rest.any (fun g => gateUsesVar vy g) = true := by
        cases hay' : rest.any (fun g => gateUsesVar vy g)
        · exfalso
          rw [hgates] at hno4
          dsimp [findDeg1PairGateAux] at hno4
          rw [hl, hr, hout] at hno4
          rcases hfy with ⟨wy0, wy1, hfy'⟩
          have hall_xy : rest.all (fun g => !(gateUsesVar vx g) && !(gateUsesVar vy g)) = true := by
            apply List.all_eq_true.mpr; intro g hg
            have hgx : gateUsesVar vx g = false := by
              cases h : gateUsesVar vx g
              · rfl
              · exfalso; apply hax; exact List.any_eq_true.mpr ⟨g, hg, h⟩
            have hgy : gateUsesVar vy g = false := by
              cases h : gateUsesVar vy g
              · rfl
              · exfalso; rw [List.any_eq_true.mpr ⟨g, hg, h⟩] at hay'; cases hay'
            simp [hgx, hgy]
          simp only [bne_iff_ne.mpr hne, wireRefUsesVar, Bool.not_false, Bool.and_self,
            hall_xy, ↓reduceIte, hfx, hfy'] at hno4
          cases hno4
        · rfl
      exact List.any_eq_true.mp hay
  let v := if rest.any (fun g => gateUsesVar vx g) then vx else vy
  have hv_mem : v ∈ F.vars.map Prod.fst := by
    dsimp [v]; split
    · exact List.mem_map.mpr ⟨(vx, wx0, wx1), List.mem_of_find?_eq_some hfx, rfl⟩
    · rcases hfy with ⟨wy0, wy1, hfy'⟩
      exact List.mem_map.mpr ⟨(vy, wy0, wy1), List.mem_of_find?_eq_some hfy', rfl⟩
  -- For any `b : Bool`, Step 1 eliminates head `substGate v b g0` (-8) and Step 2 eliminates a gate (-8) -> total >= 18
  have hboth18 : ∀ b : Bool, wFlatMu (drainRule3 3 (substWFlatVar F v b)) + 18 ≤ wFlatMu F := by
    intro b
    have hwf_b := substWFlatVar_wf F v b hwf
    have hflt_b := substWFlatVar_refsLt F v b hflt
    have hmu_b := wFlatMu_substWFlatVar F v b hv_mem hwf
    have hg0_const : hasConstInput (substGate v b g0) := by
      dsimp [v]; split
      · left; exists b; dsimp [substGate, substRef]; rw [hl]; simp
      · right; exists b; dsimp [substGate, substRef]; rw [hr]; simp
    have hg0_simp : simplifyGateConstUnary (substGate v b g0) ≠ none :=
      simplifyGateConstUnary_of_hasConstInput _ hg0_const
    cases hsg0 : simplifyGateConstUnary (substGate v b g0) with
    | none => exact absurd hsg0 hg0_simp
    | some rf =>
      rcases rf with ⟨rep0, flip0⟩
      have hdrain_eq : drainRule3 3 (substWFlatVar F v b) =
          drainRule3 2 (replaceGateWFlat (substWFlatVar F v b) [] (substGate v b g0) (rest.map (substGate v b)) rep0 flip0) := by
        dsimp [drainRule3, substWFlatVar]
        rw [hgates]; dsimp [List.map, findConstUnaryGateAux]
        rw [hsg0]
      rw [hdrain_eq]
      have hsp_b : (substWFlatVar F v b).gates = [] ++ substGate v b g0 :: rest.map (substGate v b) := by
        dsimp [substWFlatVar]; rw [hgates]; rfl
      have hr3_1 := rule3_sound (substWFlatVar F v b) [] (substGate v b g0) (rest.map (substGate v b)) rep0 flip0 hsp_b hsg0 hwf_b
      have hflt_b1 : WFlatRefsLt (replaceGateWFlat (substWFlatVar F v b) [] (substGate v b g0) (rest.map (substGate v b)) rep0 flip0) := by
        apply replaceGateWFlat_refsLt (substWFlatVar F v b) [] (substGate v b g0) (rest.map (substGate v b)) rep0 flip0 F.nextId hsp_b (Nat.le_refl _) _ hflt_b
        intro u hu
        have hcu := simplifyGateConstUnary_sound (substGate v b g0) rep0 flip0 hsg0
        rcases hcu.2 with ⟨c, rfl⟩ | rfl | rfl
        · rfl
        · have hg_no := (hflt_b u hu).2 (substGate v b g0) (by rw [hsp_b]; exact List.mem_cons_self)
          dsimp [gateUsesVar] at hg_no; cases h : wireRefUsesVar u (substGate v b g0).left <;> simp_all
        · have hg_no := (hflt_b u hu).2 (substGate v b g0) (by rw [hsp_b]; exact List.mem_cons_self)
          dsimp [gateUsesVar] at hg_no; cases h : wireRefUsesVar u (substGate v b g0).right <;> simp_all
      rcases hv_used with ⟨h, hh_mem, hh_use⟩
      have hh' : substGateOut g0.gid rep0 flip0 (substGate v b h) ∈
          (replaceGateWFlat (substWFlatVar F v b) [] (substGate v b g0) (rest.map (substGate v b)) rep0 flip0).gates :=
        List.mem_map.mpr ⟨substGate v b h, List.mem_map.mpr ⟨h, hh_mem, rfl⟩, rfl⟩
      have hh'_c : hasConstInput (substGateOut g0.gid rep0 flip0 (substGate v b h)) :=
        hasConstInput_substGateOut g0.gid rep0 flip0 _ (hasConstInput_substGate_of_usesVar v b h hh_use)
      have hstep2 := drainRule3_step_drop 1 _ hr3_1.1 hflt_b1 _ hh' hh'_c
      have h1 := hr3_1.2.2
      exact Nat.le_trans (Nat.add_le_add_right hstep2 10) (by omega)
  -- Now prove the forcing branch drops >= 26 or collapses F.out to .const
  have hforce : ∃ bf : Bool,
      (∃ b, (drainRule3 3 (substWFlatVar F v bf)).out = .const b) ∨
      wFlatMu (drainRule3 3 (substWFlatVar F v bf)) + 26 ≤ wFlatMu F := by
    have hbf_ex : ∃ bf c0, simplifyGateConstUnary (substGate v bf g0) = some (.const c0, false) := by
      dsimp [v]; split
      · rcases and_op_forcing_left g0.op hand with ⟨bf, hbf⟩
        rcases hbf g0.gid false (substRef vx bf g0.right) with ⟨c0, hc0⟩
        refine ⟨bf, c0, ?_⟩
        dsimp [substGate, substRef] at hc0 ⊢
        rw [hl]; simp only [beq_self_eq_true, ↓reduceIte]
        simpa [Bool.xor_false] using hc0
      · rcases and_op_forcing_right g0.op hand with ⟨bf, hbf⟩
        rcases hbf g0.gid false (substRef vy bf g0.left) with ⟨c0, hc0⟩
        refine ⟨bf, c0, ?_⟩
        dsimp [substGate, substRef] at hc0 ⊢
        rw [hr]; simp only [beq_self_eq_true, ↓reduceIte]
        simpa [Bool.xor_false] using hc0
    rcases hbf_ex with ⟨bf, c0, hsg0⟩
    exists bf
    have hwf_b := substWFlatVar_wf F v bf hwf
    have hflt_b := substWFlatVar_refsLt F v bf hflt
    have hmu_b := wFlatMu_substWFlatVar F v bf hv_mem hwf
    have hdrain_eq : drainRule3 3 (substWFlatVar F v bf) =
        drainRule3 2 (replaceGateWFlat (substWFlatVar F v bf) [] (substGate v bf g0) (rest.map (substGate v bf)) (.const c0) false) := by
      dsimp [drainRule3, substWFlatVar]
      rw [hgates]; dsimp [List.map, findConstUnaryGateAux]
      rw [hsg0]
    rw [hdrain_eq]
    let Fb1 := replaceGateWFlat (substWFlatVar F v bf) [] (substGate v bf g0) (rest.map (substGate v bf)) (.const c0) false
    have hsp_b : (substWFlatVar F v bf).gates = [] ++ substGate v bf g0 :: rest.map (substGate v bf) := by
      dsimp [substWFlatVar]; rw [hgates]; rfl
    have hr3_1 := rule3_sound (substWFlatVar F v bf) [] (substGate v bf g0) (rest.map (substGate v bf)) (.const c0) false hsp_b hsg0 hwf_b
    have hflt_b1 : WFlatRefsLt Fb1 :=
      replaceGateWFlat_refsLt (substWFlatVar F v bf) [] (substGate v bf g0) (rest.map (substGate v bf)) (.const c0) false F.nextId hsp_b (Nat.le_refl _) (fun _ _ => rfl) hflt_b
    -- Rule 2 failed on g0 in F: either F.out = .gate g0.gid or some g1 ∈ rest uses g0.gid
    have hg0_live := findDeadGateAux_none_implies F.out [] F.gates hno2 [] rest g0 hgates
    rcases hg0_live with hout_g0 | ⟨g1, hg1_mem, hg1_use⟩
    · left; exists c0
      apply drainRule3_const_out 2 Fb1 c0
      dsimp [Fb1, replaceGateWFlat, substOutWire, substWFlatVar]
      rw [hout_g0]; simp [substRef, substGate]
    · rcases hv_used with ⟨h, hh_mem, hh_use⟩
      by_cases hsame : g1.gid = h.gid
      · -- g1 = h! So g1 uses BOTH `.var v` AND `.gate g0.gid` -> BOTH inputs become `.const`!
        rcases List.append_of_mem hg1_mem with ⟨p1, s1, hrest_sp⟩
        have hnd_rest : (rest.map FlatGate.gid).Nodup := by
          have := hwf.gates_nodup; rw [hgates, List.map_cons] at this
          exact (List.nodup_cons.mp this).2
        have hh_eq : h = g1 := by
          rcases List.append_of_mem hh_mem with ⟨ph, sh, hrest_sph⟩
          exact ((list_split_unique_gid (hrest_sp.symm.trans hrest_sph) (hrest_sp ▸ hnd_rest) hsame).2.1).symm
        subst h
        -- Now `g1` has BOTH `gateUsesVar v g1 = true` and `gateUsesGate g0.gid g1 = true`, so both inputs of `g1'` are `.const`!
        let g1' := substGateOut g0.gid (.const c0) false (substGate v bf g1)
        have hboth_const : (∃ b1, g1'.left = .const b1) ∧ (∃ b2, g1'.right = .const b2) := by
          dsimp [gateUsesVar] at hh_use
          dsimp [gateUsesGate] at hg1_use
          rcases Bool.or_eq_true_iff.mp hh_use with hvl | hvr <;>
          rcases Bool.or_eq_true_iff.mp hg1_use with hgl | hgr
          · cases h1 : g1.left <;> rw [h1] at hvl hgl <;> first | cases hvl | cases hgl
          · refine ⟨⟨bf, ?_⟩, ⟨c0, ?_⟩⟩
            · cases h1 : g1.left with
              | const _ => rw [h1] at hvl; cases hvl
              | gate _ => rw [h1] at hvl; cases hvl
              | var u =>
                rw [h1] at hvl; dsimp [wireRefUsesVar] at hvl
                have hu : u = v := beq_iff_eq.mp hvl
                dsimp [g1', substGateOut, substGate, substRef]; rw [h1, hu]; simp
            · cases h2 : g1.right with
              | const _ => rw [h2] at hgr; cases hgr
              | var _ => rw [h2] at hgr; cases hgr
              | gate k =>
                rw [h2] at hgr; dsimp [wireRefUsesGate] at hgr
                dsimp [g1', substGateOut, substGate, substRef]; rw [h2, beq_iff_eq.mp hgr]; simp
          · refine ⟨⟨c0, ?_⟩, ⟨bf, ?_⟩⟩
            · cases h1 : g1.left with
              | const _ => rw [h1] at hgl; cases hgl
              | var _ => rw [h1] at hgl; cases hgl
              | gate k =>
                rw [h1] at hgl; dsimp [wireRefUsesGate] at hgl
                dsimp [g1', substGateOut, substGate, substRef]; rw [h1, beq_iff_eq.mp hgl]; simp
            · cases h2 : g1.right with
              | const _ => rw [h2] at hvr; cases hvr
              | gate _ => rw [h2] at hvr; cases hvr
              | var u =>
                rw [h2] at hvr; dsimp [wireRefUsesVar] at hvr
                have hu : u = v := beq_iff_eq.mp hvr
                dsimp [g1', substGateOut, substGate, substRef]; rw [h2, hu]; simp
          · cases h2 : g1.right <;> rw [h2] at hvr hgr <;> first | cases hvr | cases hgr
        rcases hboth_const with ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩
        rcases const_const_simplify g1' b1 b2 hb1 hb2 with ⟨c1, hc1⟩
        have hsp_b1 : Fb1.gates =
            (p1.map (substGate v bf)).map (substGateOut g0.gid (.const c0) false) ++
            g1' :: (s1.map (substGate v bf)).map (substGateOut g0.gid (.const c0) false) := by
          dsimp [Fb1, replaceGateWFlat, g1']
          rw [hrest_sp, List.map_append, List.map_cons, List.map_append, List.map_cons]
          simp [substGate]
        -- Rule 2 failed on g1 in F too!
        have hg1_live := findDeadGateAux_none_implies F.out [] F.gates hno2 (g0 :: p1) s1 g1
          (by rw [hgates, hrest_sp]; rfl)
        have hlive_b1 : Fb1.out = .gate g1'.gid ∨
            ∃ g3' ∈ (s1.map (substGate v bf)).map (substGateOut g0.gid (.const c0) false), gateUsesGate g1'.gid g3' = true := by
          have hg1'_id : g1'.gid = g1.gid := rfl
          rw [hg1'_id]
          rcases hg1_live with hout_g1 | ⟨g3, hg3_mem, hg3_use⟩
          · left
            have hg1_ne_g0 : g1.gid ≠ g0.gid := by
              have := hwf.gates_nodup; rw [hgates, List.map_cons] at this
              intro heq; apply (List.nodup_cons.mp this).1
              rw [← heq]; exact List.mem_map.mpr ⟨g1, hg1_mem, rfl⟩
            dsimp [Fb1, replaceGateWFlat, substOutWire, substWFlatVar]
            rw [hout_g1]; dsimp [substRef]
            simp [substGate, hg1_ne_g0]
          · right
            refine ⟨substGateOut g0.gid (.const c0) false (substGate v bf g3),
              List.mem_map.mpr ⟨substGate v bf g3, List.mem_map.mpr ⟨g3, hg3_mem, rfl⟩, rfl⟩, ?_⟩
            have hg1_ne_g0 : g1.gid ≠ g0.gid := by
              have := hwf.gates_nodup; rw [hgates, List.map_cons] at this
              intro heq; apply (List.nodup_cons.mp this).1
              rw [← heq]; exact List.mem_map.mpr ⟨g1, hg1_mem, rfl⟩
            have href_pres : ∀ r, wireRefUsesGate g1.gid r = true →
                wireRefUsesGate g1.gid (if substRef v bf r == .gate g0.gid then .const c0 else substRef v bf r) = true := by
              intro r hr_u
              cases r with
              | const _ => cases hr_u
              | var _ => cases hr_u
              | gate k =>
                dsimp [wireRefUsesGate] at hr_u
                have hk : k = g1.gid := beq_iff_eq.mp hr_u
                subst hk; dsimp [substRef]
                have hne_ref : (WireRef.gate g1.gid == WireRef.gate g0.gid) = false := by
                  cases h : (WireRef.gate g1.gid == WireRef.gate g0.gid)
                  · rfl
                  · simp [beq_iff_eq] at h; exact absurd h hg1_ne_g0
                simp [hne_ref, wireRefUsesGate]
            dsimp [gateUsesGate] at hg3_use ⊢
            dsimp [substGateOut, substGate]
            rcases Bool.or_eq_true_iff.mp hg3_use with hl3 | hr3
            · rw [href_pres _ hl3]; rfl
            · rw [href_pres _ hr3]; simp
        rcases drainRule3_one_gate_forcing_drop Fb1 hr3_1.1 hflt_b1 _ _ g1' c1 hsp_b1 (Or.inl ⟨b1, hb1⟩) hc1 hlive_b1 with hco | hdrop
        · exact Or.inl hco
        · have h1 := hr3_1.2.2; dsimp only [Fb1] at hdrop; exact Or.inr (by omega)
      · -- g1.gid ≠ h.gid: TWO distinct gates with const inputs in Fb1!
        right
        have hdrop := drainRule3_two_const_drop Fb1 hr3_1.1 hflt_b1
          (substGateOut g0.gid (.const c0) false (substGate v bf g1))
          (substGateOut g0.gid (.const c0) false (substGate v bf h))
          (List.mem_map.mpr ⟨substGate v bf g1, List.mem_map.mpr ⟨g1, hg1_mem, rfl⟩, rfl⟩)
          (List.mem_map.mpr ⟨substGate v bf h, List.mem_map.mpr ⟨h, hh_mem, rfl⟩, rfl⟩)
          hsame
          (hasConstInput_substGateOut_of_usesGate g0.gid c0 false (substGate v bf g1) (by
            have href_p : ∀ r, wireRefUsesGate g0.gid r = true → wireRefUsesGate g0.gid (substRef v bf r) = true := by
              intro r hr_u; cases r <;> simp_all [wireRefUsesGate, substRef]
            dsimp [gateUsesGate, substGate] at hg1_use ⊢
            rcases Bool.or_eq_true_iff.mp hg1_use with hl1 | hr1
            · rw [href_p _ hl1]; rfl
            · rw [href_p _ hr1]; simp))
          (hasConstInput_substGateOut g0.gid (.const c0) false _ (hasConstInput_substGate_of_usesVar v bf h hh_use))
        have h1 := hr3_1.2.2
        dsimp only [Fb1] at hdrop
        omega
  refine ⟨⟨hboth18 false, hboth18 true⟩, ?_⟩
  rcases hforce with ⟨bf, hbf⟩
  cases bf
  · exact Or.inl hbf
  · exact Or.inr hbf

/-- Case 2 (`isAndType g0.op = false`):
    Affine substitution `vx <- vy XOR {false, true}` eliminates `vx` (`-2`) and head `g0` (`-9`),
    and either:
    - collapses `F.out` to `.const _` on BOTH branches (`leaves = 1 + 1`),
    - drops `≥ 20` on BOTH branches (`g1` is XOR-type), or
    - drops `≥ 19` on BOTH branches and `≥ 27` (or `out = .const _`) on the forcing branch (`g1` is AND-type). -/
theorem case2_xor_branch_drops (F : WFlatDAG) (g0 : FlatGate) (rest : List FlatGate)
    (vx vy wx0 wx1 : Nat)
    (hs : simplifyStep F = none)
    (hwf : WFlatWF F) (hflt : WFlatRefsLt F)
    (hgates : F.gates = g0 :: rest)
    (hl : g0.left = .var vx) (hr : g0.right = .var vy) (hne : vx ≠ vy)
    (hvx_mem : vx ∈ F.vars.map Prod.fst)
    (hvy_lt : vy < F.nextId)
    (hxor : isAndType g0.op = false) :
    let F0 := drainRule3 3 (substAffineWFlat F vx vy wx0 wx1 false)
    let F1 := drainRule3 3 (substAffineWFlat F vx vy wx0 wx1 true)
    ((∃ b, F0.out = .const b) ∧ (∃ b, F1.out = .const b)) ∨
    (wFlatMu F0 + 20 ≤ wFlatMu F ∧ wFlatMu F1 + 20 ≤ wFlatMu F) ∨
    ((wFlatMu F0 + 19 ≤ wFlatMu F ∧ wFlatMu F1 + 19 ≤ wFlatMu F) ∧
      (((∃ b, F0.out = .const b) ∨ wFlatMu F0 + 27 ≤ wFlatMu F) ∨
       ((∃ b, F1.out = .const b) ∨ wFlatMu F1 + 27 ≤ wFlatMu F))) := by
  have ⟨hno2, hno3⟩ :
      findDeadGateAux F.out [] F.gates = none ∧
      simplifyGateConstUnary g0 = none := by
    dsimp [simplifyStep] at hs
    cases h1 : findDeadVarAux F.gates F.out [] F.vars with
    | some _ => rw [h1] at hs; cases hs
    | none =>
      rw [h1] at hs; dsimp only at hs
      cases h2 : findDeadGateAux F.out [] F.gates with
      | some _ => rw [h2] at hs; cases hs
      | none =>
        rw [h2] at hs; dsimp only at hs
        cases h3 : findConstUnaryGateAux [] F.gates with
        | some _ => rw [h3] at hs; cases hs
        | none =>
          exact ⟨rfl, findConstUnaryGateAux_none [] F.gates h3 g0 (by rw [hgates]; exact List.mem_cons_self)⟩
  rcases xor_op_affine_opposite g0 vx vy hne hxor hno3 hl hr with ⟨c0, hsg0_f, hsg0_t⟩
  have hsg0_c : ∀ c : Bool,
      simplifyGateConstUnary (substAffineGate vx vy c g0) = some (.const (if c then !c0 else c0), false) := by
    intro c; cases c
    · exact hsg0_f
    · exact hsg0_t
  have hstep1 : ∀ c : Bool,
      let Fc := substAffineWFlat F vx vy wx0 wx1 c
      let cc := if c then !c0 else c0
      let Fc1 := replaceGateWFlat Fc [] (substAffineGate vx vy c g0) (rest.map (substAffineGate vx vy c)) (.const cc) false
      drainRule3 3 Fc = drainRule3 2 Fc1 ∧
      WFlatWF Fc1 ∧ WFlatRefsLt Fc1 ∧ wFlatMu Fc1 + 11 = wFlatMu F := by
    intro c
    have hwf_c := substAffineWFlat_wf F vx vy wx0 wx1 c hne hwf
    have hflt_c := substAffineWFlat_refsLt F vx vy wx0 wx1 c hvy_lt hflt
    have hmu_c := wFlatMu_substAffineWFlat F vx vy wx0 wx1 c hne hvx_mem hwf
    have hdrain_eq : drainRule3 3 (substAffineWFlat F vx vy wx0 wx1 c) =
        drainRule3 2 (replaceGateWFlat (substAffineWFlat F vx vy wx0 wx1 c) []
          (substAffineGate vx vy c g0) (rest.map (substAffineGate vx vy c))
          (.const (if c then !c0 else c0)) false) := by
      dsimp [drainRule3, substAffineWFlat]
      rw [hgates]; dsimp [List.map, findConstUnaryGateAux]
      rw [hsg0_c c]
    have hsp_c : (substAffineWFlat F vx vy wx0 wx1 c).gates =
        [] ++ substAffineGate vx vy c g0 :: rest.map (substAffineGate vx vy c) := by
      dsimp [substAffineWFlat]; rw [hgates]; rfl
    have hr3_1 := rule3_sound (substAffineWFlat F vx vy wx0 wx1 c) []
      (substAffineGate vx vy c g0) (rest.map (substAffineGate vx vy c))
      (.const (if c then !c0 else c0)) false hsp_c (hsg0_c c) hwf_c
    have hflt_c1 : WFlatRefsLt (replaceGateWFlat (substAffineWFlat F vx vy wx0 wx1 c) []
        (substAffineGate vx vy c g0) (rest.map (substAffineGate vx vy c))
        (.const (if c then !c0 else c0)) false) :=
      replaceGateWFlat_refsLt _ [] _ _ (.const _) false F.nextId hsp_c (Nat.le_refl _) (fun _ _ => rfl) hflt_c
    have hmu_c1 := replaceGateWFlat_mu (substAffineWFlat F vx vy wx0 wx1 c) []
      (substAffineGate vx vy c g0) (rest.map (substAffineGate vx vy c))
      (.const (if c then !c0 else c0)) false hsp_c
    have hxor_c : isAndType (substAffineGate vx vy c g0).op = false := by
      rw [isAndType_substAffineGate]; exact hxor
    simp only [hxor_c, Bool.false_eq_true, ↓reduceIte] at hmu_c1
    exact ⟨hdrain_eq, hr3_1.1, hflt_c1, by omega⟩
  have hg0_live := findDeadGateAux_none_implies F.out [] F.gates hno2 [] rest g0 hgates
  rcases hg0_live with hout_g0 | ⟨g1, hg1_mem, hg1_use⟩
  · -- Subcase 2a: F.out = .gate g0.gid -> BOTH branches collapse out to .const
    left
    have hco : ∀ c : Bool, ∃ b, (drainRule3 3 (substAffineWFlat F vx vy wx0 wx1 c)).out = .const b := by
      intro c
      have hs1 := hstep1 c
      rw [hs1.1]
      exists (if c then !c0 else c0)
      apply drainRule3_const_out 2 _ _
      dsimp [replaceGateWFlat, substOutWire, substAffineWFlat]
      rw [hout_g0]; simp [substAffineRef, substAffineGate]
    exact ⟨hco false, hco true⟩
  · -- Subcase 2b: some g1 ∈ rest uses g0.gid
    have href_aff_g : ∀ (id : Nat) (r : WireRef),
        wireRefUsesGate id r = true → wireRefUsesGate id (substAffineRef vx vy r) = true := by
      intro id r hr_u; cases r <;> simp_all [wireRefUsesGate, substAffineRef]
    have hg1_use_aff : ∀ c : Bool, gateUsesGate g0.gid (substAffineGate vx vy c g1) = true := by
      intro c; dsimp [gateUsesGate, substAffineGate] at hg1_use ⊢
      rcases Bool.or_eq_true_iff.mp hg1_use with hl1 | hr1
      · rw [href_aff_g _ _ hl1]; rfl
      · rw [href_aff_g _ _ hr1]; simp
    cases hand1 : isAndType g1.op with
    | false =>
      -- Sub-subcase 2b-i: g1 is XOR-type -> BOTH branches drop >= 20
      right; left
      have hd20 : ∀ c : Bool, wFlatMu (drainRule3 3 (substAffineWFlat F vx vy wx0 wx1 c)) + 20 ≤ wFlatMu F := by
        intro c
        have hs1 := hstep1 c
        rw [hs1.1]
        let g1' := substGateOut g0.gid (.const (if c then !c0 else c0)) false (substAffineGate vx vy c g1)
        have hg1'_mem : g1' ∈ (replaceGateWFlat (substAffineWFlat F vx vy wx0 wx1 c) []
            (substAffineGate vx vy c g0) (rest.map (substAffineGate vx vy c))
            (.const (if c then !c0 else c0)) false).gates :=
          List.mem_map.mpr ⟨substAffineGate vx vy c g1, List.mem_map.mpr ⟨g1, hg1_mem, rfl⟩, rfl⟩
        have hg1'_c : hasConstInput g1' :=
          hasConstInput_substGateOut_of_usesGate g0.gid _ false _ (hg1_use_aff c)
        have hg1'_xor : isAndType g1'.op = false := by
          dsimp [g1']; rw [isAndType_substGateOut, isAndType_substAffineGate]; exact hand1
        have hstep2 := drainRule3_xor_gate_drop _ hs1.2.1 hs1.2.2.1 g1' hg1'_mem hg1'_c hg1'_xor
        have h11 := hs1.2.2.2
        omega
      exact ⟨hd20 false, hd20 true⟩
    | true =>
      -- Sub-subcase 2b-ii: g1 is AND-type -> BOTH branches drop >= 19, and forcing branch drops >= 27 or out = .const
      right; right
      have hd19 : ∀ c : Bool, wFlatMu (drainRule3 3 (substAffineWFlat F vx vy wx0 wx1 c)) + 19 ≤ wFlatMu F := by
        intro c
        have hs1 := hstep1 c
        rw [hs1.1]
        let g1' := substGateOut g0.gid (.const (if c then !c0 else c0)) false (substAffineGate vx vy c g1)
        have hg1'_mem : g1' ∈ (replaceGateWFlat (substAffineWFlat F vx vy wx0 wx1 c) []
            (substAffineGate vx vy c g0) (rest.map (substAffineGate vx vy c))
            (.const (if c then !c0 else c0)) false).gates :=
          List.mem_map.mpr ⟨substAffineGate vx vy c g1, List.mem_map.mpr ⟨g1, hg1_mem, rfl⟩, rfl⟩
        have hg1'_c : hasConstInput g1' :=
          hasConstInput_substGateOut_of_usesGate g0.gid _ false _ (hg1_use_aff c)
        have hstep2 := drainRule3_step_drop 1 _ hs1.2.1 hs1.2.2.1 g1' hg1'_mem hg1'_c
        have h11 := hs1.2.2.2
        exact Nat.le_trans (Nat.add_le_add_right hstep2 11) (by omega)
      -- Pick forcing branch `cf` such that `(if cf then !c0 else c0) = bf`
      have hforce : ∃ cf : Bool,
          (∃ b, (drainRule3 3 (substAffineWFlat F vx vy wx0 wx1 cf)).out = .const b) ∨
          wFlatMu (drainRule3 3 (substAffineWFlat F vx vy wx0 wx1 cf)) + 27 ≤ wFlatMu F := by
        -- Find which input of g1 is `.gate g0.gid` and get its forcing value `bf`
        have hg1_force_ex : ∃ cf c1,
            simplifyGateConstUnary
              (substGateOut g0.gid (.const (if cf then !c0 else c0)) false (substAffineGate vx vy cf g1)) =
              some (.const c1, false) := by
          dsimp [gateUsesGate] at hg1_use
          rcases Bool.or_eq_true_iff.mp hg1_use with hgl | hgr
          · -- g1.left = .gate g0.gid
            have hgl_eq : g1.left = .gate g0.gid := by
              cases h1 : g1.left <;> rw [h1] at hgl <;> try cases hgl
              exact congrArg WireRef.gate (beq_iff_eq.mp hgl)
            rcases and_op_forcing_left g1.op hand1 with ⟨bf, hbf⟩
            let cf := (bf != c0)
            have hcc : (if cf then !c0 else c0) = bf := by
              cases bf <;> cases c0 <;> decide
            let fl_r : Bool := match g1.right with | .var u => (u == vx) && cf | _ => false
            rcases hbf g1.gid fl_r
                (if substAffineRef vx vy g1.right == .gate g0.gid then .const bf else substAffineRef vx vy g1.right) with ⟨c1, hc1⟩
            refine ⟨cf, c1, ?_⟩
            rw [hcc]
            dsimp [substGateOut, substAffineGate]
            rw [hgl_eq]
            simp only [substAffineRef, beq_self_eq_true, ↓reduceIte, Bool.and_false, Bool.xor_false]
            exact hc1
          · -- g1.right = .gate g0.gid
            have hgr_eq : g1.right = .gate g0.gid := by
              cases h2 : g1.right <;> rw [h2] at hgr <;> try cases hgr
              exact congrArg WireRef.gate (beq_iff_eq.mp hgr)
            rcases and_op_forcing_right g1.op hand1 with ⟨bf, hbf⟩
            let cf := (bf != c0)
            have hcc : (if cf then !c0 else c0) = bf := by
              cases bf <;> cases c0 <;> decide
            let fl_l : Bool := match g1.left with | .var u => (u == vx) && cf | _ => false
            rcases hbf g1.gid fl_l
                (if substAffineRef vx vy g1.left == .gate g0.gid then .const bf else substAffineRef vx vy g1.left) with ⟨c1, hc1⟩
            refine ⟨cf, c1, ?_⟩
            rw [hcc]
            dsimp [substGateOut, substAffineGate]
            rw [hgr_eq]
            simp only [substAffineRef, beq_self_eq_true, ↓reduceIte, Bool.and_false, Bool.xor_false]
            exact hc1
        rcases hg1_force_ex with ⟨cf, c1, hsimp1⟩
        exists cf
        have hs1 := hstep1 cf
        rw [hs1.1]
        rcases List.append_of_mem hg1_mem with ⟨p1, s1, hrest_sp⟩
        let cc := if cf then !c0 else c0
        let Fc1 := replaceGateWFlat (substAffineWFlat F vx vy wx0 wx1 cf) []
          (substAffineGate vx vy cf g0) (rest.map (substAffineGate vx vy cf)) (.const cc) false
        let g1' := substGateOut g0.gid (.const cc) false (substAffineGate vx vy cf g1)
        have hsp_c1 : Fc1.gates =
            (p1.map (substAffineGate vx vy cf)).map (substGateOut g0.gid (.const cc) false) ++
            g1' :: (s1.map (substAffineGate vx vy cf)).map (substGateOut g0.gid (.const cc) false) := by
          dsimp [Fc1, replaceGateWFlat, g1']
          rw [hrest_sp, List.map_append, List.map_cons, List.map_append, List.map_cons]
          simp [substAffineGate]
        have hg1_live := findDeadGateAux_none_implies F.out [] F.gates hno2 (g0 :: p1) s1 g1
          (by rw [hgates, hrest_sp]; rfl)
        have hg1_ne_g0 : g1.gid ≠ g0.gid := by
          have := hwf.gates_nodup; rw [hgates, List.map_cons] at this
          intro heq; apply (List.nodup_cons.mp this).1
          rw [← heq]; exact List.mem_map.mpr ⟨g1, hg1_mem, rfl⟩
        have hlive_c1 : Fc1.out = .gate g1'.gid ∨
            ∃ g3' ∈ (s1.map (substAffineGate vx vy cf)).map (substGateOut g0.gid (.const cc) false),
              gateUsesGate g1'.gid g3' = true := by
          have hg1'_id : g1'.gid = g1.gid := rfl
          rw [hg1'_id]
          rcases hg1_live with hout_g1 | ⟨g3, hg3_mem, hg3_use⟩
          · left
            dsimp [Fc1, replaceGateWFlat, substOutWire, substAffineWFlat]
            rw [hout_g1]; dsimp [substAffineRef]
            simp [substAffineGate, hg1_ne_g0]
          · right
            refine ⟨substGateOut g0.gid (.const cc) false (substAffineGate vx vy cf g3),
              List.mem_map.mpr ⟨substAffineGate vx vy cf g3, List.mem_map.mpr ⟨g3, hg3_mem, rfl⟩, rfl⟩, ?_⟩
            have href_pres : ∀ r, wireRefUsesGate g1.gid r = true →
                wireRefUsesGate g1.gid (if substAffineRef vx vy r == .gate g0.gid then .const cc else substAffineRef vx vy r) = true := by
              intro r hr_u
              cases r with
              | const _ => cases hr_u
              | var _ => cases hr_u
              | gate k =>
                dsimp [wireRefUsesGate] at hr_u
                have hk : k = g1.gid := beq_iff_eq.mp hr_u
                subst hk; dsimp [substAffineRef]
                have hne_ref : (WireRef.gate g1.gid == WireRef.gate g0.gid) = false := by
                  cases h : (WireRef.gate g1.gid == WireRef.gate g0.gid)
                  · rfl
                  · simp [beq_iff_eq] at h; exact absurd h hg1_ne_g0
                simp [hne_ref, wireRefUsesGate]
            dsimp [gateUsesGate] at hg3_use ⊢
            dsimp [substGateOut, substAffineGate]
            rcases Bool.or_eq_true_iff.mp hg3_use with hl3 | hr3
            · rw [href_pres _ hl3]; rfl
            · rw [href_pres _ hr3]; simp
        rcases drainRule3_one_gate_forcing_drop Fc1 hs1.2.1 hs1.2.2.1 _ _ g1' c1 hsp_c1
            (hasConstInput_substGateOut_of_usesGate g0.gid cc false _ (hg1_use_aff cf)) hsimp1 hlive_c1 with hco | hdrop
        · exact Or.inl hco
        · have h11 := hs1.2.2.2; dsimp only [Fc1, cc] at hdrop; exact Or.inr (by omega)
      refine ⟨⟨hd19 false, hd19 true⟩, ?_⟩
      rcases hforce with ⟨cf, hcf⟩
      cases cf
      · exact Or.inl hcf
      · exact Or.inr hcf

/-! ### 10. Main Unconditional Leaf Bound (`WeightedLocal6CaseBound`) -/

theorem b2WeightedLocal6UncondAux_leaves_bound :
    ∀ (fuel : Nat) (F : WFlatDAG),
      WFlatWF F → WFlatRefsLt F → WFlatClosed F →
      28 ^ (wFlatMu F) * (b2WeightedLocal6UncondAux fuel F).leaves ≤ 2 * 29 ^ (wFlatMu F)
  | 0, F, hwf, _, _ => by
    have h1 : (b2WeightedLocal6UncondAux 0 F).leaves = 1 := by
      dsimp [b2WeightedLocal6UncondAux]
      cases hb : baseOutCount F with
      | some res => exact (baseOutCount_sound F res hb hwf).2
      | none =>
        dsimp only
        cases F.vars.isEmpty <;> rfl
    rw [h1, Nat.mul_one]
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.le_mul_of_pos_left _ (by omega))
  | fuel + 1, F, hwf, hflt, hcl => by
    dsimp [b2WeightedLocal6UncondAux]
    cases hb : baseOutCount F with
    | some res =>
      rw [(baseOutCount_sound F res hb hwf).2, Nat.mul_one]
      exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.le_mul_of_pos_left _ (by omega))
    | none =>
      dsimp only
      cases hs : simplifyStep F with
      | some p =>
        rcases p with ⟨F', mul⟩
        have hss := simplifyStep_sound F F' mul hs hwf hflt
        have hcl' := simplifyStep_closed F F' mul hs hwf hcl
        have ih := b2WeightedLocal6UncondAux_leaves_bound fuel F' hss.1 hss.2.1 hcl'
        have hd : wFlatMu F = wFlatMu F' + (wFlatMu F - wFlatMu F') := by omega
        dsimp only
        rw [hd, Nat.pow_add, Nat.pow_add, Nat.mul_comm (28 ^ wFlatMu F'), Nat.mul_assoc]
        calc
          28 ^ (wFlatMu F - wFlatMu F') * (28 ^ wFlatMu F' * (b2WeightedLocal6UncondAux fuel F').leaves)
            ≤ 28 ^ (wFlatMu F - wFlatMu F') * (2 * 29 ^ wFlatMu F') := Nat.mul_le_mul_left _ ih
          _ = 2 * (28 ^ (wFlatMu F - wFlatMu F') * 29 ^ wFlatMu F') := by ac_rfl
          _ ≤ 2 * (29 ^ (wFlatMu F - wFlatMu F') * 29 ^ wFlatMu F') :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
          _ = 2 * (29 ^ wFlatMu F' * 29 ^ (wFlatMu F - wFlatMu F')) := by ac_rfl
      | none =>
        dsimp only
        rcases headVarPair_of_simplified F hb hs hcl with
          ⟨g0, rest, vx, vy, wx0, wx1, hhp, hgates, hl, hr, hne, _, hmu20⟩
        rw [hhp]; dsimp only
        have ⟨hfx, hfy⟩ : F.vars.find? (fun p => p.1 == vx) = some (vx, wx0, wx1) ∧
            ∃ wy0 wy1, F.vars.find? (fun p => p.1 == vy) = some (vy, wy0, wy1) := by
          dsimp [headVarPair] at hhp
          rw [hgates] at hhp; dsimp only at hhp
          rw [hl, hr] at hhp
          simp only [bne_iff_ne.mpr hne, ↓reduceIte] at hhp
          cases h1 : F.vars.find? (fun p => p.1 == vx) with
          | none => rw [h1] at hhp; cases hhp
          | some p1 =>
            rcases p1 with ⟨u1, a1, b1⟩
            cases h2 : F.vars.find? (fun p => p.1 == vy) with
            | none => rw [h1, h2] at hhp; cases hhp
            | some p2 =>
              rcases p2 with ⟨u2, a2, b2⟩
              rw [h1, h2] at hhp
              simp only [Option.some.injEq, Prod.mk.injEq] at hhp
              have hu1 : u1 = vx := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Nat × Nat => p.1 == vx) h1)
              have hu2 : u2 = vy := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Nat × Nat => p.1 == vy) h2)
              subst hu1; subst hu2
              rcases hhp with ⟨_, _, _, _, rfl, rfl⟩
              exact ⟨rfl, ⟨a2, b2, rfl⟩⟩
        cases hand : isAndType g0.op with
        | true =>
          simp only [hand, ↓reduceIte]
          let v := if rest.any (fun g => gateUsesVar vx g) then vx else vy
          cases hfv : F.vars.find? (fun p => p.1 == v) with
          | none =>
            dsimp only
            rw [Nat.mul_one]
            exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.le_mul_of_pos_left _ (by omega))
          | some pv =>
            rcases pv with ⟨u, w0, w1⟩
            dsimp only
            have hd0 := drainRule3_sound 3 (substWFlatVar F v false) (substWFlatVar_wf F v false hwf) (substWFlatVar_refsLt F v false hflt)
            have hd1 := drainRule3_sound 3 (substWFlatVar F v true) (substWFlatVar_wf F v true hwf) (substWFlatVar_refsLt F v true hflt)
            have hcl0 := drainRule3_closed 3 (substWFlatVar F v false) (substWFlatVar_wf F v false hwf) (substWFlatVar_closed F v false hcl)
            have hcl1 := drainRule3_closed 3 (substWFlatVar F v true) (substWFlatVar_wf F v true hwf) (substWFlatVar_closed F v true hcl)
            have ih0 := b2WeightedLocal6UncondAux_leaves_bound fuel _ hd0.1 hd0.2.1 hcl0
            have ih1 := b2WeightedLocal6UncondAux_leaves_bound fuel _ hd1.1 hd1.2.1 hcl1
            have hdrops := case1_and_branch_drops F g0 rest vx vy wx0 wx1 hb hs hwf hflt hgates hl hr hne hfx hfy hand
            rcases hdrops with ⟨⟨h18_0, h18_1⟩, hforce0 | hforce1⟩
            · rcases hforce0 with ⟨b0, hb0⟩ | h26_0
              · rw [b2WeightedLocal6UncondAux_of_const_out fuel _ b0 hb0, Nat.add_comm]
                exact combine_branch_leaf_one (wFlatMu F) _ _ hmu20 h18_1 ih1
              · rw [Nat.add_comm]
                exact combine_branch_bound (wFlatMu F) _ _ _ _ 18 26
                  arith_step_18_26_local h18_1 h26_0 ih1 ih0
            · rcases hforce1 with ⟨b1, hb1⟩ | h26_1
              · rw [b2WeightedLocal6UncondAux_of_const_out fuel _ b1 hb1]
                exact combine_branch_leaf_one (wFlatMu F) _ _ hmu20 h18_0 ih0
              · exact combine_branch_bound (wFlatMu F) _ _ _ _ 18 26
                  arith_step_18_26_local h18_0 h26_1 ih0 ih1
        | false =>
          simp only [hand, Bool.false_eq_true, ↓reduceIte]
          have hvx_mem : vx ∈ F.vars.map Prod.fst :=
            List.mem_map.mpr ⟨(vx, wx0, wx1), List.mem_of_find?_eq_some hfx, rfl⟩
          have hvy_mem : vy ∈ F.vars.map Prod.fst := by
            rcases hfy with ⟨wy0, wy1, hfy'⟩
            exact List.mem_map.mpr ⟨(vy, wy0, wy1), List.mem_of_find?_eq_some hfy', rfl⟩
          have hvy_lt : vy < F.nextId := by
            rcases hfy with ⟨wy0, wy1, hfy'⟩
            exact hwf.vars_lt (vy, wy0, wy1) (List.mem_of_find?_eq_some hfy')
          have hd0 := drainRule3_sound 3 _ (substAffineWFlat_wf F vx vy wx0 wx1 false hne hwf) (substAffineWFlat_refsLt F vx vy wx0 wx1 false hvy_lt hflt)
          have hd1 := drainRule3_sound 3 _ (substAffineWFlat_wf F vx vy wx0 wx1 true hne hwf) (substAffineWFlat_refsLt F vx vy wx0 wx1 true hvy_lt hflt)
          have hcl0 := drainRule3_closed 3 _ (substAffineWFlat_wf F vx vy wx0 wx1 false hne hwf) (substAffineWFlat_closed F vx vy wx0 wx1 false hne hvy_mem hcl)
          have hcl1 := drainRule3_closed 3 _ (substAffineWFlat_wf F vx vy wx0 wx1 true hne hwf) (substAffineWFlat_closed F vx vy wx0 wx1 true hne hvy_mem hcl)
          have ih0 := b2WeightedLocal6UncondAux_leaves_bound fuel _ hd0.1 hd0.2.1 hcl0
          have ih1 := b2WeightedLocal6UncondAux_leaves_bound fuel _ hd1.1 hd1.2.1 hcl1
          have hdrops := case2_xor_branch_drops F g0 rest vx vy wx0 wx1 hs hwf hflt hgates hl hr hne hvx_mem hvy_lt hand
          rcases hdrops with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ | ⟨h20_0, h20_1⟩ | ⟨⟨h19_0, h19_1⟩, hforce0 | hforce1⟩
          · rw [b2WeightedLocal6UncondAux_of_const_out fuel _ b0 hb0,
                b2WeightedLocal6UncondAux_of_const_out fuel _ b1 hb1]
            exact combine_branch_both_leaf_one (wFlatMu F)
          · exact combine_branch_bound (wFlatMu F) _ _ _ _ 20 20
              arith_step_20_20_local h20_0 h20_1 ih0 ih1
          · rcases hforce0 with ⟨b0, hb0⟩ | h27_0
            · rw [b2WeightedLocal6UncondAux_of_const_out fuel _ b0 hb0, Nat.add_comm]
              exact combine_branch_leaf_one (wFlatMu F) _ _ hmu20 (by omega) ih1
            · rw [Nat.add_comm]
              exact combine_branch_bound (wFlatMu F) _ _ _ _ 19 27
                arith_step_19_27_local h19_1 h27_0 ih1 ih0
          · rcases hforce1 with ⟨b1, hb1⟩ | h27_1
            · rw [b2WeightedLocal6UncondAux_of_const_out fuel _ b1 hb1]
              exact combine_branch_leaf_one (wFlatMu F) _ _ hmu20 (by omega) ih0
            · exact combine_branch_bound (wFlatMu F) _ _ _ _ 19 27
                arith_step_19_27_local h19_0 h27_1 ih0 ih1

/-- Unconditional discharge of `WeightedLocal6CaseBound` for `b2WeightedLocal6UncondRun`
    (`CONCRETE_DOMAIN_GROUNDED`, `cond = []`, zero `sorry`, zero `axiom`, pure `Init`). -/
theorem b2WeightedLocal6UncondRun_bound :
    WeightedLocal6CaseBound (@b2WeightedLocal6UncondRun) := by
  intro n s C _
  dsimp [b2WeightedLocal6UncondRun]
  have hb := b2WeightedLocal6UncondAux_leaves_bound (wFlatMu (toWFlatDAG C)) (toWFlatDAG C)
    (toWFlatDAG_wf C) (toWFlatDAG_refsLt C) (toWFlatDAG_closed C)
  rw [wFlatMu_toWFlatDAG C] at hb
  simpa [wFlatMu_toWFlatDAG C] using hb

#print axioms b2WeightedLocal6UncondRun_exact
#print axioms b2WeightedLocal6UncondRun_bound

end B2Weighted6Bound
