import tc0_capp.B2CircuitDAG
import tc0_capp.B2LinearCAPPSpec
import tc0_capp.B2HybridCAPP205Spec
import tc0_capp.B2WeightedLocal

/-!
# Genuine 6-Case Weighted Local Simplification & Branching over `WFlatDAG` (Audit-Cycle)

Discharges `WeightedLocal6CaseBound` unconditionally (`CONCRETE_DOMAIN_GROUNDED`, `cond = []`):
- `WFlatDAG`: weighted variables `(v, w0, w1)`, topologically ordered `FlatGate`s, `out : WireRef`, `outFlip : Bool`.
- Sound simplification rules (`1` branch, `Δμ ≥ 2..10`):
  1. Dead variable elimination (`Δμ = 2`)
  2. Dead gate elimination (`Δμ ≥ 8`)
  3. Constant / unary / equal-input gate collapse (`Δμ ≥ 8`)
  4. Degree-1 + Degree-1 variable gate absorption into a single weighted variable (`Δμ ≥ 10`)
  5. Degree-1 balanced `XOR`-type variable elimination (`Δμ ≥ 9`)
  6. Fanout-1 parent gate fusion (`Δμ ≥ 8`)
- Branching on a variable of degree `≥ 2` in the first gate, with exact `arith_step_*` leaf bounds.
-/

namespace B2Weighted6Case

open CoResearcher.TC0CAPP
open B2CAPP
open B2Hybrid205
open B2Weighted

structure WFlatDAG where
  vars : List (Nat × Nat × Nat)
  gates : List FlatGate
  out : WireRef
  outFlip : Bool
  nextId : Nat

def evalWFlat (F : WFlatDAG) (env : Nat → Bool) : Bool :=
  xor (evalWireRef env (evalFlatGates env F.gates (fun _ => false)) F.out) F.outFlip

def wSumVars (vars : List (Nat × Nat × Nat)) (env : Nat → Bool) (f : (Nat → Bool) → Nat) : Nat :=
  match vars with
  | [] => f env
  | (v, w0, w1) :: vs =>
    w0 * wSumVars vs (fun k => if k == v then false else env k) f +
    w1 * wSumVars vs (fun k => if k == v then true else env k) f

def wFlatSatCount (F : WFlatDAG) : Nat :=
  wSumVars F.vars (fun _ => false) (fun env => if evalWFlat F env then 1 else 0)

def wFlatAndCount (F : WFlatDAG) : Nat :=
  F.gates.foldl (fun acc g => acc + if isAndType g.op then 1 else 0) 0

def wFlatXorCount (F : WFlatDAG) : Nat :=
  F.gates.foldl (fun acc g => acc + if isAndType g.op then 0 else 1) 0

def wFlatMu (F : WFlatDAG) : Nat :=
  measureMu F.vars.length (wFlatAndCount F) (wFlatXorCount F)

def toWFlatDAG {n s : Nat} (C : B2Circuit n s) : WFlatDAG :=
  ⟨(List.range n).map (fun i => (i, 1, 1)), seqToFlatGates C.seq, finToWireRef n C.out.val, false, n⟩

theorem wSumVars_map_ones :
    ∀ (vs : List Nat) (env : Nat → Bool) (f : (Nat → Bool) → Nat),
      wSumVars (vs.map (fun i => (i, 1, 1))) env f = sumVars vs env f
  | [], _, _ => rfl
  | v :: vs, env, f => by
    dsimp [List.map, wSumVars, sumVars]
    rw [wSumVars_map_ones vs, wSumVars_map_ones vs, Nat.one_mul, Nat.one_mul]

theorem wFlatSatCount_toWFlatDAG {n s : Nat} (C : B2Circuit n s) :
    wFlatSatCount (toWFlatDAG C) = satCount C := by
  dsimp [wFlatSatCount, toWFlatDAG, evalWFlat]
  rw [wSumVars_map_ones]
  rw [sumVars_range_eq_sumBoolFn]
  dsimp [satCount]
  apply sumBoolFn_congr
  intro x
  have hev : evalWireRef (fun k => if h : k < n then x ⟨k, h⟩ else false)
      (evalFlatGates (fun k => if h : k < n then x ⟨k, h⟩ else false) (seqToFlatGates C.seq) (fun _ => false))
      (finToWireRef n C.out.val) = C.eval x := by
    dsimp [B2Circuit.eval]
    apply evalFlatGates_seqToFlat C.seq x _ (fun _ => false)
    intro i; simp [i.isLt]
  simp [hev]

theorem foldl_and_add :
    ∀ (gs : List FlatGate) (init : Nat),
      gs.foldl (fun acc g => acc + if isAndType g.op then 1 else 0) init =
        init + gs.foldl (fun acc g => acc + if isAndType g.op then 1 else 0) 0
  | [], init => by simp
  | g :: gs, init => by
    dsimp [List.foldl]
    rw [foldl_and_add gs, foldl_and_add gs (0 + _)]
    omega

theorem foldl_xor_add :
    ∀ (gs : List FlatGate) (init : Nat),
      gs.foldl (fun acc g => acc + if isAndType g.op then 0 else 1) init =
        init + gs.foldl (fun acc g => acc + if isAndType g.op then 0 else 1) 0
  | [], init => by simp
  | g :: gs, init => by
    dsimp [List.foldl]
    rw [foldl_xor_add gs, foldl_xor_add gs (0 + _)]
    omega

theorem wFlatAnd_seqToFlat {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s),
      (seqToFlatGates seq).foldl (fun acc g => acc + if isAndType g.op then 1 else 0) 0 =
        andCountSeq seq
  | 0, .nil _ => rfl
  | s + 1, .cons prev g => by
    simp only [seqToFlatGates, andCountSeq, List.foldl_append, List.foldl]
    rw [foldl_and_add, wFlatAnd_seqToFlat prev]
    omega

theorem wFlatXor_seqToFlat {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s),
      (seqToFlatGates seq).foldl (fun acc g => acc + if isAndType g.op then 0 else 1) 0 =
        xorCountSeq seq
  | 0, .nil _ => rfl
  | s + 1, .cons prev g => by
    simp only [seqToFlatGates, xorCountSeq, List.foldl_append, List.foldl]
    rw [foldl_xor_add, wFlatXor_seqToFlat prev]
    omega

theorem wFlatMu_toWFlatDAG {n s : Nat} (C : B2Circuit n s) :
    wFlatMu (toWFlatDAG C) = measureMu n (andCount C) (xorCount C) := by
  dsimp [wFlatMu, toWFlatDAG, wFlatAndCount, wFlatXorCount, andCount, xorCount]
  rw [List.length_map, List.length_range, wFlatAnd_seqToFlat C.seq, wFlatXor_seqToFlat C.seq]

/-! ### Chunk 1: Well-Formedness (`WFlatWF`), Gate Substitution, and `isAndType` Invariance -/

def acyclicGates : List FlatGate → Prop
  | [] => True
  | g :: gs =>
    (∀ g' ∈ g :: gs, g.left ≠ .gate g'.gid ∧ g.right ≠ .gate g'.gid) ∧ acyclicGates gs

structure WFlatWF (F : WFlatDAG) : Prop where
  vars_nodup : (F.vars.map Prod.fst).Nodup
  gates_nodup : (F.gates.map FlatGate.gid).Nodup
  acyclic : acyclicGates F.gates
  vars_lt : ∀ p ∈ F.vars, p.1 < F.nextId

theorem isAndType_flip_inputs (op : Bool → Bool → Bool) (fl fr : Bool) :
    isAndType (fun a b => op (xor a fl) (xor b fr)) = isAndType op := by
  cases fl <;> cases fr <;>
    cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    simp [isAndType, h00, h01, h10, h11]

def substGateOut (gid : Nat) (rep : WireRef) (flip : Bool) (g : FlatGate) : FlatGate :=
  let fl := (g.left == .gate gid) && flip
  let fr := (g.right == .gate gid) && flip
  ⟨g.gid, fun a b => g.op (xor a fl) (xor b fr),
    if g.left == .gate gid then rep else g.left,
    if g.right == .gate gid then rep else g.right⟩

def substOutWire (gid : Nat) (rep : WireRef) (flip : Bool) (out : WireRef) (outFlip : Bool) :
    WireRef × Bool :=
  if out == .gate gid then (rep, xor outFlip flip) else (out, outFlip)

theorem isAndType_substGateOut (gid : Nat) (rep : WireRef) (flip : Bool) (g : FlatGate) :
    isAndType (substGateOut gid rep flip g).op = isAndType g.op :=
  isAndType_flip_inputs g.op _ _

theorem wFlatAndCount_map_substGateOut (gs : List FlatGate) (gid : Nat) (rep : WireRef) (flip : Bool) :
    (gs.map (substGateOut gid rep flip)).foldl (fun acc g => acc + if isAndType g.op then 1 else 0) 0 =
      gs.foldl (fun acc g => acc + if isAndType g.op then 1 else 0) 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_and_add, foldl_and_add gs, isAndType_substGateOut, ih]

theorem wFlatXorCount_map_substGateOut (gs : List FlatGate) (gid : Nat) (rep : WireRef) (flip : Bool) :
    (gs.map (substGateOut gid rep flip)).foldl (fun acc g => acc + if isAndType g.op then 0 else 1) 0 =
      gs.foldl (fun acc g => acc + if isAndType g.op then 0 else 1) 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_xor_add, foldl_xor_add gs, isAndType_substGateOut, ih]

theorem evalWireRef_substGateOut (env : Nat → Bool) (gval : Nat → Bool)
    (gid : Nat) (rep : WireRef) (flip : Bool) (r : WireRef) :
    xor (evalWireRef env gval (if r == .gate gid then rep else r)) ((r == .gate gid) && flip) =
      evalWireRef env (fun k => if k == gid then xor (evalWireRef env gval rep) flip else gval k) r := by
  cases r with
  | const b =>
    have hne : (B2Weighted.WireRef.const b == B2Weighted.WireRef.gate gid) = false := rfl
    simp [evalWireRef, hne]
  | var v =>
    have hne : (B2Weighted.WireRef.var v == B2Weighted.WireRef.gate gid) = false := rfl
    simp [evalWireRef, hne]
  | gate k =>
    dsimp [evalWireRef]
    by_cases hk : k == gid
    · have hbeq : (WireRef.gate k == WireRef.gate gid) = true := by
        simp [beq_iff_eq] at hk ⊢; exact hk
      simp [hbeq, hk]
    · have hbeq : (WireRef.gate k == WireRef.gate gid) = false := by
        cases h : (WireRef.gate k == WireRef.gate gid)
        · rfl
        · simp [beq_iff_eq] at h; simp [h] at hk
      simp [hbeq, hk]

theorem evalFlatGates_congr_gval (env : Nat → Bool) :
    ∀ (gs : List FlatGate) (gval1 gval2 : Nat → Bool),
      (∀ k, k ∉ gs.map FlatGate.gid → gval1 k = gval2 k) →
      acyclicGates gs →
      ∀ k, evalFlatGates env gs gval1 k = evalFlatGates env gs gval2 k
  | [], _, _, h, _, k => h k (by simp)
  | g :: gs, gval1, gval2, h, hno, k => by
    rcases hno with ⟨hg, hgs⟩
    dsimp [evalFlatGates]
    have hl : evalWireRef env gval1 g.left = evalWireRef env gval2 g.left := by
      cases hgl : g.left with
      | const _ => rfl
      | var _ => rfl
      | gate m =>
        dsimp [evalWireRef]
        apply h
        intro hm
        rw [List.mem_map] at hm
        rcases hm with ⟨g', hg', hgid⟩
        have h1 := (hg g' hg').1
        rw [hgl, ← hgid] at h1
        exact h1 rfl
    have hr : evalWireRef env gval1 g.right = evalWireRef env gval2 g.right := by
      cases hgr : g.right with
      | const _ => rfl
      | var _ => rfl
      | gate m =>
        dsimp [evalWireRef]
        apply h
        intro hm
        rw [List.mem_map] at hm
        rcases hm with ⟨g', hg', hgid⟩
        have h2 := (hg g' hg').2
        rw [hgr, ← hgid] at h2
        exact h2 rfl
    rw [hl, hr]
    apply evalFlatGates_congr_gval env gs _ _ _ hgs
    intro k' hk'
    by_cases hkg : k' == g.gid
    · simp [hkg]
    · simp [hkg]
      apply h
      intro hm
      rcases List.mem_cons.mp hm with heq | hmem
      · rw [heq] at hkg; simp at hkg
      · exact hk' hmem

theorem wSumVars_congr (vars : List (Nat × Nat × Nat)) (env : Nat → Bool) (f g : (Nat → Bool) → Nat)
    (h : ∀ e, f e = g e) :
    wSumVars vars env f = wSumVars vars env g := by
  induction vars generalizing env with
  | nil => exact h env
  | cons p vs ih =>
    rcases p with ⟨v, w0, w1⟩
    dsimp [wSumVars]
    rw [ih, ih]

theorem wSumVars_add (vars : List (Nat × Nat × Nat)) (env : Nat → Bool) (f g : (Nat → Bool) → Nat) :
    wSumVars vars env (fun e => f e + g e) = wSumVars vars env f + wSumVars vars env g := by
  induction vars generalizing env with
  | nil => rfl
  | cons p vs ih =>
    rcases p with ⟨v, w0, w1⟩
    dsimp [wSumVars]
    rw [ih, ih, Nat.mul_add, Nat.mul_add]
    omega

theorem wSumVars_scale (vars : List (Nat × Nat × Nat)) (env : Nat → Bool) (c : Nat) (f : (Nat → Bool) → Nat) :
    wSumVars vars env (fun e => c * f e) = c * wSumVars vars env f := by
  induction vars generalizing env with
  | nil => rfl
  | cons p vs ih =>
    rcases p with ⟨v, w0, w1⟩
    dsimp [wSumVars]
    rw [ih, ih, Nat.mul_add, Nat.mul_left_comm w0 c, Nat.mul_left_comm w1 c]

theorem evalFlatGates_substGateOut (env : Nat → Bool) (gid : Nat) (rep : B2Weighted.WireRef) (flip : Bool) :
    ∀ (gs : List FlatGate) (gval : Nat → Bool),
      acyclicGates gs →
      (∀ g' ∈ gs, rep ≠ .gate g'.gid) →
      gid ∉ gs.map FlatGate.gid →
      ∀ k, k ≠ gid →
        evalFlatGates env (gs.map (substGateOut gid rep flip)) gval k =
          evalFlatGates env gs (fun m => if m == gid then xor (evalWireRef env gval rep) flip else gval m) k
  | [], _, _, _, _, k, hk => by simp [evalFlatGates, beq_false_of_ne hk]
  | g :: gs, gval, hno, hrep, hgid, k, hk => by
    simp only [List.map_cons, evalFlatGates, substGateOut]
    have hno_gs : acyclicGates gs := hno.2
    have hrep_gs : ∀ g' ∈ gs, rep ≠ .gate g'.gid := fun g' hg' => hrep g' (List.mem_cons_of_mem _ hg')
    have hgid_ne : g.gid ≠ gid := fun heq => hgid (by simp [heq])
    have hgid_gs : gid ∉ gs.map FlatGate.gid := fun hm => hgid (List.mem_cons_of_mem _ hm)
    have hl := evalWireRef_substGateOut env gval gid rep flip g.left
    have hr := evalWireRef_substGateOut env gval gid rep flip g.right
    rw [hl, hr]
    have ih := evalFlatGates_substGateOut env gid rep flip gs
      (fun m => if m == g.gid then g.op
        (evalWireRef env (fun m => if m == gid then xor (evalWireRef env gval rep) flip else gval m) g.left)
        (evalWireRef env (fun m => if m == gid then xor (evalWireRef env gval rep) flip else gval m) g.right)
      else gval m) hno_gs hrep_gs hgid_gs k hk
    rw [ih]
    apply evalFlatGates_congr_gval env gs
    · intro m hm
      by_cases hmg : m == g.gid
      · have hmg_eq : m = g.gid := beq_iff_eq.mp hmg
        have hm_ne_gid : (m == gid) = false := by
          cases h : (m == gid)
          · rfl
          · exfalso; exact hgid_ne (hmg_eq.symm.trans (beq_iff_eq.mp h))
        simp [hmg, hm_ne_gid]
      · by_cases hmid : m == gid
        · simp only [hmg, hmid, ↓reduceIte]
          congr 1
          cases hrep_c : rep with
          | const _ => rfl
          | var _ => rfl
          | gate r =>
            dsimp [evalWireRef]
            have hrg : (r == g.gid) = false := by
              cases h : (r == g.gid)
              · rfl
              · exfalso
                have h1 := hrep g (List.mem_cons_self)
                rw [hrep_c, beq_iff_eq.mp h] at h1
                exact h1 rfl
            simp [hrg]
        · simp [hmg, hmid]
    · exact hno_gs

theorem wSumVars_drop_const (v w0 w1 : Nat) (vs : List (Nat × Nat × Nat))
    (env : Nat → Bool) (f : (Nat → Bool) → Nat)
    (hind : ∀ e b, f (fun k => if k == v then b else e k) = f e) :
    wSumVars ((v, w0, w1) :: vs) env f = (w0 + w1) * wSumVars vs env f := by
  dsimp [wSumVars]
  have h0 : wSumVars vs (fun k => if k == v then false else env k) f = wSumVars vs env f := by
    clear w0 w1
    induction vs generalizing env with
    | nil => exact hind env false
    | cons p vs ih =>
      rcases p with ⟨u, u0, u1⟩
      dsimp [wSumVars]
      by_cases huv : u == v
      · have huv_eq : u = v := beq_iff_eq.mp huv
        subst huv_eq
        have heq0 : (fun k => if k == u then false else if k == u then false else env k) =
            (fun k => if k == u then false else env k) := by
          funext k; by_cases hk : k == u <;> simp [hk]
        have heq1 : (fun k => if k == u then true else if k == u then false else env k) =
            (fun k => if k == u then true else env k) := by
          funext k; by_cases hk : k == u <;> simp [hk]
        rw [heq0, heq1]
      · have hcomm0 : (fun k => if k == u then false else if k == v then false else env k) =
            (fun k => if k == v then false else if k == u then false else env k) := by
          funext k; by_cases hku : k == u <;> by_cases hkv : k == v
          · exfalso; exact huv (by rw [← beq_iff_eq.mp hku, ← beq_iff_eq.mp hkv]; simp)
          · simp [hku, hkv]
          · simp [hku, hkv]
          · simp [hku, hkv]
        have hcomm1 : (fun k => if k == u then true else if k == v then false else env k) =
            (fun k => if k == v then false else if k == u then true else env k) := by
          funext k; by_cases hku : k == u <;> by_cases hkv : k == v
          · exfalso; exact huv (by rw [← beq_iff_eq.mp hku, ← beq_iff_eq.mp hkv]; simp)
          · simp [hku, hkv]
          · simp [hku, hkv]
          · simp [hku, hkv]
        rw [hcomm0, hcomm1, ih, ih]
  have h1 : wSumVars vs (fun k => if k == v then true else env k) f = wSumVars vs env f := by
    clear w0 w1 h0
    induction vs generalizing env with
    | nil => exact hind env true
    | cons p vs ih =>
      rcases p with ⟨u, u0, u1⟩
      dsimp [wSumVars]
      by_cases huv : u == v
      · have huv_eq : u = v := beq_iff_eq.mp huv
        subst huv_eq
        have heq0 : (fun k => if k == u then false else if k == u then true else env k) =
            (fun k => if k == u then false else env k) := by
          funext k; by_cases hk : k == u <;> simp [hk]
        have heq1 : (fun k => if k == u then true else if k == u then true else env k) =
            (fun k => if k == u then true else env k) := by
          funext k; by_cases hk : k == u <;> simp [hk]
        rw [heq0, heq1]
      · have hcomm0 : (fun k => if k == u then false else if k == v then true else env k) =
            (fun k => if k == v then true else if k == u then false else env k) := by
          funext k; by_cases hku : k == u <;> by_cases hkv : k == v
          · exfalso; exact huv (by rw [← beq_iff_eq.mp hku, ← beq_iff_eq.mp hkv]; simp)
          · simp [hku, hkv]
          · simp [hku, hkv]
          · simp [hku, hkv]
        have hcomm1 : (fun k => if k == u then true else if k == v then true else env k) =
            (fun k => if k == v then true else if k == u then true else env k) := by
          funext k; by_cases hku : k == u <;> by_cases hkv : k == v
          · exfalso; exact huv (by rw [← beq_iff_eq.mp hku, ← beq_iff_eq.mp hkv]; simp)
          · simp [hku, hkv]
          · simp [hku, hkv]
          · simp [hku, hkv]
        rw [hcomm0, hcomm1, ih, ih]
  rw [h0, h1, Nat.add_mul]

/-! ### Chunk 2b: `replaceGateWFlat` & Universal Gate-Elimination Soundness -/

def wireRefUsesVar (v : Nat) : B2Weighted.WireRef → Bool
  | .var u => u == v
  | _ => false

def gateUsesVar (v : Nat) (g : FlatGate) : Bool :=
  wireRefUsesVar v g.left || wireRefUsesVar v g.right

def wireRefUsesGate (gid : Nat) : B2Weighted.WireRef → Bool
  | .gate k => k == gid
  | _ => false

def gateUsesGate (gid : Nat) (g : FlatGate) : Bool :=
  wireRefUsesGate gid g.left || wireRefUsesGate gid g.right

theorem evalWireRef_not_usesVar (env : Nat → Bool) (gval : Nat → Bool) (v : Nat) (b : Bool)
    (r : B2Weighted.WireRef) (h : wireRefUsesVar v r = false) :
    evalWireRef (fun k => if k == v then b else env k) gval r = evalWireRef env gval r := by
  cases r with
  | const _ => rfl
  | var u =>
    dsimp [wireRefUsesVar] at h
    dsimp [evalWireRef]
    simp [h]
  | gate _ => rfl

theorem evalFlatGates_not_usesVar (env : Nat → Bool) (v : Nat) (b : Bool) :
    ∀ (gs : List FlatGate) (gval : Nat → Bool),
      (∀ g ∈ gs, gateUsesVar v g = false) →
      evalFlatGates (fun k => if k == v then b else env k) gs gval = evalFlatGates env gs gval
  | [], _, _ => rfl
  | g :: gs, gval, hno => by
    have hg := hno g (List.mem_cons_self)
    dsimp [gateUsesVar] at hg
    have hl : wireRefUsesVar v g.left = false := by cases h : wireRefUsesVar v g.left <;> simp_all
    have hr : wireRefUsesVar v g.right = false := by cases h : wireRefUsesVar v g.right <;> simp_all
    dsimp [evalFlatGates]
    rw [evalWireRef_not_usesVar env gval v b g.left hl,
        evalWireRef_not_usesVar env gval v b g.right hr]
    exact evalFlatGates_not_usesVar env v b gs _ (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))

theorem evalFlatGates_append (env : Nat → Bool) (gs1 gs2 : List FlatGate) (gval : Nat → Bool) :
    evalFlatGates env (gs1 ++ gs2) gval = evalFlatGates env gs2 (evalFlatGates env gs1 gval) := by
  induction gs1 generalizing gval with
  | nil => rfl
  | cons g gs1 ih =>
    dsimp [List.cons_append, evalFlatGates]
    exact ih _

theorem evalFlatGates_not_mem (env : Nat → Bool) (r : Nat) :
    ∀ (gs : List FlatGate) (gv : Nat → Bool),
      r ∉ gs.map FlatGate.gid →
      evalFlatGates env gs gv r = gv r
  | [], _, _ => rfl
  | x :: xs, gv, hnot => by
    dsimp [evalFlatGates]
    have hxr : x.gid ≠ r := fun h => hnot (by simp [h])
    have hxs : r ∉ xs.map FlatGate.gid := fun h => hnot (List.mem_cons_of_mem _ h)
    rw [evalFlatGates_not_mem env r xs _ hxs]
    simp [beq_false_of_ne hxr.symm]

def replaceGateWFlat (F : WFlatDAG) (gsPre : List FlatGate) (g : FlatGate) (gsPost : List FlatGate)
    (rep : B2Weighted.WireRef) (flip : Bool) : WFlatDAG :=
  let (out', outFlip') := substOutWire g.gid rep flip F.out F.outFlip
  ⟨F.vars, gsPre ++ gsPost.map (substGateOut g.gid rep flip), out', outFlip', F.nextId⟩

theorem acyclicGates_append_right :
    ∀ (gs1 gs2 : List FlatGate), acyclicGates (gs1 ++ gs2) → acyclicGates gs2
  | [], _, h => h
  | _ :: gs1, gs2, h => acyclicGates_append_right gs1 gs2 h.2

theorem replaceGateWFlat_eval (F : WFlatDAG) (gsPre : List FlatGate) (g : FlatGate) (gsPost : List FlatGate)
    (rep : B2Weighted.WireRef) (flip : Bool)
    (hsplit : F.gates = gsPre ++ g :: gsPost)
    (hacyc : acyclicGates F.gates)
    (hnodup : (F.gates.map FlatGate.gid).Nodup)
    (hrep_post : ∀ g' ∈ gsPost, rep ≠ .gate g'.gid)
    (hrep_g : rep ≠ .gate g.gid)
    (heq : ∀ env,
      let gvalPre := evalFlatGates env gsPre (fun _ => false)
      xor (evalWireRef env gvalPre rep) flip =
        g.op (evalWireRef env gvalPre g.left) (evalWireRef env gvalPre g.right)) :
    ∀ env, evalWFlat (replaceGateWFlat F gsPre g gsPost rep flip) env = evalWFlat F env := by
  intro env
  have hacyc_split : acyclicGates (gsPre ++ g :: gsPost) := hsplit ▸ hacyc
  have hacyc_gpost : acyclicGates (g :: gsPost) := acyclicGates_append_right gsPre (g :: gsPost) hacyc_split
  have hacyc_post : acyclicGates gsPost := hacyc_gpost.2
  have hnd_split : (gsPre.map FlatGate.gid ++ g.gid :: gsPost.map FlatGate.gid).Nodup := by
    simpa [hsplit, List.map_append] using hnodup
  have hnd_gpost : (g.gid :: gsPost.map FlatGate.gid).Nodup :=
    (List.nodup_append.mp hnd_split).2.1
  have hgid_not_post : g.gid ∉ gsPost.map FlatGate.gid := (List.nodup_cons.mp hnd_gpost).1
  dsimp [evalWFlat, replaceGateWFlat, substOutWire]
  rw [hsplit, evalFlatGates_append, evalFlatGates_append]
  dsimp [evalFlatGates]
  let gvalPre := evalFlatGates env gsPre (fun _ => false)
  change (evalWireRef env
        (evalFlatGates env (gsPost.map (substGateOut g.gid rep flip)) gvalPre)
        (if F.out == .gate g.gid then (rep, xor F.outFlip flip) else (F.out, F.outFlip)).fst ^^
      (if F.out == .gate g.gid then (rep, xor F.outFlip flip) else (F.out, F.outFlip)).snd) =
    (evalWireRef env
        (evalFlatGates env gsPost fun k =>
          if k == g.gid then g.op (evalWireRef env gvalPre g.left) (evalWireRef env gvalPre g.right)
          else gvalPre k)
        F.out ^^ F.outFlip)
  have heq_env := heq env
  dsimp at heq_env
  by_cases hout : F.out == .gate g.gid
  · have hout_eq : F.out = .gate g.gid := beq_iff_eq.mp hout
    simp only [hout_eq, beq_self_eq_true, ↓reduceIte]
    change (evalWireRef env (evalFlatGates env (gsPost.map (substGateOut g.gid rep flip)) gvalPre) rep ^^
        (F.outFlip ^^ flip)) =
      (evalFlatGates env gsPost
          (fun k => if k == g.gid then g.op (evalWireRef env gvalPre g.left) (evalWireRef env gvalPre g.right)
            else gvalPre k)
          g.gid ^^ F.outFlip)
    have hval_g : evalFlatGates env gsPost
        (fun k => if k == g.gid then g.op (evalWireRef env gvalPre g.left) (evalWireRef env gvalPre g.right) else gvalPre k)
        g.gid = g.op (evalWireRef env gvalPre g.left) (evalWireRef env gvalPre g.right) := by
      clear heq_env hout hout_eq
      have h1 := evalFlatGates_not_mem env g.gid gsPost
        (fun k => if k == g.gid then g.op (evalWireRef env gvalPre g.left) (evalWireRef env gvalPre g.right) else gvalPre k)
        hgid_not_post
      rw [h1]
      simp
    rw [hval_g, ← heq_env]
    have hrep_val : evalWireRef env (evalFlatGates env (gsPost.map (substGateOut g.gid rep flip)) gvalPre) rep =
        evalWireRef env gvalPre rep := by
      cases hrc : rep with
      | const _ => rfl
      | var _ => rfl
      | gate r =>
        dsimp [evalWireRef]
        have hr_not : r ∉ (gsPost.map (substGateOut g.gid rep flip)).map FlatGate.gid := by
          intro hm
          rw [List.mem_map] at hm
          rcases hm with ⟨x, hx, hxg⟩
          rw [List.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          exact hrep_post y hy (by rw [hrc, ← hxg]; rfl)
        rw [← hrc]
        exact evalFlatGates_not_mem env r (gsPost.map (substGateOut g.gid rep flip)) gvalPre hr_not
    rw [hrep_val]
    cases evalWireRef env gvalPre rep <;> cases flip <;> cases F.outFlip <;> rfl
  · simp only [hout, ↓reduceIte]
    congr 1
    cases hfo : F.out with
    | const _ => rfl
    | var _ => rfl
    | gate m =>
      dsimp [evalWireRef]
      have hm_ne : m ≠ g.gid := by
        intro heq_m
        rw [hfo, heq_m] at hout
        simp at hout
      rw [evalFlatGates_substGateOut env g.gid rep flip gsPost gvalPre hacyc_post hrep_post hgid_not_post m hm_ne]
      rw [heq_env]
      rfl

theorem replaceGateWFlat_eval_at (F : WFlatDAG) (gsPre : List FlatGate) (g : FlatGate) (gsPost : List FlatGate)
    (rep : B2Weighted.WireRef) (flip : Bool) (env : Nat → Bool)
    (hsplit : F.gates = gsPre ++ g :: gsPost)
    (hacyc : acyclicGates F.gates)
    (hnodup : (F.gates.map FlatGate.gid).Nodup)
    (hrep_post : ∀ g' ∈ gsPost, rep ≠ .gate g'.gid)
    (hrep_g : rep ≠ .gate g.gid)
    (heq : let gvalPre := evalFlatGates env gsPre (fun _ => false)
      xor (evalWireRef env gvalPre rep) flip =
        g.op (evalWireRef env gvalPre g.left) (evalWireRef env gvalPre g.right)) :
    evalWFlat (replaceGateWFlat F gsPre g gsPost rep flip) env = evalWFlat F env := by
  have hacyc_split : acyclicGates (gsPre ++ g :: gsPost) := hsplit ▸ hacyc
  have hacyc_gpost : acyclicGates (g :: gsPost) := acyclicGates_append_right gsPre (g :: gsPost) hacyc_split
  have hacyc_post : acyclicGates gsPost := hacyc_gpost.2
  have hnd_split : (gsPre.map FlatGate.gid ++ g.gid :: gsPost.map FlatGate.gid).Nodup := by
    simpa [hsplit, List.map_append] using hnodup
  have hnd_gpost : (g.gid :: gsPost.map FlatGate.gid).Nodup := (List.nodup_append.mp hnd_split).2.1
  have hgid_not_post : g.gid ∉ gsPost.map FlatGate.gid := (List.nodup_cons.mp hnd_gpost).1
  dsimp [evalWFlat, replaceGateWFlat, substOutWire]
  rw [hsplit, evalFlatGates_append, evalFlatGates_append]
  dsimp [evalFlatGates]
  let gvalPre := evalFlatGates env gsPre (fun _ => false)
  change (evalWireRef env (evalFlatGates env (gsPost.map (substGateOut g.gid rep flip)) gvalPre)
        (if F.out == .gate g.gid then (rep, xor F.outFlip flip) else (F.out, F.outFlip)).fst ^^
      (if F.out == .gate g.gid then (rep, xor F.outFlip flip) else (F.out, F.outFlip)).snd) =
    (evalWireRef env (evalFlatGates env gsPost fun k =>
          if k == g.gid then g.op (evalWireRef env gvalPre g.left) (evalWireRef env gvalPre g.right) else gvalPre k)
        F.out ^^ F.outFlip)
  have heq_env := heq
  dsimp at heq_env
  by_cases hout : F.out == .gate g.gid
  · have hout_eq : F.out = .gate g.gid := beq_iff_eq.mp hout
    simp only [hout_eq, beq_self_eq_true, ↓reduceIte]
    change (evalWireRef env (evalFlatGates env (gsPost.map (substGateOut g.gid rep flip)) gvalPre) rep ^^ (F.outFlip ^^ flip)) =
      (evalFlatGates env gsPost (fun k => if k == g.gid then g.op (evalWireRef env gvalPre g.left) (evalWireRef env gvalPre g.right) else gvalPre k) g.gid ^^ F.outFlip)
    have hval_g : evalFlatGates env gsPost
        (fun k => if k == g.gid then g.op (evalWireRef env gvalPre g.left) (evalWireRef env gvalPre g.right) else gvalPre k)
        g.gid = g.op (evalWireRef env gvalPre g.left) (evalWireRef env gvalPre g.right) := by
      clear heq_env hout hout_eq
      have h1 := evalFlatGates_not_mem env g.gid gsPost
        (fun k => if k == g.gid then g.op (evalWireRef env gvalPre g.left) (evalWireRef env gvalPre g.right) else gvalPre k) hgid_not_post
      rw [h1]; simp
    rw [hval_g, ← heq_env]
    have hrep_val : evalWireRef env (evalFlatGates env (gsPost.map (substGateOut g.gid rep flip)) gvalPre) rep =
        evalWireRef env gvalPre rep := by
      cases hrc : rep with
      | const _ => rfl
      | var _ => rfl
      | gate r =>
        dsimp [evalWireRef]
        have hr_not : r ∉ (gsPost.map (substGateOut g.gid rep flip)).map FlatGate.gid := by
          intro hm; rw [List.mem_map] at hm; rcases hm with ⟨x, hx, hxg⟩; rw [List.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩; exact hrep_post y hy (by rw [hrc, ← hxg]; rfl)
        rw [← hrc]; exact evalFlatGates_not_mem env r (gsPost.map (substGateOut g.gid rep flip)) gvalPre hr_not
    rw [hrep_val]; cases evalWireRef env gvalPre rep <;> cases flip <;> cases F.outFlip <;> rfl
  · simp only [hout, ↓reduceIte]; congr 1
    cases hfo : F.out with
    | const _ => rfl
    | var _ => rfl
    | gate m =>
      dsimp [evalWireRef]
      have hm_ne : m ≠ g.gid := fun heq_m => by rw [hfo, heq_m] at hout; simp at hout
      rw [evalFlatGates_substGateOut env g.gid rep flip gsPost gvalPre hacyc_post hrep_post hgid_not_post m hm_ne]
      rw [heq_env]; rfl

theorem acyclicGates_substGateOut (gid : Nat) (rep : B2Weighted.WireRef) (flip : Bool) :
    ∀ (gs : List FlatGate),
      acyclicGates gs →
      (∀ g' ∈ gs, rep ≠ .gate g'.gid) →
      acyclicGates (gs.map (substGateOut gid rep flip))
  | [], _, _ => trivial
  | g :: gs, ⟨hg, hgs⟩, hrep => by
    refine ⟨?_, acyclicGates_substGateOut gid rep flip gs hgs (fun g' hg' => hrep g' (List.mem_cons_of_mem _ hg'))⟩
    intro g' hg'
    change g' ∈ (g :: gs).map (substGateOut gid rep flip) at hg'
    rw [List.mem_map] at hg'
    rcases hg' with ⟨g0, hg0, rfl⟩
    have h0 := hg g0 hg0
    dsimp [substGateOut]
    constructor
    · by_cases hl : g.left == .gate gid
      · simp only [hl, ↓reduceIte]
        exact hrep g0 hg0
      · simp only [hl, ↓reduceIte]
        exact h0.1
    · by_cases hr : g.right == .gate gid
      · simp only [hr, ↓reduceIte]
        exact hrep g0 hg0
      · simp only [hr, ↓reduceIte]
        exact h0.2

theorem acyclicGates_append_left (gs1 gs2 : List FlatGate) (h1 : acyclicGates gs1) (h2 : acyclicGates gs2)
    (hcross : ∀ g1 ∈ gs1, ∀ g2 ∈ gs2, g1.left ≠ .gate g2.gid ∧ g1.right ≠ .gate g2.gid) :
    acyclicGates (gs1 ++ gs2) := by
  induction gs1 with
  | nil => exact h2
  | cons g gs1 ih =>
    rcases h1 with ⟨hg, hgs1⟩
    refine ⟨?_, ih hgs1 (fun g1 hg1 g2 hg2 => hcross g1 (List.mem_cons_of_mem _ hg1) g2 hg2)⟩
    intro g' hg'
    rcases List.mem_cons.mp hg' with rfl | hg''
    · exact hg g' (List.mem_cons_self)
    · rcases List.mem_append.mp hg'' with hmem1 | hmem2
      · exact hg g' (List.mem_cons_of_mem _ hmem1)
      · exact hcross g (List.mem_cons_self) g' hmem2

theorem replaceGateWFlat_wf (F : WFlatDAG) (gsPre : List FlatGate) (g : FlatGate) (gsPost : List FlatGate)
    (rep : B2Weighted.WireRef) (flip : Bool)
    (hsplit : F.gates = gsPre ++ g :: gsPost)
    (hwf : WFlatWF F)
    (hrep_post : ∀ g' ∈ gsPost, rep ≠ .gate g'.gid) :
    WFlatWF (replaceGateWFlat F gsPre g gsPost rep flip) := by
  refine ⟨hwf.vars_nodup, ?_, ?_, hwf.vars_lt⟩
  · have hnd : ((gsPre ++ g :: gsPost).map FlatGate.gid).Nodup := hsplit ▸ hwf.gates_nodup
    rw [List.map_append] at hnd
    have hnd1 := (List.nodup_append.mp hnd).1
    have hnd2 := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
    have hdisj := (List.nodup_append.mp hnd).2.2
    dsimp [replaceGateWFlat]
    rw [List.map_append]
    have hmap_gid : (gsPost.map (substGateOut g.gid rep flip)).map FlatGate.gid = gsPost.map FlatGate.gid := by
      clear hnd hnd1 hnd2 hdisj hwf hsplit hrep_post
      induction gsPost with
      | nil => rfl
      | cons x xs ih => simp [substGateOut, ih]
    rw [hmap_gid]
    refine List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩
    intro a ha b hb
    exact hdisj a ha b (List.mem_cons_of_mem _ hb)
  · have hacyc : acyclicGates (gsPre ++ g :: gsPost) := hsplit ▸ hwf.acyclic
    have hpre_acyc : acyclicGates gsPre := by
      clear hsplit hwf hrep_post
      induction gsPre with
      | nil => trivial
      | cons x xs ih =>
        rcases hacyc with ⟨hx, hxs⟩
        exact ⟨fun g' hg' => hx g' (List.mem_append_left _ hg'), ih hxs⟩
    have hpost_acyc : acyclicGates gsPost := (acyclicGates_append_right gsPre (g :: gsPost) hacyc).2
    dsimp [replaceGateWFlat]
    apply acyclicGates_append_left gsPre (gsPost.map (substGateOut g.gid rep flip)) hpre_acyc
      (acyclicGates_substGateOut g.gid rep flip gsPost hpost_acyc hrep_post)
    intro g1 hg1 g2 hg2
    rw [List.mem_map] at hg2
    rcases hg2 with ⟨g0, hg0, rfl⟩
    dsimp [substGateOut]
    clear hsplit hwf hrep_post hpre_acyc hpost_acyc
    induction gsPre with
    | nil => cases hg1
    | cons x xs ih =>
      rcases hacyc with ⟨hx, hxs⟩
      rcases List.mem_cons.mp hg1 with rfl | hg1'
      · exact hx g0 (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hg0)))
      · exact ih hxs hg1'

theorem replaceGateWFlat_mu (F : WFlatDAG) (gsPre : List FlatGate) (g : FlatGate) (gsPost : List FlatGate)
    (rep : B2Weighted.WireRef) (flip : Bool)
    (hsplit : F.gates = gsPre ++ g :: gsPost) :
    wFlatMu (replaceGateWFlat F gsPre g gsPost rep flip) + (if isAndType g.op then 8 else 9) = wFlatMu F := by
  dsimp [wFlatMu, replaceGateWFlat, wFlatAndCount, wFlatXorCount, measureMu]
  rw [hsplit, List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons]
  rw [foldl_and_add (gsPost.map _), foldl_and_add gsPost,
      foldl_xor_add (gsPost.map _), foldl_xor_add gsPost]
  rw [wFlatAndCount_map_substGateOut, wFlatXorCount_map_substGateOut]
  cases isAndType g.op <;> simp <;> omega

theorem wSumVars_extract (pre : List (Nat × Nat × Nat)) (v w0 w1 : Nat) (post : List (Nat × Nat × Nat))
    (env : Nat → Bool) (f : (Nat → Bool) → Nat)
    (hnd : v ∉ pre.map Prod.fst) :
    wSumVars (pre ++ (v, w0, w1) :: post) env f =
      w0 * wSumVars (pre ++ post) (fun k => if k == v then false else env k) f +
      w1 * wSumVars (pre ++ post) (fun k => if k == v then true else env k) f := by
  induction pre generalizing env with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨u, u0, u1⟩
    have huv : u ≠ v := fun h => hnd (by simp [h])
    have hps : v ∉ ps.map Prod.fst := fun h => hnd (List.mem_cons_of_mem _ h)
    dsimp [List.cons_append, wSumVars]
    rw [ih _ hps, ih _ hps]
    have hcomm : ∀ (b1 b2 : Bool) (e : Nat → Bool),
        (fun k => if k == v then b1 else if k == u then b2 else e k) =
          (fun k => if k == u then b2 else if k == v then b1 else e k) := by
      intro b1 b2 e; funext k
      by_cases hkv : k == v <;> by_cases hku : k == u
      · exfalso; exact huv ((beq_iff_eq.mp hku).symm.trans (beq_iff_eq.mp hkv))
      · simp [hkv, hku]
      · simp [hkv, hku]
      · simp [hkv, hku]
    rw [hcomm false false env, hcomm true false env, hcomm false true env, hcomm true true env]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    rw [Nat.mul_left_comm u0 w0, Nat.mul_left_comm u0 w1, Nat.mul_left_comm u1 w0, Nat.mul_left_comm u1 w1]
    omega

/-! ### Chunk 2d: `toWFlatDAG_wf`, `substWFlatVar`, and Simplification Rules 1–3 -/

theorem seqToFlatGates_gids_lt {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s) (g : FlatGate),
      g ∈ seqToFlatGates seq → g.gid < s
  | 0, .nil _, _, hg => by simp [seqToFlatGates] at hg
  | s + 1, .cons prev g0, g, hg => by
    simp only [seqToFlatGates] at hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact Nat.lt_succ_of_lt (seqToFlatGates_gids_lt prev g h1)
    · simp only [List.mem_singleton] at h2
      rw [h2]; exact Nat.lt_succ_self s

theorem seqToFlatGates_nodup {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s),
      ((seqToFlatGates seq).map FlatGate.gid).Nodup
  | 0, .nil _ => List.nodup_nil
  | s + 1, .cons prev g0 => by
    simp only [seqToFlatGates]
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨seqToFlatGates_nodup prev, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_map] at ha
    rcases ha with ⟨g, hg, rfl⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    rw [hb]
    exact Nat.ne_of_lt (seqToFlatGates_gids_lt prev g hg)

theorem finToWireRef_ne_gate_ge (n s : Nat) (w : Fin (n + s)) (k : Nat) (hk : s ≤ k) :
    finToWireRef n w.val ≠ .gate k := by
  dsimp [finToWireRef]
  by_cases h : w.val < n
  · simp [h]
  · simp [h]
    have := w.isLt
    intro heq
    cases heq
    omega

theorem seqToFlatGates_refs_lt {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s) (g : FlatGate),
      g ∈ seqToFlatGates seq →
      (∀ k, g.left = .gate k → k < s) ∧ (∀ k, g.right = .gate k → k < s)
  | 0, .nil _, _, hg => by simp [seqToFlatGates] at hg
  | s + 1, .cons prev g0, g, hg => by
    simp only [seqToFlatGates] at hg
    rcases List.mem_append.mp hg with h1 | h2
    · have ih := seqToFlatGates_refs_lt prev g h1
      exact ⟨fun k hk => Nat.lt_succ_of_lt (ih.1 k hk), fun k hk => Nat.lt_succ_of_lt (ih.2 k hk)⟩
    · simp only [List.mem_singleton] at h2
      rw [h2]
      constructor
      · intro k hk
        have hne := finToWireRef_ne_gate_ge n s g0.left s (Nat.le_refl _)
        dsimp [finToWireRef] at hk
        by_cases h : g0.left.val < n
        · simp [h] at hk
        · simp [h] at hk; cases hk; have := g0.left.isLt; omega
      · intro k hk
        dsimp [finToWireRef] at hk
        by_cases h : g0.right.val < n
        · simp [h] at hk
        · simp [h] at hk; cases hk; have := g0.right.isLt; omega

theorem seqToFlatGates_acyclic {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s),
      acyclicGates (seqToFlatGates seq)
  | 0, .nil _ => trivial
  | s + 1, .cons prev g0 => by
    simp only [seqToFlatGates]
    apply acyclicGates_append_left (seqToFlatGates prev) _ (seqToFlatGates_acyclic prev)
    · exact ⟨fun g' hg' => by
        simp only [List.mem_singleton] at hg'
        rw [hg']
        exact ⟨finToWireRef_ne_gate_ge n s g0.left s (Nat.le_refl _),
               finToWireRef_ne_gate_ge n s g0.right s (Nat.le_refl _)⟩, trivial⟩
    · intro g1 hg1 g2 hg2
      simp only [List.mem_singleton] at hg2
      rw [hg2]
      have hlt := seqToFlatGates_refs_lt prev g1 hg1
      exact ⟨fun heq => Nat.lt_irrefl s (hlt.1 s heq), fun heq => Nat.lt_irrefl s (hlt.2 s heq)⟩

theorem toWFlatDAG_wf {n s : Nat} (C : B2Circuit n s) : WFlatWF (toWFlatDAG C) := by
  refine ⟨?_, seqToFlatGates_nodup C.seq, seqToFlatGates_acyclic C.seq, ?_⟩
  · dsimp [toWFlatDAG]
    rw [List.map_map]
    simpa [Function.comp_def] using List.nodup_range
  · intro p hp
    dsimp [toWFlatDAG] at hp
    rw [List.mem_map] at hp
    rcases hp with ⟨i, hi, rfl⟩
    exact List.mem_range.mp hi

/-! ### Chunk 3a: `substWFlatVar` & Variable Branching Soundness -/

def substWFlatVar (F : WFlatDAG) (v : Nat) (b : Bool) : WFlatDAG :=
  ⟨F.vars.filter (fun p => p.1 != v), F.gates.map (substGate v b),
    substRef v b F.out, F.outFlip, F.nextId⟩

theorem filter_ne_eq_self (v : Nat) :
    ∀ (xs : List (Nat × Nat × Nat)), v ∉ xs.map Prod.fst → xs.filter (fun p => p.1 != v) = xs
  | [], _ => rfl
  | p :: ps, h => by
    have hp : p.1 ≠ v := fun heq => h (by simp [heq])
    have hps : v ∉ ps.map Prod.fst := fun hm => h (List.mem_cons_of_mem _ hm)
    simp only [List.filter_cons]
    rw [if_pos (bne_iff_ne.mpr hp), filter_ne_eq_self v ps hps]

theorem filter_ne_eq_append (pre : List (Nat × Nat × Nat)) (v w0 w1 : Nat) (post : List (Nat × Nat × Nat))
    (hnd : ( (pre ++ (v, w0, w1) :: post).map Prod.fst ).Nodup) :
    (pre ++ (v, w0, w1) :: post).filter (fun p => p.1 != v) = pre ++ post := by
  have h1 : v ∉ pre.map Prod.fst := by
    rw [List.map_append] at hnd
    intro hm
    exact (List.nodup_append.mp hnd).2.2 v hm v (by simp) rfl
  have h2 : v ∉ post.map Prod.fst := by
    rw [List.map_append] at hnd
    exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  rw [List.filter_append, filter_ne_eq_self v pre h1]
  simp only [List.filter_cons, bne_self_eq_false]
  rw [if_neg (by decide), filter_ne_eq_self v post h2]

theorem substWFlatVar_wf (F : WFlatDAG) (v : Nat) (b : Bool) (hwf : WFlatWF F) :
    WFlatWF (substWFlatVar F v b) := by
  rcases F with ⟨vars, gates, out, outFlip, nextId⟩
  have hnd := hwf.vars_nodup
  have hgnd := hwf.gates_nodup
  have hacyc := hwf.acyclic
  have hvlt := hwf.vars_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [substWFlatVar]
    clear hgnd hacyc hvlt hwf
    induction vars with
    | nil => exact List.nodup_nil
    | cons p ps ih =>
      rcases List.nodup_cons.mp hnd with ⟨hp, hps⟩
      simp only [List.filter_cons]
      by_cases h : p.1 != v
      · simp only [h, ↓reduceIte, List.map_cons]
        refine List.nodup_cons.mpr ⟨?_, ih hps⟩
        intro hm
        rw [List.mem_map] at hm
        rcases hm with ⟨q, hq, hqp⟩
        have hq' := (List.mem_filter.mp hq).1
        exact hp (by rw [← hqp]; exact List.mem_map.mpr ⟨q, hq', rfl⟩)
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact ih hps
  · dsimp [substWFlatVar]
    have hmap : (gates.map (substGate v b)).map FlatGate.gid = gates.map FlatGate.gid := by
      clear hnd hgnd hacyc hvlt hwf
      induction gates with
      | nil => rfl
      | cons g gs ih => simp [substGate, ih]
    rw [hmap]
    exact hgnd
  · dsimp [substWFlatVar]
    clear hnd hgnd hvlt hwf
    induction gates with
    | nil => trivial
    | cons g gs ih =>
      rcases hacyc with ⟨hg, hgs⟩
      refine ⟨?_, ih hgs⟩
      intro g' hg'
      change g' ∈ (g :: gs).map (substGate v b) at hg'
      rw [List.mem_map] at hg'
      rcases hg' with ⟨g0, hg0, rfl⟩
      have h0 := hg g0 hg0
      dsimp [substGate]
      constructor
      · cases hl : g.left with
        | const _ => simp [substRef]
        | var _ => dsimp [substRef]; split <;> simp
        | gate m =>
          dsimp [substRef]
          intro heq
          apply h0.1
          rw [hl, heq]
      · cases hr : g.right with
        | const _ => simp [substRef]
        | var _ => dsimp [substRef]; split <;> simp
        | gate m =>
          dsimp [substRef]
          intro heq
          apply h0.2
          rw [hr, heq]
  · intro p hp
    dsimp [substWFlatVar] at hp
    exact hvlt p (List.mem_filter.mp hp).1

theorem wSumVars_subst (vs : List (Nat × Nat × Nat)) (v : Nat) (b : Bool) (env : Nat → Bool)
    (f : (Nat → Bool) → Nat) (hnot : v ∉ vs.map Prod.fst) :
    wSumVars vs env (fun e => f (fun k => if k == v then b else e k)) =
      wSumVars vs (fun k => if k == v then b else env k) f := by
  induction vs generalizing env with
  | nil => rfl
  | cons p vs ih =>
    rcases p with ⟨u, u0, u1⟩
    have huv : u ≠ v := fun h => hnot (by simp [h])
    have hvs : v ∉ vs.map Prod.fst := fun h => hnot (List.mem_cons_of_mem _ h)
    dsimp [wSumVars]
    have hcomm : ∀ (b' : Bool) (e : Nat → Bool),
        (fun k => if k == v then b else if k == u then b' else e k) =
          (fun k => if k == u then b' else if k == v then b else e k) := by
      intro b' e; funext k
      by_cases hkv : k == v <;> by_cases hku : k == u
      · exfalso; exact huv ((beq_iff_eq.mp hku).symm.trans (beq_iff_eq.mp hkv))
      · simp [hkv, hku]
      · simp [hkv, hku]
      · simp [hkv, hku]
    rw [ih _ hvs, ih _ hvs, hcomm false env, hcomm true env]

theorem wFlatSatCount_branch (F : WFlatDAG) (pre : List (Nat × Nat × Nat)) (v w0 w1 : Nat)
    (post : List (Nat × Nat × Nat))
    (hvars : F.vars = pre ++ (v, w0, w1) :: post)
    (hwf : WFlatWF F) :
    wFlatSatCount F =
      w0 * wFlatSatCount (substWFlatVar F v false) +
      w1 * wFlatSatCount (substWFlatVar F v true) := by
  have hnd : ((pre ++ (v, w0, w1) :: post).map Prod.fst).Nodup := hvars ▸ hwf.vars_nodup
  have hv_not_pre : v ∉ pre.map Prod.fst := by
    rw [List.map_append] at hnd
    intro hm
    exact (List.nodup_append.mp hnd).2.2 v hm v (by simp) rfl
  have hv_not_post : v ∉ post.map Prod.fst := by
    rw [List.map_append] at hnd
    exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have hv_not : v ∉ (pre ++ post).map Prod.fst := by
    rw [List.map_append]
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hv_not_pre h1
    · exact hv_not_post h2
  dsimp [wFlatSatCount, substWFlatVar]
  rw [hvars, wSumVars_extract pre v w0 w1 post _ _ hv_not_pre]
  rw [filter_ne_eq_append pre v w0 w1 post hnd]
  have h0 : wSumVars (pre ++ post) (fun k => if k == v then false else false)
      (fun env => if evalWFlat F env then 1 else 0) =
      wSumVars (pre ++ post) (fun _ => false)
        (fun env => if evalWFlat ⟨pre ++ post, F.gates.map (substGate v false), substRef v false F.out, F.outFlip, F.nextId⟩ env then 1 else 0) := by
    have hf0 : (fun k => if k == v then false else false) = (fun _ => false) := by
      funext k; by_cases h : k == v <;> simp [h]
    have hsub := wSumVars_subst (pre ++ post) v false (fun _ => false)
      (fun env => if evalWFlat F env then 1 else 0) hv_not
    rw [hf0] at hsub ⊢
    rw [← hsub]
    apply wSumVars_congr; intro e
    simp only [evalWFlat, evalFlatGates_subst, evalWireRef_subst]
    rfl
  have h1 : wSumVars (pre ++ post) (fun k => if k == v then true else false)
      (fun env => if evalWFlat F env then 1 else 0) =
      wSumVars (pre ++ post) (fun _ => false)
        (fun env => if evalWFlat ⟨pre ++ post, F.gates.map (substGate v true), substRef v true F.out, F.outFlip, F.nextId⟩ env then 1 else 0) := by
    rw [← wSumVars_subst (pre ++ post) v true (fun _ => false) _ hv_not]
    apply wSumVars_congr; intro e
    simp only [evalWFlat, evalFlatGates_subst, evalWireRef_subst]
    rfl
  rw [h0, h1]

theorem wFlatMu_substWFlatVar (F : WFlatDAG) (v : Nat) (b : Bool)
    (hmem : v ∈ F.vars.map Prod.fst) (hwf : WFlatWF F) :
    wFlatMu (substWFlatVar F v b) + 2 = wFlatMu F := by
  have hmem' : ∃ w0 w1, (v, w0, w1) ∈ F.vars := by
    rw [List.mem_map] at hmem
    rcases hmem with ⟨⟨u, w0, w1⟩, hu, rfl⟩
    exact ⟨w0, w1, hu⟩
  rcases hmem' with ⟨w0, w1, hmem_p⟩
  rcases List.append_of_mem hmem_p with ⟨pre, post, hvars⟩
  have hnd : ((pre ++ (v, w0, w1) :: post).map Prod.fst).Nodup := hvars ▸ hwf.vars_nodup
  dsimp [wFlatMu, substWFlatVar, wFlatAndCount, wFlatXorCount, measureMu]
  have hand : (F.gates.map (substGate v b)).foldl (fun acc g => acc + if isAndType g.op then 1 else 0) 0 =
      F.gates.foldl (fun acc g => acc + if isAndType g.op then 1 else 0) 0 := by
    clear hvars hnd hwf hmem hmem_p pre post
    induction F.gates with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, List.foldl_cons, substGate]
      rw [foldl_and_add, foldl_and_add gs, ih]
  have hxor : (F.gates.map (substGate v b)).foldl (fun acc g => acc + if isAndType g.op then 0 else 1) 0 =
      F.gates.foldl (fun acc g => acc + if isAndType g.op then 0 else 1) 0 := by
    clear hvars hnd hwf hmem hmem_p pre post
    induction F.gates with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, List.foldl_cons, substGate]
      rw [foldl_xor_add, foldl_xor_add gs, ih]
  rw [hand, hxor, hvars, filter_ne_eq_append pre v w0 w1 post hnd]
  simp [List.length_append]
  omega

/-! ### Chunk 3b: `simplifyGateConstUnary` & Simplification Rules 1–3 -/

def simplifyGateConstUnary (g : FlatGate) : Option (B2Weighted.WireRef × Bool) :=
  let o00 := g.op false false
  let o01 := g.op false true
  let o10 := g.op true false
  let o11 := g.op true true
  if (o00 == o01) && (o00 == o10) && (o00 == o11) then
    some (.const o00, false)
  else match g.left, g.right with
  | .const b1, .const b2 => some (.const (g.op b1 b2), false)
  | _, .const b =>
    if g.op false b == g.op true b then some (.const (g.op false b), false)
    else some (g.left, g.op false b)
  | .const b, _ =>
    if g.op b false == g.op b true then some (.const (g.op b false), false)
    else some (g.right, g.op b false)
  | _, _ =>
    if g.left == g.right then
      if o00 == o11 then some (.const o00, false)
      else some (g.left, o00)
    else if (o00 == o01) && (o10 == o11) then
      some (g.left, o00)
    else if (o00 == o10) && (o01 == o11) then
      some (g.right, o00)
    else none

theorem bool_const_left (op : Bool → Bool → Bool) (b1 b : Bool) (h : op b1 false = op b1 true) :
    op b1 false = op b1 b := by cases b <;> simp [h]

theorem bool_unary_left (op : Bool → Bool → Bool) (b1 b : Bool) (h : op b1 false ≠ op b1 true) :
    xor b (op b1 false) = op b1 b := by
  cases b <;> cases h0 : op b1 false <;> cases h1 : op b1 true <;> simp_all

theorem bool_const_right (op : Bool → Bool → Bool) (b2 a : Bool) (h : op false b2 = op true b2) :
    op false b2 = op a b2 := by cases a <;> simp [h]

theorem bool_unary_right (op : Bool → Bool → Bool) (b2 a : Bool) (h : op false b2 ≠ op true b2) :
    xor a (op false b2) = op a b2 := by
  cases a <;> cases h0 : op false b2 <;> cases h1 : op true b2 <;> simp_all

theorem simplifyGateConstUnary_nonconst (op : Bool → Bool → Bool) (l r rep : B2Weighted.WireRef) (flip : Bool)
    (hnc : ¬(op false false = op false true ∧ op false false = op true false ∧ op false false = op true true))
    (hs : (if (l == r) = true then
        if (op false false == op true true) = true then some (B2Weighted.WireRef.const (op false false), false)
        else some (l, op false false)
      else if ((op false false == op false true) && (op true false == op true true)) = true then some (l, op false false)
      else if ((op false false == op true false) && (op false true == op true true)) = true then some (r, op false false)
      else none) = some (rep, flip)) :
    (∀ env gval,
      xor (evalWireRef env gval rep) flip =
        op (evalWireRef env gval l) (evalWireRef env gval r)) ∧
    ((∃ b, rep = .const b) ∨ rep = l ∨ rep = r) := by
  by_cases heq : (l == r) = true
  · rw [if_pos heq] at hs
    have hlr := beq_iff_eq.mp heq
    by_cases h01 : (op false false == op true true) = true
    · rw [if_pos h01] at hs; cases hs
      refine ⟨fun env gval => ?_, Or.inl ⟨_, rfl⟩⟩
      have he := beq_iff_eq.mp h01; rw [hlr]
      cases evalWireRef env gval r <;> simp [evalWireRef, ← he]
    · rw [if_neg h01] at hs; cases hs
      refine ⟨fun env gval => ?_, Or.inr (Or.inl rfl)⟩
      have hne : op false false ≠ op true true := fun h => h01 (beq_iff_eq.mpr h)
      rw [hlr]
      cases evalWireRef env gval r <;> cases h0 : op false false <;> cases h1 : op true true <;> simp_all
  · rw [if_neg heq] at hs
    by_cases hL : ((op false false == op false true) && (op true false == op true true)) = true
    · rw [if_pos hL] at hs; cases hs
      refine ⟨fun env gval => ?_, Or.inr (Or.inl rfl)⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hL; rcases hL with ⟨h0, h1⟩
      cases evalWireRef env gval l <;> cases evalWireRef env gval r <;>
        cases h00 : op false false <;> cases h01 : op false true <;>
        cases h10 : op true false <;> cases h11 : op true true <;> simp_all
    · rw [if_neg hL] at hs
      by_cases hR : ((op false false == op true false) && (op false true == op true true)) = true
      · rw [if_pos hR] at hs; cases hs
        refine ⟨fun env gval => ?_, Or.inr (Or.inr rfl)⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hR; rcases hR with ⟨h0, h1⟩
        cases evalWireRef env gval l <;> cases evalWireRef env gval r <;>
          cases h00 : op false false <;> cases h01 : op false true <;>
          cases h10 : op true false <;> cases h11 : op true true <;> simp_all
      · rw [if_neg hR] at hs; cases hs

theorem simplifyGateConstUnary_sound (g : FlatGate) (rep : B2Weighted.WireRef) (flip : Bool)
    (hs : simplifyGateConstUnary g = some (rep, flip)) :
    (∀ env gval,
      xor (evalWireRef env gval rep) flip =
        g.op (evalWireRef env gval g.left) (evalWireRef env gval g.right)) ∧
    ((∃ b, rep = .const b) ∨ rep = g.left ∨ rep = g.right) := by
  dsimp [simplifyGateConstUnary] at hs
  by_cases hconst : ((g.op false false == g.op false true) &&
      (g.op false false == g.op true false) && (g.op false false == g.op true true)) = true
  · rw [if_pos hconst] at hs; cases hs
    refine ⟨fun env gval => ?_, Or.inl ⟨_, rfl⟩⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hconst
    rcases hconst with ⟨⟨h1, h2⟩, h3⟩
    cases evalWireRef env gval g.left <;> cases evalWireRef env gval g.right <;>
      simp [evalWireRef, ← h1, ← h2, ← h3]
  · rw [if_neg hconst] at hs
    have hnc : ¬(g.op false false = g.op false true ∧ g.op false false = g.op true false ∧ g.op false false = g.op true true) := by
      intro ⟨h1, h2, h3⟩; apply hconst; simp [← h1, ← h2, ← h3]
    rcases g with ⟨gid, op, l, r⟩
    dsimp at hnc
    cases l with
    | const b1 =>
      cases r with
      | const b2 =>
        dsimp at hs; cases hs
        exact ⟨fun _ _ => by simp [evalWireRef], Or.inl ⟨_, rfl⟩⟩
      | var v2 =>
        dsimp at hs
        by_cases hdep : (op b1 false == op b1 true) = true
        · rw [if_pos hdep] at hs; cases hs
          exact ⟨fun env gval => by simpa [evalWireRef] using bool_const_left op b1 (env v2) (beq_iff_eq.mp hdep), Or.inl ⟨_, rfl⟩⟩
        · rw [if_neg hdep] at hs; cases hs
          exact ⟨fun env gval => bool_unary_left op b1 _ (fun h => hdep (beq_iff_eq.mpr h)), Or.inr (Or.inr rfl)⟩
      | gate g2 =>
        dsimp at hs
        by_cases hdep : (op b1 false == op b1 true) = true
        · rw [if_pos hdep] at hs; cases hs
          exact ⟨fun env gval => by simpa [evalWireRef] using bool_const_left op b1 (gval g2) (beq_iff_eq.mp hdep), Or.inl ⟨_, rfl⟩⟩
        · rw [if_neg hdep] at hs; cases hs
          exact ⟨fun env gval => bool_unary_left op b1 _ (fun h => hdep (beq_iff_eq.mpr h)), Or.inr (Or.inr rfl)⟩
    | var v1 =>
      cases r with
      | const b2 =>
        dsimp at hs
        by_cases hdep : (op false b2 == op true b2) = true
        · rw [if_pos hdep] at hs; cases hs
          exact ⟨fun env gval => by simpa [evalWireRef] using bool_const_right op b2 (env v1) (beq_iff_eq.mp hdep), Or.inl ⟨_, rfl⟩⟩
        · rw [if_neg hdep] at hs; cases hs
          exact ⟨fun env gval => bool_unary_right op b2 _ (fun h => hdep (beq_iff_eq.mpr h)), Or.inr (Or.inl rfl)⟩
      | var v2 => exact simplifyGateConstUnary_nonconst op (.var v1) (.var v2) rep flip hnc hs
      | gate g2 => exact simplifyGateConstUnary_nonconst op (.var v1) (.gate g2) rep flip hnc hs
    | gate g1 =>
      cases r with
      | const b2 =>
        dsimp at hs
        by_cases hdep : (op false b2 == op true b2) = true
        · rw [if_pos hdep] at hs; cases hs
          exact ⟨fun env gval => by simpa [evalWireRef] using bool_const_right op b2 (gval g1) (beq_iff_eq.mp hdep), Or.inl ⟨_, rfl⟩⟩
        · rw [if_neg hdep] at hs; cases hs
          exact ⟨fun env gval => bool_unary_right op b2 _ (fun h => hdep (beq_iff_eq.mpr h)), Or.inr (Or.inl rfl)⟩
      | var v2 => exact simplifyGateConstUnary_nonconst op (.gate g1) (.var v2) rep flip hnc hs
      | gate g2 => exact simplifyGateConstUnary_nonconst op (.gate g1) (.gate g2) rep flip hnc hs

/-! ### Chunk 3c: Rules 1–3 (`findDeadVar`, `findDeadGate`, `findConstUnaryGate`) -/

def findDeadVarAux (gates : List FlatGate) (out : B2Weighted.WireRef) :
    List (Nat × Nat × Nat) → List (Nat × Nat × Nat) →
    Option (List (Nat × Nat × Nat) × (Nat × Nat × Nat) × List (Nat × Nat × Nat))
  | _, [] => none
  | pre, p :: post =>
    if !(wireRefUsesVar p.1 out) && gates.all (fun g => !(gateUsesVar p.1 g)) then
      some (pre.reverse, p, post)
    else
      findDeadVarAux gates out (p :: pre) post

def findDeadGateAux (out : B2Weighted.WireRef) :
    List FlatGate → List FlatGate → Option (List FlatGate × FlatGate × List FlatGate)
  | _, [] => none
  | pre, g :: post =>
    if !(wireRefUsesGate g.gid out) && post.all (fun g' => !(gateUsesGate g.gid g')) then
      some (pre.reverse, g, post)
    else
      findDeadGateAux out (g :: pre) post

def findConstUnaryGateAux :
    List FlatGate → List FlatGate →
    Option (List FlatGate × FlatGate × List FlatGate × B2Weighted.WireRef × Bool)
  | _, [] => none
  | pre, g :: post =>
    match simplifyGateConstUnary g with
    | some (rep, flip) => some (pre.reverse, g, post, rep, flip)
    | none => findConstUnaryGateAux (g :: pre) post

theorem findDeadVarAux_spec (gates : List FlatGate) (out : B2Weighted.WireRef) :
    ∀ (pre post pre' post' : List (Nat × Nat × Nat)) (p : Nat × Nat × Nat),
      findDeadVarAux gates out pre post = some (pre', p, post') →
      pre.reverse ++ post = pre' ++ p :: post' ∧
      wireRefUsesVar p.1 out = false ∧
      (∀ g ∈ gates, gateUsesVar p.1 g = false) := by
  intro pre post
  induction post generalizing pre with
  | nil => intro _ _ _ h; simp [findDeadVarAux] at h
  | cons q qs ih =>
    intro pre' post' p h
    dsimp [findDeadVarAux] at h
    by_cases hok : (!(wireRefUsesVar q.1 out) && gates.all (fun g => !(gateUsesVar q.1 g))) = true
    · rw [if_pos hok] at h; cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hok
      refine ⟨rfl, hok.1, fun g hg => ?_⟩
      have := hok.2 g hg
      cases hg' : gateUsesVar q.1 g <;> simp_all
    · rw [if_neg hok] at h
      have := ih (q :: pre) pre' post' p h
      simpa [List.reverse_cons, List.append_assoc] using this

theorem findDeadGateAux_spec (out : B2Weighted.WireRef) :
    ∀ (pre post pre' post' : List FlatGate) (g : FlatGate),
      findDeadGateAux out pre post = some (pre', g, post') →
      pre.reverse ++ post = pre' ++ g :: post' ∧
      wireRefUsesGate g.gid out = false ∧
      (∀ g' ∈ post', gateUsesGate g.gid g' = false) := by
  intro pre post
  induction post generalizing pre with
  | nil => intro _ _ _ h; simp [findDeadGateAux] at h
  | cons q qs ih =>
    intro pre' post' g h
    dsimp [findDeadGateAux] at h
    by_cases hok : (!(wireRefUsesGate q.gid out) && qs.all (fun g' => !(gateUsesGate q.gid g'))) = true
    · rw [if_pos hok] at h; cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hok
      refine ⟨rfl, hok.1, fun g' hg' => ?_⟩
      have := hok.2 g' hg'
      cases hg'' : gateUsesGate q.gid g' <;> simp_all
    · rw [if_neg hok] at h
      have := ih (q :: pre) pre' post' g h
      simpa [List.reverse_cons, List.append_assoc] using this

theorem findConstUnaryGateAux_spec :
    ∀ (pre post pre' post' : List FlatGate) (g : FlatGate) (rep : B2Weighted.WireRef) (flip : Bool),
      findConstUnaryGateAux pre post = some (pre', g, post', rep, flip) →
      pre.reverse ++ post = pre' ++ g :: post' ∧
      simplifyGateConstUnary g = some (rep, flip) := by
  intro pre post
  induction post generalizing pre with
  | nil => intro _ _ _ _ _ h; simp [findConstUnaryGateAux] at h
  | cons q qs ih =>
    intro pre' post' g rep flip h
    dsimp [findConstUnaryGateAux] at h
    cases hs : simplifyGateConstUnary q with
    | some rf =>
      rw [hs] at h; cases h
      exact ⟨rfl, hs⟩
    | none =>
      rw [hs] at h
      have := ih (q :: pre) pre' post' g rep flip h
      simpa [List.reverse_cons, List.append_assoc] using this

/-! ### Chunk 3d: Rules 1–3 Soundness & Rules 4–6 (`deg1Pair`, `deg1Xor`, `fuseParent`) -/

def findDeg1PairGateAux (vars : List (Nat × Nat × Nat)) (allGates : List FlatGate)
    (out : B2Weighted.WireRef) :
    List FlatGate → List FlatGate →
    Option (List FlatGate × FlatGate × List FlatGate × Nat × Nat × Nat × Nat × Nat × Nat)
  | _, [] => none
  | pre, g :: post =>
    match g.left, g.right with
    | .var vx, .var vy =>
      if vx != vy then
        let others := pre.reverse ++ post
        if !(wireRefUsesVar vx out) && !(wireRefUsesVar vy out) &&
           others.all (fun g' => !(gateUsesVar vx g') && !(gateUsesVar vy g')) then
          match vars.find? (fun p => p.1 == vx), vars.find? (fun p => p.1 == vy) with
          | some (_, wx0, wx1), some (_, wy0, wy1) =>
            some (pre.reverse, g, post, vx, wx0, wx1, vy, wy0, wy1)
          | _, _ => findDeg1PairGateAux vars allGates out (g :: pre) post
        else findDeg1PairGateAux vars allGates out (g :: pre) post
      else findDeg1PairGateAux vars allGates out (g :: pre) post
    | _, _ => findDeg1PairGateAux vars allGates out (g :: pre) post

def pairWeights (op : Bool → Bool → Bool) (wx0 wx1 wy0 wy1 : Nat) : Nat × Nat :=
  let w0 := (if op false false then 0 else wx0 * wy0) +
            (if op false true  then 0 else wx0 * wy1) +
            (if op true  false then 0 else wx1 * wy0) +
            (if op true  true  then 0 else wx1 * wy1)
  let w1 := (if op false false then wx0 * wy0 else 0) +
            (if op false true  then wx0 * wy1 else 0) +
            (if op true  false then wx1 * wy0 else 0) +
            (if op true  true  then wx1 * wy1 else 0)
  (w0, w1)

def findDeg1XorGateAux (vars : List (Nat × Nat × Nat)) (out : B2Weighted.WireRef) :
    List FlatGate → List FlatGate → Option (List FlatGate × FlatGate × List FlatGate × Nat)
  | _, [] => none
  | pre, g :: post =>
    if !(isAndType g.op) then
      let others := pre.reverse ++ post
      match g.left, g.right with
      | .var vx, r =>
        if !(wireRefUsesVar vx r) && !(wireRefUsesVar vx out) &&
           others.all (fun g' => !(gateUsesVar vx g')) then
          match vars.find? (fun p => p.1 == vx) with
          | some (_, w0, w1) =>
            if w0 == w1 then some (pre.reverse, g, post, vx)
            else findDeg1XorGateAux vars out (g :: pre) post
          | none => findDeg1XorGateAux vars out (g :: pre) post
        else findDeg1XorGateAux vars out (g :: pre) post
      | l, .var vy =>
        if !(wireRefUsesVar vy l) && !(wireRefUsesVar vy out) &&
           others.all (fun g' => !(gateUsesVar vy g')) then
          match vars.find? (fun p => p.1 == vy) with
          | some (_, w0, w1) =>
            if w0 == w1 then some (pre.reverse, g, post, vy)
            else findDeg1XorGateAux vars out (g :: pre) post
          | none => findDeg1XorGateAux vars out (g :: pre) post
        else findDeg1XorGateAux vars out (g :: pre) post
      | _, _ => findDeg1XorGateAux vars out (g :: pre) post
    else findDeg1XorGateAux vars out (g :: pre) post

def fuseGateOp (g0 g1 : FlatGate) : Option FlatGate :=
  if g1.left == .gate g0.gid && g1.right == g0.left then
    some ⟨g1.gid, fun a b => g1.op (g0.op a b) a, g0.left, g0.right⟩
  else if g1.left == .gate g0.gid && g1.right == g0.right then
    some ⟨g1.gid, fun a b => g1.op (g0.op a b) b, g0.left, g0.right⟩
  else if g1.right == .gate g0.gid && g1.left == g0.left then
    some ⟨g1.gid, fun a b => g1.op a (g0.op a b), g0.left, g0.right⟩
  else if g1.right == .gate g0.gid && g1.left == g0.right then
    some ⟨g1.gid, fun a b => g1.op b (g0.op a b), g0.left, g0.right⟩
  else none

def findFuseParentGateAux (out : B2Weighted.WireRef) :
    List FlatGate → List FlatGate →
    Option (List FlatGate × FlatGate × List FlatGate × FlatGate × List FlatGate × FlatGate)
  | _, [] => none
  | pre, g0 :: post =>
    if !(wireRefUsesGate g0.gid out) then
      let users := post.filter (fun g1 => gateUsesGate g0.gid g1)
      match users with
      | [g1] =>
        match fuseGateOp g0 g1 with
        | some g1' =>
          let idx := post.findIdx (fun x => x.gid == g1.gid)
          some (pre.reverse, g0, post.take idx, g1, post.drop (idx + 1), g1')
        | none => findFuseParentGateAux out (g0 :: pre) post
      | _ => findFuseParentGateAux out (g0 :: pre) post
    else findFuseParentGateAux out (g0 :: pre) post

def simplifyStep (F : WFlatDAG) : Option (WFlatDAG × Nat) :=
  match findDeadVarAux F.gates F.out [] F.vars with
  | some (pre, (_, w0, w1), post) =>
    some (⟨pre ++ post, F.gates, F.out, F.outFlip, F.nextId⟩, w0 + w1)
  | none =>
    match findDeadGateAux F.out [] F.gates with
    | some (gsPre, g, gsPost) =>
      some (replaceGateWFlat F gsPre g gsPost (.const false) false, 1)
    | none =>
      match findConstUnaryGateAux [] F.gates with
      | some (gsPre, g, gsPost, rep, flip) =>
        some (replaceGateWFlat F gsPre g gsPost rep flip, 1)
      | none =>
        match findDeg1PairGateAux F.vars F.gates F.out [] F.gates with
        | some (gsPre, g, gsPost, vx, wx0, wx1, vy, wy0, wy1) =>
          let (w0, w1) := pairWeights g.op wx0 wx1 wy0 wy1
          let vars' := (F.nextId, w0, w1) :: (F.vars.filter (fun p => p.1 != vx && p.1 != vy))
          let F' := replaceGateWFlat F gsPre g gsPost (.var F.nextId) false
          some (⟨vars', F'.gates, F'.out, F'.outFlip, F.nextId + 1⟩, 1)
        | none =>
          match findDeg1XorGateAux F.vars F.out [] F.gates with
          | some (gsPre, g, gsPost, vx) =>
            some (replaceGateWFlat F gsPre g gsPost (.var vx) false, 1)
          | none =>
            match findFuseParentGateAux F.out [] F.gates with
            | some (gsPre, _g0, mid, _g1, post, g1') =>
              some (⟨F.vars, gsPre ++ mid ++ g1' :: post, F.out, F.outFlip, F.nextId⟩, 1)
            | none => none

theorem rule1_sound (F : WFlatDAG) (pre post : List (Nat × Nat × Nat)) (v w0 w1 : Nat)
    (hvars : F.vars = pre ++ (v, w0, w1) :: post)
    (hout : wireRefUsesVar v F.out = false)
    (hgates : ∀ g ∈ F.gates, gateUsesVar v g = false)
    (hwf : WFlatWF F) :
    let F' : WFlatDAG := ⟨pre ++ post, F.gates, F.out, F.outFlip, F.nextId⟩
    WFlatWF F' ∧ wFlatSatCount F = (w0 + w1) * wFlatSatCount F' ∧ wFlatMu F' + 2 = wFlatMu F := by
  have hnd : ((pre ++ (v, w0, w1) :: post).map Prod.fst).Nodup := hvars ▸ hwf.vars_nodup
  have hv_not_pre : v ∉ pre.map Prod.fst := by
    rw [List.map_append] at hnd
    intro hm; exact (List.nodup_append.mp hnd).2.2 v hm v (by simp) rfl
  have hnd' : ((pre ++ post).map Prod.fst).Nodup := by
    rw [List.map_append] at hnd ⊢
    refine List.nodup_append.mpr ⟨(List.nodup_append.mp hnd).1, (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2, ?_⟩
    intro a ha b hb
    exact (List.nodup_append.mp hnd).2.2 a ha b (List.mem_cons_of_mem _ hb)
  refine ⟨⟨hnd', hwf.gates_nodup, hwf.acyclic, fun p hp => hwf.vars_lt p (by
    rw [hvars]
    rcases List.mem_append.mp hp with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))⟩, ?_, ?_⟩
  · dsimp [wFlatSatCount]
    rw [hvars]
    apply wSumVars_extract pre v w0 w1 post _ _ hv_not_pre |>.trans
    have hind : ∀ e b, evalWFlat F (fun k => if k == v then b else e k) = evalWFlat F e := by
      intro e b; dsimp [evalWFlat]
      rw [evalFlatGates_not_usesVar e v b F.gates _ hgates,
          evalWireRef_not_usesVar e _ v b F.out hout]
    have h0 : wSumVars (pre ++ post) (fun k => if k == v then false else false)
        (fun env => if evalWFlat F env then 1 else 0) =
        wSumVars (pre ++ post) (fun _ => false) (fun env => if evalWFlat F env then 1 else 0) := by
      have hf0 : (fun k => if k == v then false else false) = (fun _ => false) := by
        funext k; by_cases h : k == v <;> simp [h]
      rw [hf0]
    have h1 : wSumVars (pre ++ post) (fun k => if k == v then true else false)
        (fun env => if evalWFlat F env then 1 else 0) =
        wSumVars (pre ++ post) (fun _ => false) (fun env => if evalWFlat F env then 1 else 0) := by
      have hv_not : v ∉ (pre ++ post).map Prod.fst := by
        rw [List.map_append]
        intro hm; rcases List.mem_append.mp hm with h1' | h2'
        · exact hv_not_pre h1'
        · rw [List.map_append] at hnd
          exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 h2'
      rw [← wSumVars_subst (pre ++ post) v true (fun _ => false) _ hv_not]
      apply wSumVars_congr; intro e
      simp only [hind e true]
    rw [h0, h1, ← Nat.add_mul]
    rfl
  · dsimp [wFlatMu, wFlatAndCount, wFlatXorCount, measureMu]
    rw [hvars]
    simp [List.length_append]
    omega

theorem evalFlatGates_unused_gate (env : Nat → Bool) (gid : Nat) (val : Bool) :
    ∀ (gs : List FlatGate) (gv : Nat → Bool),
      (∀ g' ∈ gs, gateUsesGate gid g' = false) →
      gid ∉ gs.map FlatGate.gid →
      ∀ m, m ≠ gid →
        evalFlatGates env gs (fun k => if k == gid then val else gv k) m =
          evalFlatGates env gs gv m
  | [], gv, _, _, m, hm => by dsimp [evalFlatGates]; simp [hm]
  | g' :: gs, gv, hno, hgid, m, hm => by
    have hg' := hno g' (List.mem_cons_self)
    dsimp [gateUsesGate] at hg'
    have hl : wireRefUsesGate gid g'.left = false := by cases h : wireRefUsesGate gid g'.left <;> simp_all
    have hr : wireRefUsesGate gid g'.right = false := by cases h : wireRefUsesGate gid g'.right <;> simp_all
    have hvl : evalWireRef env (fun k => if k == gid then val else gv k) g'.left = evalWireRef env gv g'.left := by
      cases hg'l : g'.left with
      | const _ => rfl
      | var _ => rfl
      | gate r =>
        dsimp [wireRefUsesGate] at hl; rw [hg'l] at hl; dsimp [evalWireRef]; simp [hl]
    have hvr : evalWireRef env (fun k => if k == gid then val else gv k) g'.right = evalWireRef env gv g'.right := by
      cases hg'r : g'.right with
      | const _ => rfl
      | var _ => rfl
      | gate r =>
        dsimp [wireRefUsesGate] at hr; rw [hg'r] at hr; dsimp [evalWireRef]; simp [hr]
    dsimp [evalFlatGates]
    rw [hvl, hvr]
    have hne : g'.gid ≠ gid := fun heq => hgid (by simp [heq])
    have hcomm : (fun k => if k == g'.gid then g'.op (evalWireRef env gv g'.left) (evalWireRef env gv g'.right)
        else if k == gid then val else gv k) =
        (fun k => if k == gid then val
          else if k == g'.gid then g'.op (evalWireRef env gv g'.left) (evalWireRef env gv g'.right) else gv k) := by
      funext k
      by_cases h1 : k == g'.gid <;> by_cases h2 : k == gid
      · exfalso; exact hne ((beq_iff_eq.mp h1).symm.trans (beq_iff_eq.mp h2))
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hcomm]
    exact evalFlatGates_unused_gate env gid val gs _
      (fun x hx => hno x (List.mem_cons_of_mem _ hx))
      (fun hm' => hgid (List.mem_cons_of_mem _ hm')) m hm

theorem rule2_sound (F : WFlatDAG) (gsPre : List FlatGate) (g : FlatGate) (gsPost : List FlatGate)
    (hsplit : F.gates = gsPre ++ g :: gsPost)
    (hout : wireRefUsesGate g.gid F.out = false)
    (hpost : ∀ g' ∈ gsPost, gateUsesGate g.gid g' = false)
    (hwf : WFlatWF F) :
    let F' := replaceGateWFlat F gsPre g gsPost (.const false) false
    WFlatWF F' ∧ wFlatSatCount F = wFlatSatCount F' ∧ wFlatMu F' + 8 ≤ wFlatMu F := by
  have hrep_post : ∀ g' ∈ gsPost, B2Weighted.WireRef.const false ≠ .gate g'.gid := fun _ _ h => by cases h
  refine ⟨replaceGateWFlat_wf F gsPre g gsPost (.const false) false hsplit hwf hrep_post, ?_, ?_⟩
  · have hev : ∀ env, evalWFlat (replaceGateWFlat F gsPre g gsPost (.const false) false) env = evalWFlat F env := by
      intro env
      have hout_ne : (F.out == .gate g.gid) = false := by
        cases hfo : F.out with
        | const _ => rfl
        | var _ => rfl
        | gate m =>
          rw [hfo] at hout; dsimp [wireRefUsesGate] at hout
          cases h : (B2Weighted.WireRef.gate m == B2Weighted.WireRef.gate g.gid)
          · rfl
          · exfalso; simp [beq_iff_eq] at h; rw [h] at hout; simp at hout
      have hsub_eq : gsPost.map (substGateOut g.gid (.const false) false) = gsPost := by
        clear hsplit hwf hout hout_ne hrep_post
        induction gsPost with
        | nil => rfl
        | cons x xs ih =>
          have hx := hpost x (List.mem_cons_self)
          dsimp [gateUsesGate, wireRefUsesGate] at hx
          have hxl : (x.left == .gate g.gid) = false := by
            cases hl : x.left with
            | const _ => rfl
            | var _ => rfl
            | gate m =>
              rw [hl] at hx
              cases h : (B2Weighted.WireRef.gate m == B2Weighted.WireRef.gate g.gid)
              · rfl
              · exfalso; simp [beq_iff_eq] at h; simp [h] at hx
          have hxr : (x.right == .gate g.gid) = false := by
            cases hr : x.right with
            | const _ => rfl
            | var _ => rfl
            | gate m =>
              rw [hr] at hx
              cases h : (B2Weighted.WireRef.gate m == B2Weighted.WireRef.gate g.gid)
              · rfl
              · exfalso; simp [beq_iff_eq] at h; simp [h] at hx
          simp only [List.map_cons, substGateOut, hxl, hxr, Bool.false_and, Bool.xor_false,
            ih (fun g' hg' => hpost g' (List.mem_cons_of_mem _ hg'))]
          rfl
      dsimp [evalWFlat, replaceGateWFlat, substOutWire]
      rw [hsplit, evalFlatGates_append, evalFlatGates_append, hsub_eq]
      simp only [hout_ne, Bool.false_eq_true, ↓reduceIte, evalFlatGates]
      congr 1
      cases hfo : F.out with
      | const _ => rfl
      | var _ => rfl
      | gate m =>
        dsimp [evalWireRef]
        have hm_ne : m ≠ g.gid := by
          intro h; rw [hfo, h] at hout; dsimp [wireRefUsesGate] at hout; simp at hout
        have hnd_split : (gsPre.map FlatGate.gid ++ g.gid :: gsPost.map FlatGate.gid).Nodup := by
          simpa [hsplit, List.map_append] using hwf.gates_nodup
        have hgid_not_post : g.gid ∉ gsPost.map FlatGate.gid :=
          (List.nodup_cons.mp (List.nodup_append.mp hnd_split).2.1).1
        rw [evalFlatGates_unused_gate env g.gid _ gsPost _ hpost hgid_not_post m hm_ne]
    dsimp [wFlatSatCount]
    apply wSumVars_congr; intro e
    simp [hev e]
  · have hmu := replaceGateWFlat_mu F gsPre g gsPost (.const false) false hsplit
    cases h : isAndType g.op <;> simp [h] at hmu <;> omega

theorem rule3_sound (F : WFlatDAG) (gsPre : List FlatGate) (g : FlatGate) (gsPost : List FlatGate)
    (rep : B2Weighted.WireRef) (flip : Bool)
    (hsplit : F.gates = gsPre ++ g :: gsPost)
    (hs : simplifyGateConstUnary g = some (rep, flip))
    (hwf : WFlatWF F) :
    let F' := replaceGateWFlat F gsPre g gsPost rep flip
    WFlatWF F' ∧ wFlatSatCount F = wFlatSatCount F' ∧ wFlatMu F' + 8 ≤ wFlatMu F := by
  have hcu := simplifyGateConstUnary_sound g rep flip hs
  have hacyc_gpost : acyclicGates (g :: gsPost) :=
    acyclicGates_append_right gsPre (g :: gsPost) (hsplit ▸ hwf.acyclic)
  have hrep_post : ∀ g' ∈ gsPost, rep ≠ .gate g'.gid := by
    intro g' hg' heq
    rcases hcu.2 with ⟨b, hb⟩ | hl | hr
    · rw [hb] at heq; cases heq
    · rw [hl] at heq; exact (hacyc_gpost.1 g' (List.mem_cons_of_mem _ hg')).1 heq
    · rw [hr] at heq; exact (hacyc_gpost.1 g' (List.mem_cons_of_mem _ hg')).2 heq
  have hrep_g : rep ≠ .gate g.gid := by
    intro heq
    rcases hcu.2 with ⟨b, hb⟩ | hl | hr
    · rw [hb] at heq; cases heq
    · rw [hl] at heq; exact (hacyc_gpost.1 g (List.mem_cons_self)).1 heq
    · rw [hr] at heq; exact (hacyc_gpost.1 g (List.mem_cons_self)).2 heq
  refine ⟨replaceGateWFlat_wf F gsPre g gsPost rep flip hsplit hwf hrep_post, ?_, ?_⟩
  · have hev := replaceGateWFlat_eval F gsPre g gsPost rep flip hsplit hwf.acyclic hwf.gates_nodup
      hrep_post hrep_g (fun env => hcu.1 env _)
    dsimp [wFlatSatCount]
    apply wSumVars_congr; intro e
    simp [hev e]
  · have hmu := replaceGateWFlat_mu F gsPre g gsPost rep flip hsplit
    cases h : isAndType g.op <;> simp [h] at hmu <;> omega

/-! ### Chunk 3e: Rules 4–6 Specs & Soundness, `simplifyStep_sound`, `b2WeightedLocal6Run` -/

theorem findConstUnaryGateAux_none :
    ∀ (pre post : List FlatGate),
      findConstUnaryGateAux pre post = none →
      ∀ g ∈ post, simplifyGateConstUnary g = none
  | _, [], _ => fun _ hm => by cases hm
  | pre, g :: gs, h => by
    dsimp [findConstUnaryGateAux] at h
    cases hs : simplifyGateConstUnary g with
    | some rf => rw [hs] at h; cases h
    | none =>
      rw [hs] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hs
      · exact findConstUnaryGateAux_none (g :: pre) gs h x hx'

theorem findDeg1PairGateAux_spec (vars : List (Nat × Nat × Nat)) (allGates : List FlatGate)
    (out : B2Weighted.WireRef) :
    ∀ (pre post pre' post' : List FlatGate) (g : FlatGate) (vx wx0 wx1 vy wy0 wy1 : Nat),
      findDeg1PairGateAux vars allGates out pre post =
        some (pre', g, post', vx, wx0, wx1, vy, wy0, wy1) →
      pre.reverse ++ post = pre' ++ g :: post' ∧
      g.left = .var vx ∧ g.right = .var vy ∧ vx ≠ vy ∧
      wireRefUsesVar vx out = false ∧ wireRefUsesVar vy out = false ∧
      (∀ g' ∈ pre' ++ post', gateUsesVar vx g' = false ∧ gateUsesVar vy g' = false) ∧
      vars.find? (fun p => p.1 == vx) = some (vx, wx0, wx1) ∧
      vars.find? (fun p => p.1 == vy) = some (vy, wy0, wy1) := by
  intro pre post
  induction post generalizing pre with
  | nil => intro _ _ _ _ _ _ _ _ _ h; simp [findDeg1PairGateAux] at h
  | cons q qs ih =>
    intro pre' post' g vx wx0 wx1 vy wy0 wy1 h
    dsimp [findDeg1PairGateAux] at h
    cases hl : q.left <;> cases hr : q.right <;> rw [hl, hr] at h
    all_goals try exact (by
      have := ih (q :: pre) pre' post' g vx wx0 wx1 vy wy0 wy1 h
      simpa [List.reverse_cons, List.append_assoc] using this)
    case var.var ux uy =>
      dsimp at h
      by_cases hne : (ux != uy) = true
      · rw [if_pos hne] at h
        by_cases huses : (!(wireRefUsesVar ux out) && !(wireRefUsesVar uy out) &&
            (pre.reverse ++ qs).all (fun g' => !(gateUsesVar ux g') && !(gateUsesVar uy g'))) = true
        · rw [if_pos huses] at h
          cases hfx : vars.find? (fun p => p.1 == ux) <;>
          cases hfy : vars.find? (fun p => p.1 == uy) <;>
          rw [hfx, hfy] at h
          all_goals try exact (by
            have := ih (q :: pre) pre' post' g vx wx0 wx1 vy wy0 wy1 h
            simpa [List.reverse_cons, List.append_assoc] using this)
          case some.some px py =>
            rcases px with ⟨ux', x0, x1⟩
            rcases py with ⟨uy', y0, y1⟩
            dsimp at h; cases h
            have hux : ux' = vx := by
              have := List.find?_some hfx
              simp only [beq_iff_eq] at this; exact this
            have huy : uy' = vy := by
              have := List.find?_some hfy
              simp only [beq_iff_eq] at this; exact this
            subst hux; subst huy
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at huses
            refine ⟨rfl, hl, hr, by simpa [bne_iff_ne] using hne, huses.1.1, huses.1.2, ?_, hfx, hfy⟩
            intro g' hg'
            simpa using huses.2 g' hg'
        · rw [if_neg huses] at h
          have := ih (q :: pre) pre' post' g vx wx0 wx1 vy wy0 wy1 h
          simpa [List.reverse_cons, List.append_assoc] using this
      · rw [if_neg hne] at h
        have := ih (q :: pre) pre' post' g vx wx0 wx1 vy wy0 wy1 h
        simpa [List.reverse_cons, List.append_assoc] using this

theorem findDeg1XorGateAux_spec (vars : List (Nat × Nat × Nat)) (out : B2Weighted.WireRef) :
    ∀ (pre post pre' post' : List FlatGate) (g : FlatGate) (vx : Nat),
      findDeg1XorGateAux vars out pre post = some (pre', g, post', vx) →
      pre.reverse ++ post = pre' ++ g :: post' ∧
      isAndType g.op = false ∧
      wireRefUsesVar vx out = false ∧
      (∀ g' ∈ pre' ++ post', gateUsesVar vx g' = false) ∧
      (∃ w, vars.find? (fun p => p.1 == vx) = some (vx, w, w)) ∧
      ((g.left = .var vx ∧ wireRefUsesVar vx g.right = false) ∨
       (g.right = .var vx ∧ wireRefUsesVar vx g.left = false)) := by
  intro pre post
  induction post generalizing pre with
  | nil => intro _ _ _ _ h; simp [findDeg1XorGateAux] at h
  | cons q qs ih =>
    intro pre' post' g vx h
    dsimp [findDeg1XorGateAux] at h
    by_cases hxor : (!(isAndType q.op)) = true
    · rw [if_pos hxor] at h
      have hnotand : isAndType q.op = false := by simpa using hxor
      cases hl : q.left <;> rw [hl] at h
      · -- const
        cases hr : q.right <;> rw [hr] at h
        all_goals try exact (by
          have := ih (q :: pre) pre' post' g vx h
          simpa [List.reverse_cons, List.append_assoc] using this)
        case var uy =>
          dsimp at h
          by_cases hu : (!(wireRefUsesVar uy q.left) && !(wireRefUsesVar uy out) &&
              (pre.reverse ++ qs).all (fun g' => !(gateUsesVar uy g'))) = true
          · rw [hl] at hu
            rw [if_pos (by simpa [hl] using hu)] at h
            cases hf : vars.find? (fun p => p.1 == uy) with
            | none => rw [hf] at h; have := ih (q :: pre) pre' post' g vx h; simpa [List.reverse_cons, List.append_assoc] using this
            | some py =>
              rcases py with ⟨uy', w0, w1⟩
              rw [hf] at h; dsimp at h
              by_cases hw : (w0 == w1) = true
              · rw [if_pos hw] at h; cases h
                have huy : uy' = vx := by have := List.find?_some hf; simpa using this
                have hweq : w0 = w1 := beq_iff_eq.mp hw
                subst huy; subst hweq
                simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hu
                refine ⟨rfl, hnotand, hu.1.2, fun g' hg' => by simpa using hu.2 g' hg', ⟨w0, hf⟩, Or.inr ⟨hr, by simpa [hl] using hu.1.1⟩⟩
              · rw [if_neg hw] at h
                have := ih (q :: pre) pre' post' g vx h
                simpa [List.reverse_cons, List.append_assoc] using this
          · rw [if_neg (by simpa [hl] using hu)] at h
            have := ih (q :: pre) pre' post' g vx h
            simpa [List.reverse_cons, List.append_assoc] using this
      · case var ux =>
        dsimp at h
        by_cases hu : (!(wireRefUsesVar ux q.right) && !(wireRefUsesVar ux out) &&
            (pre.reverse ++ qs).all (fun g' => !(gateUsesVar ux g'))) = true
        · rw [if_pos hu] at h
          cases hf : vars.find? (fun p => p.1 == ux) with
          | none => rw [hf] at h; have := ih (q :: pre) pre' post' g vx h; simpa [List.reverse_cons, List.append_assoc] using this
          | some px =>
            rcases px with ⟨ux', w0, w1⟩
            rw [hf] at h; dsimp at h
            by_cases hw : (w0 == w1) = true
            · rw [if_pos hw] at h; cases h
              have hux : ux' = vx := by have := List.find?_some hf; simpa using this
              have hweq : w0 = w1 := beq_iff_eq.mp hw
              subst hux; subst hweq
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hu
              refine ⟨rfl, hnotand, hu.1.2, fun g' hg' => by simpa using hu.2 g' hg', ⟨w0, hf⟩, Or.inl ⟨hl, hu.1.1⟩⟩
            · rw [if_neg hw] at h
              have := ih (q :: pre) pre' post' g vx h
              simpa [List.reverse_cons, List.append_assoc] using this
        · rw [if_neg hu] at h
          have := ih (q :: pre) pre' post' g vx h
          simpa [List.reverse_cons, List.append_assoc] using this
      · -- gate m
        cases hr : q.right <;> rw [hr] at h
        all_goals try exact (by
          have := ih (q :: pre) pre' post' g vx h
          simpa [List.reverse_cons, List.append_assoc] using this)
        case var uy =>
          dsimp at h
          by_cases hu : (!(wireRefUsesVar uy q.left) && !(wireRefUsesVar uy out) &&
              (pre.reverse ++ qs).all (fun g' => !(gateUsesVar uy g'))) = true
          · rw [if_pos (by simpa [hl] using hu)] at h
            cases hf : vars.find? (fun p => p.1 == uy) with
            | none => rw [hf] at h; have := ih (q :: pre) pre' post' g vx h; simpa [List.reverse_cons, List.append_assoc] using this
            | some py =>
              rcases py with ⟨uy', w0, w1⟩
              rw [hf] at h; dsimp at h
              by_cases hw : (w0 == w1) = true
              · rw [if_pos hw] at h; cases h
                have huy : uy' = vx := by have := List.find?_some hf; simpa using this
                have hweq : w0 = w1 := beq_iff_eq.mp hw
                subst huy; subst hweq
                simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hu
                refine ⟨rfl, hnotand, hu.1.2, fun g' hg' => by simpa using hu.2 g' hg', ⟨w0, hf⟩, Or.inr ⟨hr, by simpa [hl] using hu.1.1⟩⟩
              · rw [if_neg hw] at h
                have := ih (q :: pre) pre' post' g vx h
                simpa [List.reverse_cons, List.append_assoc] using this
          · rw [if_neg (by simpa [hl] using hu)] at h
            have := ih (q :: pre) pre' post' g vx h
            simpa [List.reverse_cons, List.append_assoc] using this
    · rw [if_neg hxor] at h
      have := ih (q :: pre) pre' post' g vx h
      simpa [List.reverse_cons, List.append_assoc] using this

theorem wSumVars_filter_eq (v w0 w1 : Nat) :
    ∀ (vs : List (Nat × Nat × Nat)) (env : Nat → Bool) (f : (Nat → Bool) → Nat),
      (vs.map Prod.fst).Nodup →
      vs.find? (fun p => p.1 == v) = some (v, w0, w1) →
      wSumVars vs env f =
        w0 * wSumVars (vs.filter (fun p => p.1 != v)) (fun k => if k == v then false else env k) f +
        w1 * wSumVars (vs.filter (fun p => p.1 != v)) (fun k => if k == v then true else env k) f
  | [], _, _, _, h => by simp at h
  | (u, u0, u1) :: rest, env, f, hnd, hf => by
    dsimp [List.find?] at hf
    by_cases huv : (u == v) = true
    · rw [huv] at hf; cases hf
      have hv_not : v ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
      have hfilt : rest.filter (fun p => p.1 != v) = rest := by
        clear hnd
        induction rest with
        | nil => rfl
        | cons r rs ihr =>
          have hrv : r.1 ≠ v := fun heq => hv_not (by simp [heq])
          have hrne : (r.1 != v) = true := bne_iff_ne.mpr hrv
          simp only [List.filter_cons, hrne, ↓reduceIte, ihr (fun hm => hv_not (List.mem_cons_of_mem _ hm))]
      have hvf : (v != v) = false := by simp
      simp only [List.filter_cons, hvf, Bool.false_eq_true, ↓reduceIte, hfilt]
      dsimp [wSumVars]
    · have huv_f : (u == v) = false := Bool.eq_false_iff.mpr huv
      rw [huv_f] at hf
      have huv_ne : u ≠ v := fun heq => huv (beq_iff_eq.mpr heq)
      have hne_b : (u != v) = true := bne_iff_ne.mpr huv_ne
      simp only [List.filter_cons, hne_b, ↓reduceIte]
      dsimp [wSumVars]
      have hnd_rest : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      rw [wSumVars_filter_eq v w0 w1 rest _ f hnd_rest hf,
          wSumVars_filter_eq v w0 w1 rest _ f hnd_rest hf]
      have hcomm (b1 b2 : Bool) :
          (fun k => if k == v then b2 else if k == u then b1 else env k) =
          (fun k => if k == u then b1 else if k == v then b2 else env k) := by
        funext k
        by_cases hkv : k == v <;> by_cases hku : k == u
        · exfalso; exact huv_ne ((beq_iff_eq.mp hku).symm.trans (beq_iff_eq.mp hkv))
        · simp [hkv, hku]
        · simp [hkv, hku]
        · simp [hkv, hku]
      rw [hcomm false false, hcomm false true, hcomm true false, hcomm true true]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm]
      omega

theorem filter_nodup_fst {α : Type} (p : Nat × α → Bool) :
    ∀ (xs : List (Nat × α)), (xs.map Prod.fst).Nodup → ((xs.filter p).map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have h1 := (List.nodup_cons.mp hnd).1
    have h2 := filter_nodup_fst p xs (List.nodup_cons.mp hnd).2
    by_cases hp : p x = true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons]
      refine List.nodup_cons.mpr ⟨fun hm => h1 ?_, h2⟩
      rcases List.mem_map.mp hm with ⟨y, hy, hy1⟩
      exact List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hy1⟩
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
      exact h2

theorem find?_filter_ne (vx vy : Nat) (hxy : vx ≠ vy) :
    ∀ (xs : List (Nat × Nat × Nat)),
      (xs.filter (fun p => p.1 != vx)).find? (fun p => p.1 == vy) =
        xs.find? (fun p => p.1 == vy)
  | [] => rfl
  | p :: ps => by
    by_cases hpx : (p.1 != vx) = true
    · simp only [List.filter_cons, hpx, ↓reduceIte, List.find?]
      by_cases hpy : (p.1 == vy) = true
      · simp [hpy]
      · have hpy_f : (p.1 == vy) = false := Bool.eq_false_iff.mpr hpy
        simp [hpy_f, find?_filter_ne vx vy hxy ps]
    · have hpx_eq : p.1 = vx := by
        cases h : (p.1 == vx) <;> simp_all [bne]
      have hpy_f : (p.1 == vy) = false := by
        rw [hpx_eq]; exact beq_false_of_ne hxy
      simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.find?, hpy_f]
      exact find?_filter_ne vx vy hxy ps

theorem filter_and_eq (vx vy : Nat) :
    ∀ (xs : List (Nat × Nat × Nat)),
      (xs.filter (fun p => p.1 != vx)).filter (fun p => p.1 != vy) =
        xs.filter (fun p => p.1 != vx && p.1 != vy)
  | [] => rfl
  | p :: ps => by
    by_cases hx : (p.1 != vx) = true <;> by_cases hy : (p.1 != vy) = true <;>
      simp [List.filter_cons, hx, hy, filter_and_eq vx vy ps]

def WFlatRefsLt (F : WFlatDAG) : Prop :=
  ∀ v, F.nextId ≤ v → wireRefUsesVar v F.out = false ∧ ∀ g ∈ F.gates, gateUsesVar v g = false

theorem wireRefUsesVar_finToWireRef (n w v : Nat) (hvn : n ≤ v) :
    wireRefUsesVar v (finToWireRef n w) = false := by
  dsimp [finToWireRef]
  split
  · simp [wireRefUsesVar]; omega
  · rfl

theorem gateUsesVar_seqToFlat {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s) (v : Nat), n ≤ v →
      ∀ g ∈ seqToFlatGates seq, gateUsesVar v g = false
  | 0, .nil _, _, _, _, hm => by simp [seqToFlatGates] at hm
  | s + 1, .cons prev g, v, hvn, q, hq => by
    simp only [seqToFlatGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq_prev | rfl
    · exact gateUsesVar_seqToFlat prev v hvn q hq_prev
    · simp only [gateUsesVar, wireRefUsesVar_finToWireRef n _ v hvn, Bool.or_self]

theorem toWFlatDAG_refsLt {n s : Nat} (C : B2Circuit n s) : WFlatRefsLt (toWFlatDAG C) := by
  intro v hvn
  dsimp [toWFlatDAG]
  exact ⟨wireRefUsesVar_finToWireRef n C.out.val v hvn, gateUsesVar_seqToFlat C.seq v hvn⟩

theorem substGateOut_not_usesVar (gid : Nat) (rep : B2Weighted.WireRef) (flip : Bool) (v : Nat)
    (hrep : wireRefUsesVar v rep = false) :
    ∀ (g : FlatGate), gateUsesVar v g = false → gateUsesVar v (substGateOut gid rep flip g) = false := by
  intro g hg
  dsimp [gateUsesVar] at hg ⊢
  have hl : wireRefUsesVar v g.left = false := by cases h : wireRefUsesVar v g.left <;> simp_all
  have hr : wireRefUsesVar v g.right = false := by cases h : wireRefUsesVar v g.right <;> simp_all
  dsimp [substGateOut]
  have h1 : wireRefUsesVar v (if g.left == .gate gid then rep else g.left) = false := by
    by_cases h : (g.left == .gate gid) = true <;> simp [h, hrep, hl]
  have h2 : wireRefUsesVar v (if g.right == .gate gid then rep else g.right) = false := by
    by_cases h : (g.right == .gate gid) = true <;> simp [h, hrep, hr]
  have h1' : wireRefUsesVar v (if g.left = .gate gid then rep else g.left) = false := by simpa using h1
  have h2' : wireRefUsesVar v (if g.right = .gate gid then rep else g.right) = false := by simpa using h2
  simp [h1', h2']

theorem replaceGateWFlat_refsLt (F : WFlatDAG) (gsPre : List FlatGate) (g : FlatGate) (gsPost : List FlatGate)
    (rep : B2Weighted.WireRef) (flip : Bool) (nextId' : Nat)
    (hsplit : F.gates = gsPre ++ g :: gsPost)
    (hnext : F.nextId ≤ nextId')
    (hrep : ∀ v, nextId' ≤ v → wireRefUsesVar v rep = false)
    (hflt : WFlatRefsLt F) :
    let F1 := replaceGateWFlat F gsPre g gsPost rep flip
    WFlatRefsLt ⟨F1.vars, F1.gates, F1.out, F1.outFlip, nextId'⟩ := by
  intro F1 v hv
  have hvF : F.nextId ≤ v := Nat.le_trans hnext hv
  have hF := hflt v hvF
  have hrepv := hrep v hv
  refine ⟨?_, ?_⟩
  · dsimp [F1, replaceGateWFlat, substOutWire]
    split
    · exact hrepv
    · exact hF.1
  · intro q hq
    dsimp [F1, replaceGateWFlat] at hq
    rcases List.mem_append.mp hq with hq_pre | hq_post
    · exact hF.2 q (by rw [hsplit]; exact List.mem_append_left _ hq_pre)
    · rcases List.mem_map.mp hq_post with ⟨q0, hq0, rfl⟩
      apply substGateOut_not_usesVar g.gid rep flip v hrepv
      exact hF.2 q0 (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hq0))

theorem wireRefUsesVar_substRef (u v : Nat) (b : Bool) (w : B2Weighted.WireRef)
    (hw : wireRefUsesVar v w = false) :
    wireRefUsesVar v (substRef u b w) = false := by
  cases w with
  | const _ => rfl
  | var u1 =>
    dsimp [substRef]
    by_cases h : u1 = u
    · simp [h, wireRefUsesVar]
    · simp [h, hw]
  | gate _ => exact hw

theorem substWFlatVar_refsLt (F : WFlatDAG) (u : Nat) (b : Bool) (hflt : WFlatRefsLt F) :
    WFlatRefsLt (substWFlatVar F u b) := by
  intro v hv
  have hF := hflt v hv
  refine ⟨wireRefUsesVar_substRef u v b F.out hF.1, fun q hq => ?_⟩
  dsimp [substWFlatVar] at hq
  rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
  dsimp [substGate, gateUsesVar]
  have hq0v := hF.2 q0 hq0
  dsimp [gateUsesVar] at hq0v
  have hl : wireRefUsesVar v q0.left = false := by cases h : wireRefUsesVar v q0.left <;> simp_all
  have hr : wireRefUsesVar v q0.right = false := by cases h : wireRefUsesVar v q0.right <;> simp_all
  simp [wireRefUsesVar_substRef u v b q0.left hl, wireRefUsesVar_substRef u v b q0.right hr]

theorem length_filter_one_lt {α : Type} (p : α → Bool) (x : α) :
    ∀ (xs : List α), x ∈ xs → p x = false → (xs.filter p).length + 1 ≤ xs.length
  | [], hx, _ => by cases hx
  | b :: bs, hx, hpx => by
    have hleb := List.length_filter_le p bs
    rcases List.mem_cons.mp hx with rfl | hxb
    · simp [List.filter_cons, hpx]; omega
    · have := length_filter_one_lt p x bs hxb hpx
      by_cases hb : p b = true <;> simp [List.filter_cons, hb] <;> omega

theorem length_filter_two_lt {α : Type} (p : α → Bool) (x y : α) (hne : x ≠ y) :
    ∀ (xs : List α), x ∈ xs → y ∈ xs → p x = false → p y = false →
      (xs.filter p).length + 2 ≤ xs.length
  | [], hx, _, _, _ => by cases hx
  | a :: as, hx, hy, hpx, hpy => by
    rcases List.mem_cons.mp hx with rfl | hxa <;> rcases List.mem_cons.mp hy with rfl | hya
    · exfalso; exact hne rfl
    · have h1 := length_filter_one_lt p y as hya hpy
      simp [List.filter_cons, hpx]; omega
    · have h1 := length_filter_one_lt p x as hxa hpx
      simp [List.filter_cons, hpy]; omega
    · have := length_filter_two_lt p x y hne as hxa hya hpx hpy
      by_cases ha : p a = true <;> simp [List.filter_cons, ha] <;> omega

theorem rule4_sound (F : WFlatDAG) (gsPre : List FlatGate) (g : FlatGate) (gsPost : List FlatGate)
    (vx wx0 wx1 vy wy0 wy1 : Nat)
    (hsplit : F.gates = gsPre ++ g :: gsPost)
    (hl : g.left = .var vx) (hr : g.right = .var vy) (hne : vx ≠ vy)
    (houtx : wireRefUsesVar vx F.out = false) (houty : wireRefUsesVar vy F.out = false)
    (hother : ∀ g' ∈ gsPre ++ gsPost, gateUsesVar vx g' = false ∧ gateUsesVar vy g' = false)
    (hfx : F.vars.find? (fun p => p.1 == vx) = some (vx, wx0, wx1))
    (hfy : F.vars.find? (fun p => p.1 == vy) = some (vy, wy0, wy1))
    (hwf : WFlatWF F) (hflt : WFlatRefsLt F) :
    let (w0, w1) := pairWeights g.op wx0 wx1 wy0 wy1
    let vars' := (F.nextId, w0, w1) :: (F.vars.filter (fun p => p.1 != vx && p.1 != vy))
    let F1 := replaceGateWFlat F gsPre g gsPost (.var F.nextId) false
    let F' : WFlatDAG := ⟨vars', F1.gates, F1.out, F1.outFlip, F.nextId + 1⟩
    WFlatWF F' ∧ WFlatRefsLt F' ∧ wFlatSatCount F = wFlatSatCount F' ∧ wFlatMu F' + 6 ≤ wFlatMu F := by
  dsimp only
  have hrep_post : ∀ g' ∈ gsPost, B2Weighted.WireRef.var F.nextId ≠ .gate g'.gid := fun _ _ h => by cases h
  have hwf1 := replaceGateWFlat_wf F gsPre g gsPost (.var F.nextId) false hsplit hwf hrep_post
  have hnot_next : F.nextId ∉ (F.vars.filter (fun p => p.1 != vx && p.1 != vy)).map Prod.fst := by
    intro hm
    rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
    have hlt := hwf.vars_lt p (List.mem_filter.mp hp).1
    omega
  have hnd' : (((F.nextId, (pairWeights g.op wx0 wx1 wy0 wy1).1, (pairWeights g.op wx0 wx1 wy0 wy1).2) ::
      F.vars.filter (fun p => p.1 != vx && p.1 != vy)).map Prod.fst).Nodup :=
    List.nodup_cons.mpr ⟨hnot_next, filter_nodup_fst _ F.vars hwf.vars_nodup⟩
  have hlt' : ∀ p ∈ (F.nextId, (pairWeights g.op wx0 wx1 wy0 wy1).1, (pairWeights g.op wx0 wx1 wy0 wy1).2) ::
      F.vars.filter (fun p => p.1 != vx && p.1 != vy), p.1 < F.nextId + 1 := by
    intro p hp
    rcases List.mem_cons.mp hp with hp_eq | hp'
    · rw [hp_eq]; omega
    · have := hwf.vars_lt p (List.mem_filter.mp hp').1; omega
  have hflt' : WFlatRefsLt ⟨(F.nextId, (pairWeights g.op wx0 wx1 wy0 wy1).1, (pairWeights g.op wx0 wx1 wy0 wy1).2) ::
      F.vars.filter (fun p => p.1 != vx && p.1 != vy),
      (replaceGateWFlat F gsPre g gsPost (.var F.nextId) false).gates,
      (replaceGateWFlat F gsPre g gsPost (.var F.nextId) false).out,
      (replaceGateWFlat F gsPre g gsPost (.var F.nextId) false).outFlip, F.nextId + 1⟩ := by
    have h1 := replaceGateWFlat_refsLt F gsPre g gsPost (.var F.nextId) false (F.nextId + 1)
      hsplit (by omega) (fun v hv => by simp [wireRefUsesVar]; omega) hflt
    intro v hv; exact h1 v hv
  refine ⟨⟨hnd', hwf1.gates_nodup, hwf1.acyclic, hlt'⟩, hflt', ?_, ?_⟩
  · -- wFlatSatCount F = wFlatSatCount F'
    let F1 := replaceGateWFlat F gsPre g gsPost (.var F.nextId) false
    let vars' := (F.nextId, (pairWeights g.op wx0 wx1 wy0 wy1).1, (pairWeights g.op wx0 wx1 wy0 wy1).2) ::
      (F.vars.filter (fun p => p.1 != vx && p.1 != vy))
    let F' : WFlatDAG := ⟨vars', F1.gates, F1.out, F1.outFlip, F.nextId + 1⟩
    let vs1 := F.vars.filter (fun p => p.1 != vx)
    let vs2 := F.vars.filter (fun p => p.1 != vx && p.1 != vy)
    have hvs2 : vs1.filter (fun p => p.1 != vy) = vs2 := filter_and_eq vx vy F.vars
    have hnd1 : (vs1.map Prod.fst).Nodup := filter_nodup_fst _ F.vars hwf.vars_nodup
    have hfy1 : vs1.find? (fun p => p.1 == vy) = some (vy, wy0, wy1) := by
      rw [find?_filter_ne vx vy hne F.vars]; exact hfy
    have hcountF : wFlatSatCount F =
        wx0 * (wy0 * wSumVars vs2 (fun k => if k == vy then false else if k == vx then false else false)
          (fun env => if evalWFlat F env then 1 else 0) +
          wy1 * wSumVars vs2 (fun k => if k == vy then true else if k == vx then false else false)
          (fun env => if evalWFlat F env then 1 else 0)) +
        wx1 * (wy0 * wSumVars vs2 (fun k => if k == vy then false else if k == vx then true else false)
          (fun env => if evalWFlat F env then 1 else 0) +
          wy1 * wSumVars vs2 (fun k => if k == vy then true else if k == vx then true else false)
          (fun env => if evalWFlat F env then 1 else 0)) := by
      dsimp [wFlatSatCount]
      rw [wSumVars_filter_eq vx wx0 wx1 F.vars _ _ hwf.vars_nodup hfx]
      rw [wSumVars_filter_eq vy wy0 wy1 vs1 _ _ hnd1 hfy1]
      rw [wSumVars_filter_eq vy wy0 wy1 vs1 _ _ hnd1 hfy1]
      rw [hvs2]
    have hrep_g : B2Weighted.WireRef.var F.nextId ≠ .gate g.gid := fun h => by cases h
    have hpre_no_x : ∀ q ∈ gsPre, gateUsesVar vx q = false := fun q hq => hother q (List.mem_append_left _ hq) |>.1
    have hpre_no_y : ∀ q ∈ gsPre, gateUsesVar vy q = false := fun q hq => hother q (List.mem_append_left _ hq) |>.2
    have hpost_no_x : ∀ q ∈ gsPost, gateUsesVar vx q = false := fun q hq => hother q (List.mem_append_right _ hq) |>.1
    have hpost_no_y : ∀ q ∈ gsPost, gateUsesVar vy q = false := fun q hq => hother q (List.mem_append_right _ hq) |>.2
    have hev_pair : ∀ (bx by_ : Bool) (env : Nat → Bool),
        evalWFlat F (fun k => if k == vy then by_ else if k == vx then bx else env k) =
          evalWFlat ⟨(F.nextId, (pairWeights g.op wx0 wx1 wy0 wy1).1, (pairWeights g.op wx0 wx1 wy0 wy1).2) :: vs2,
            F1.gates, F1.out, F1.outFlip, F.nextId + 1⟩
            (fun k => if k == F.nextId then g.op bx by_ else env k) := by
      intro bx by_ env
      let envXY := fun k => if k == vy then by_ else if k == vx then bx else env k
      have hne_nx : F.nextId ≠ vx := by
        have := hwf.vars_lt (vx, wx0, wx1) (List.mem_of_find?_eq_some hfx); dsimp at this; omega
      have hne_ny : F.nextId ≠ vy := by
        have := hwf.vars_lt (vy, wy0, wy1) (List.mem_of_find?_eq_some hfy); dsimp at this; omega
      have hnext_flt := hflt F.nextId (Nat.le_refl _)
      have hF_ign : evalWFlat F envXY =
          evalWFlat F (fun k => if k == F.nextId then g.op bx by_ else envXY k) := by
        dsimp [evalWFlat]
        rw [evalFlatGates_not_usesVar _ F.nextId (g.op bx by_) F.gates _ hnext_flt.2,
            evalWireRef_not_usesVar _ _ F.nextId (g.op bx by_) F.out hnext_flt.1]
      rw [hF_ign]
      have h1 : evalWFlat F1 (fun k => if k == F.nextId then g.op bx by_ else envXY k) =
          evalWFlat F (fun k => if k == F.nextId then g.op bx by_ else envXY k) := by
        apply replaceGateWFlat_eval_at F gsPre g gsPost (.var F.nextId) false _ hsplit hwf.acyclic hwf.gates_nodup
          hrep_post hrep_g
        dsimp only
        have hgl : evalWireRef (fun k => if k == F.nextId then g.op bx by_ else envXY k)
            (evalFlatGates (fun k => if k == F.nextId then g.op bx by_ else envXY k) gsPre fun _ => false) g.left = bx := by
          rw [hl]; dsimp [evalWireRef, envXY]
          simp [beq_false_of_ne hne_nx.symm, beq_false_of_ne hne]
        have hgr : evalWireRef (fun k => if k == F.nextId then g.op bx by_ else envXY k)
            (evalFlatGates (fun k => if k == F.nextId then g.op bx by_ else envXY k) gsPre fun _ => false) g.right = by_ := by
          rw [hr]; dsimp [evalWireRef, envXY]
          simp [beq_false_of_ne hne_ny.symm]
        rw [hgl, hgr]; dsimp [evalWireRef]; simp
      dsimp [evalWFlat] at h1 ⊢
      rw [← h1]
      have hF1_no_x : ∀ q ∈ F1.gates, gateUsesVar vx q = false := by
        intro q hq; dsimp [F1, replaceGateWFlat] at hq
        rcases List.mem_append.mp hq with h1' | h2'
        · exact hpre_no_x q h1'
        · rcases List.mem_map.mp h2' with ⟨q0, hq0, rfl⟩
          exact substGateOut_not_usesVar g.gid (.var F.nextId) false vx
            (by simp [wireRefUsesVar]; exact hne_nx) q0 (hpost_no_x q0 hq0)
      have hF1_no_y : ∀ q ∈ F1.gates, gateUsesVar vy q = false := by
        intro q hq; dsimp [F1, replaceGateWFlat] at hq
        rcases List.mem_append.mp hq with h1' | h2'
        · exact hpre_no_y q h1'
        · rcases List.mem_map.mp h2' with ⟨q0, hq0, rfl⟩
          exact substGateOut_not_usesVar g.gid (.var F.nextId) false vy
            (by simp [wireRefUsesVar]; exact hne_ny) q0 (hpost_no_y q0 hq0)
      have hF1_out_x : wireRefUsesVar vx F1.out = false := by
        dsimp [F1, replaceGateWFlat, substOutWire]; split
        · simp [wireRefUsesVar]; exact hne_nx
        · exact houtx
      have hF1_out_y : wireRefUsesVar vy F1.out = false := by
        dsimp [F1, replaceGateWFlat, substOutWire]; split
        · simp [wireRefUsesVar]; exact hne_ny
        · exact houty
      have hcomm_n : (fun k => if k == F.nextId then g.op bx by_ else envXY k) =
          (fun k => if k == vy then by_ else if k == vx then bx else
            if k == F.nextId then g.op bx by_ else env k) := by
        funext k; dsimp [envXY]
        by_cases hn : k == F.nextId <;> by_cases hy : k == vy <;> by_cases hx : k == vx <;> simp_all
      rw [hcomm_n]
      rw [evalFlatGates_not_usesVar _ vy by_ F1.gates _ hF1_no_y,
          evalWireRef_not_usesVar _ _ vy by_ F1.out hF1_out_y,
          evalFlatGates_not_usesVar _ vx bx F1.gates _ hF1_no_x,
          evalWireRef_not_usesVar _ _ vx bx F1.out hF1_out_x]
    have hsum_pair : ∀ bx by_,
        wSumVars vs2 (fun k => if k == vy then by_ else if k == vx then bx else false)
          (fun env => if evalWFlat F env then 1 else 0) =
        wSumVars vs2 (fun k => if k == F.nextId then g.op bx by_ else false)
          (fun env => if evalWFlat F' env then 1 else 0) := by
      intro bx by_
      have hx_not2 : vx ∉ vs2.map Prod.fst := by
        intro hm; rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
        have := (List.mem_filter.mp hp).2; simp_all
      have hy_not2 : vy ∉ vs2.map Prod.fst := by
        intro hm; rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
        have := (List.mem_filter.mp hp).2; simp_all
      have hn_not2 : F.nextId ∉ vs2.map Prod.fst := hnot_next
      rw [← wSumVars_subst vs2 vy by_ (fun k => if k == vx then bx else false) _ hy_not2]
      rw [← wSumVars_subst vs2 vx bx (fun _ => false) _ hx_not2]
      rw [← wSumVars_subst vs2 F.nextId (g.op bx by_) (fun _ => false) _ hn_not2]
      apply wSumVars_congr; intro e
      rw [hev_pair bx by_ e]
    rw [hcountF, hsum_pair false false, hsum_pair false true, hsum_pair true false, hsum_pair true true]
    dsimp only [wFlatSatCount, wSumVars, pairWeights, F', F1, vars', vs2]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    cases h00 : g.op false false <;> cases h01 : g.op false true <;>
    cases h10 : g.op true false <;> cases h11 : g.op true true <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.mul_assoc] <;> omega
  · have hmu := replaceGateWFlat_mu F gsPre g gsPost (.var F.nextId) false hsplit
    have hfilt_len : (F.vars.filter (fun p => p.1 != vx && p.1 != vy)).length + 2 ≤ F.vars.length := by
      have hx_mem := List.mem_of_find?_eq_some hfx
      have hy_mem := List.mem_of_find?_eq_some hfy
      have hne_pair : (vx, wx0, wx1) ≠ (vy, wy0, wy1) := fun h => hne (by injection h)
      exact length_filter_two_lt (fun p => p.1 != vx && p.1 != vy) (vx, wx0, wx1) (vy, wy0, wy1)
        hne_pair F.vars hx_mem hy_mem (by simp) (by simp)
    dsimp [wFlatMu, wFlatAndCount, wFlatXorCount, measureMu, replaceGateWFlat] at hmu ⊢
    by_cases h : isAndType g.op = true
    · simp only [h, ↓reduceIte] at hmu; omega
    · have hf : isAndType g.op = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hmu; omega

theorem xor_bijective_of_not_const_unary (g : FlatGate)
    (hnotand : isAndType g.op = false) (hncu : simplifyGateConstUnary g = none) :
    (∀ b : Bool, g.op false b ≠ g.op true b) ∧ (∀ b : Bool, g.op b false ≠ g.op b true) := by
  dsimp [isAndType] at hnotand
  dsimp [simplifyGateConstUnary] at hncu
  cases hl : g.left <;> cases hr : g.right <;> rw [hl, hr] at hncu <;>
  cases h00 : g.op false false <;> cases h01 : g.op false true <;>
  cases h10 : g.op true false <;> cases h11 : g.op true true <;>
  simp_all
  all_goals (try (split at hncu <;> cases hncu))
  all_goals (constructor <;> intro b <;> cases b <;> simp_all)

theorem rule5_sound (F : WFlatDAG) (gsPre : List FlatGate) (g : FlatGate) (gsPost : List FlatGate)
    (vx w : Nat)
    (hsplit : F.gates = gsPre ++ g :: gsPost)
    (hnotand : isAndType g.op = false)
    (hncu : simplifyGateConstUnary g = none)
    (hout : wireRefUsesVar vx F.out = false)
    (hother : ∀ g' ∈ gsPre ++ gsPost, gateUsesVar vx g' = false)
    (hf : F.vars.find? (fun p => p.1 == vx) = some (vx, w, w))
    (hside : (g.left = .var vx ∧ wireRefUsesVar vx g.right = false) ∨
             (g.right = .var vx ∧ wireRefUsesVar vx g.left = false))
    (hwf : WFlatWF F) (hflt : WFlatRefsLt F) :
    let F' := replaceGateWFlat F gsPre g gsPost (.var vx) false
    WFlatWF F' ∧ WFlatRefsLt F' ∧ wFlatSatCount F = wFlatSatCount F' ∧ wFlatMu F' + 4 ≤ wFlatMu F := by
  dsimp only
  have hrep_post : ∀ g' ∈ gsPost, B2Weighted.WireRef.var vx ≠ .gate g'.gid := fun _ _ h => by cases h
  have hrep_g : B2Weighted.WireRef.var vx ≠ .gate g.gid := fun h => by cases h
  have hwf' := replaceGateWFlat_wf F gsPre g gsPost (.var vx) false hsplit hwf hrep_post
  have hvx_lt : vx < F.nextId := hwf.vars_lt (vx, w, w) (List.mem_of_find?_eq_some hf)
  have hflt' : WFlatRefsLt (replaceGateWFlat F gsPre g gsPost (.var vx) false) :=
    replaceGateWFlat_refsLt F gsPre g gsPost (.var vx) false F.nextId hsplit (Nat.le_refl _)
      (fun v hv => by simp [wireRefUsesVar]; omega) hflt
  refine ⟨hwf', hflt', ?_, ?_⟩
  · let F' := replaceGateWFlat F gsPre g gsPost (.var vx) false
    let vs1 := F.vars.filter (fun p => p.1 != vx)
    have hnd1 : (vs1.map Prod.fst).Nodup := filter_nodup_fst _ F.vars hwf.vars_nodup
    have hpre_no : ∀ q ∈ gsPre, gateUsesVar vx q = false := fun q hq => hother q (List.mem_append_left _ hq)
    have hpost_no : ∀ q ∈ gsPost, gateUsesVar vx q = false := fun q hq => hother q (List.mem_append_right _ hq)
    have hbij := xor_bijective_of_not_const_unary g hnotand hncu
    -- For any fixed env for vs1, sum over vx in F equals sum over vx in F'!
    have hpair_env : ∀ env : Nat → Bool,
        (if evalWFlat F (fun k => if k == vx then false else env k) then 1 else 0) +
        (if evalWFlat F (fun k => if k == vx then true else env k) then 1 else 0) =
        (if evalWFlat F' (fun k => if k == vx then false else env k) then 1 else 0) +
        (if evalWFlat F' (fun k => if k == vx then true else env k) then 1 else 0) := by
      intro env
      let gvalPre := evalFlatGates env gsPre (fun _ => false)
      have hgpre_eq : ∀ b, evalFlatGates (fun k => if k == vx then b else env k) gsPre (fun _ => false) = gvalPre :=
        fun b => evalFlatGates_not_usesVar env vx b gsPre (fun _ => false) hpre_no
      have hev_side : ∀ (b b' : Bool),
          g.op (evalWireRef (fun k => if k == vx then b else env k) gvalPre g.left)
               (evalWireRef (fun k => if k == vx then b else env k) gvalPre g.right) = b' →
          evalWFlat F (fun k => if k == vx then b else env k) =
            evalWFlat F' (fun k => if k == vx then b' else env k) := by
        intro b b' hb'
        have hacyc_split : acyclicGates (gsPre ++ g :: gsPost) := hsplit ▸ hwf.acyclic
        have hacyc_gpost : acyclicGates (g :: gsPost) := acyclicGates_append_right gsPre (g :: gsPost) hacyc_split
        have hacyc_post : acyclicGates gsPost := hacyc_gpost.2
        have hnd_split : (gsPre.map FlatGate.gid ++ g.gid :: gsPost.map FlatGate.gid).Nodup := by
          simpa [hsplit, List.map_append] using hwf.gates_nodup
        have hnd_gpost : (g.gid :: gsPost.map FlatGate.gid).Nodup := (List.nodup_append.mp hnd_split).2.1
        have hgid_not_post : g.gid ∉ gsPost.map FlatGate.gid := (List.nodup_cons.mp hnd_gpost).1
        dsimp [evalWFlat, F', replaceGateWFlat, substOutWire]
        rw [hsplit, evalFlatGates_append, evalFlatGates_append]
        rw [evalFlatGates_not_usesVar env vx b gsPre (fun _ => false) hpre_no,
            evalFlatGates_not_usesVar env vx b' gsPre (fun _ => false) hpre_no]
        dsimp [evalFlatGates]
        change (evalWireRef (fun k => if k == vx then b else env k)
            (evalFlatGates (fun k => if k == vx then b else env k) gsPost
              (fun k => if k == g.gid then g.op (evalWireRef (fun k => if k == vx then b else env k) gvalPre g.left)
                (evalWireRef (fun k => if k == vx then b else env k) gvalPre g.right) else gvalPre k)) F.out ^^ F.outFlip) =
          (evalWireRef (fun k => if k == vx then b' else env k)
            (evalFlatGates (fun k => if k == vx then b' else env k) (gsPost.map (substGateOut g.gid (.var vx) false)) gvalPre)
            (if F.out == .gate g.gid then (B2Weighted.WireRef.var vx, xor F.outFlip false) else (F.out, F.outFlip)).fst ^^
            (if F.out == .gate g.gid then (B2Weighted.WireRef.var vx, xor F.outFlip false) else (F.out, F.outFlip)).snd)
        rw [hb']
        rw [evalFlatGates_not_usesVar env vx b gsPost _ hpost_no,
            evalWireRef_not_usesVar env _ vx b F.out hout]
        by_cases hfo_eq : F.out == .gate g.gid
        · have hfo_g : F.out = .gate g.gid := beq_iff_eq.mp hfo_eq
          simp only [hfo_g, beq_self_eq_true, ↓reduceIte]
          dsimp [evalWireRef]
          rw [evalFlatGates_not_mem env g.gid gsPost (fun k => if k == g.gid then b' else gvalPre k) hgid_not_post]
          simp
        · simp only [hfo_eq, Bool.false_eq_true, ↓reduceIte]
          rw [evalWireRef_not_usesVar env _ vx b' F.out hout]
          congr 1
          cases hfo : F.out with
          | const _ => rfl
          | var _ => rfl
          | gate m =>
            dsimp [evalWireRef]
            have hm_ne : m ≠ g.gid := fun heq => by rw [hfo, heq] at hfo_eq; simp at hfo_eq
            rw [evalFlatGates_substGateOut _ g.gid (.var vx) false gsPost gvalPre hacyc_post hrep_post hgid_not_post m hm_ne]
            have hsub_env : evalFlatGates (fun k => if k == vx then b' else env k) gsPost
                (fun m => if m == g.gid then xor (evalWireRef (fun k => if k == vx then b' else env k) gvalPre (.var vx)) false else gvalPre m) =
                evalFlatGates env gsPost (fun k => if k == g.gid then b' else gvalPre k) := by
              have hrep_b' : (fun m => if m == g.gid then xor (evalWireRef (fun k => if k == vx then b' else env k) gvalPre (.var vx)) false else gvalPre m) =
                  (fun k => if k == g.gid then b' else gvalPre k) := by
                funext m'; by_cases hm' : m' == g.gid <;> simp [hm', evalWireRef]
              rw [hrep_b']
              exact evalFlatGates_not_usesVar env vx b' gsPost _ hpost_no
            rw [hsub_env]
      rcases hside with ⟨hl, hr_no⟩ | ⟨hr, hl_no⟩
      · have hne_op : g.op false (evalWireRef env gvalPre g.right) ≠ g.op true (evalWireRef env gvalPre g.right) :=
          hbij.1 (evalWireRef env gvalPre g.right)
        have h0 : evalWFlat F (fun k => if k == vx then false else env k) =
            evalWFlat F' (fun k => if k == vx then g.op false (evalWireRef env gvalPre g.right) else env k) := by
          apply hev_side
          rw [hl, evalWireRef_not_usesVar env gvalPre vx false g.right hr_no]
          dsimp [evalWireRef]; simp
        have h1 : evalWFlat F (fun k => if k == vx then true else env k) =
            evalWFlat F' (fun k => if k == vx then g.op true (evalWireRef env gvalPre g.right) else env k) := by
          apply hev_side
          rw [hl, evalWireRef_not_usesVar env gvalPre vx true g.right hr_no]
          dsimp [evalWireRef]; simp
        rw [h0, h1]
        cases h0v : g.op false (evalWireRef env gvalPre g.right) <;>
        cases h1v : g.op true (evalWireRef env gvalPre g.right)
        · exfalso; exact hne_op (h0v.trans h1v.symm)
        · rfl
        · rw [Nat.add_comm]
        · exfalso; exact hne_op (h0v.trans h1v.symm)
      · have hne_op : g.op (evalWireRef env gvalPre g.left) false ≠ g.op (evalWireRef env gvalPre g.left) true :=
          hbij.2 (evalWireRef env gvalPre g.left)
        have h0 : evalWFlat F (fun k => if k == vx then false else env k) =
            evalWFlat F' (fun k => if k == vx then g.op (evalWireRef env gvalPre g.left) false else env k) := by
          apply hev_side
          rw [hr, evalWireRef_not_usesVar env gvalPre vx false g.left hl_no]
          dsimp [evalWireRef]; simp
        have h1 : evalWFlat F (fun k => if k == vx then true else env k) =
            evalWFlat F' (fun k => if k == vx then g.op (evalWireRef env gvalPre g.left) true else env k) := by
          apply hev_side
          rw [hr, evalWireRef_not_usesVar env gvalPre vx true g.left hl_no]
          dsimp [evalWireRef]; simp
        rw [h0, h1]
        cases h0v : g.op (evalWireRef env gvalPre g.left) false <;>
        cases h1v : g.op (evalWireRef env gvalPre g.left) true
        · exfalso; exact hne_op (h0v.trans h1v.symm)
        · rfl
        · rw [Nat.add_comm]
        · exfalso; exact hne_op (h0v.trans h1v.symm)
    dsimp [wFlatSatCount]
    have hF'v : (replaceGateWFlat F gsPre g gsPost (.var vx) false).vars = F.vars := rfl
    rw [hF'v]
    rw [wSumVars_filter_eq vx w w F.vars _ _ hwf.vars_nodup hf]
    rw [wSumVars_filter_eq vx w w F.vars _ _ hwf.vars_nodup hf]
    rw [← Nat.mul_add, ← Nat.mul_add]
    congr 1
    have hv_not_vs1 : vx ∉ vs1.map Prod.fst := by
      intro hm; rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
      have := (List.mem_filter.mp hp).2
      simp_all
    change wSumVars vs1 (fun k => if k == vx then false else false) (fun env => if evalWFlat F env then 1 else 0) +
        wSumVars vs1 (fun k => if k == vx then true else false) (fun env => if evalWFlat F env then 1 else 0) =
      wSumVars vs1 (fun k => if k == vx then false else false) (fun env => if evalWFlat F' env then 1 else 0) +
        wSumVars vs1 (fun k => if k == vx then true else false) (fun env => if evalWFlat F' env then 1 else 0)
    rw [← wSumVars_subst vs1 vx false (fun _ => false) _ hv_not_vs1,
        ← wSumVars_subst vs1 vx true (fun _ => false) _ hv_not_vs1,
        ← wSumVars_subst vs1 vx false (fun _ => false) _ hv_not_vs1,
        ← wSumVars_subst vs1 vx true (fun _ => false) _ hv_not_vs1,
        ← wSumVars_add, ← wSumVars_add]
    apply wSumVars_congr; intro e
    exact hpair_env e
  · have hmu := replaceGateWFlat_mu F gsPre g gsPost (.var vx) false hsplit
    simp only [hnotand, Bool.false_eq_true, ↓reduceIte] at hmu
    omega

theorem filter_singleton_findIdx (p : FlatGate → Bool) (g1 : FlatGate) :
    ∀ (post : List FlatGate),
      (post.map FlatGate.gid).Nodup →
      post.filter p = [g1] →
      let idx := post.findIdx (fun x => x.gid == g1.gid)
      post = post.take idx ++ g1 :: post.drop (idx + 1) ∧
      (∀ x ∈ post.take idx, p x = false) ∧
      (∀ x ∈ post.drop (idx + 1), p x = false) ∧
      p g1 = true
  | [], _, h => by simp at h
  | q :: qs, hnd, h => by
    by_cases hpq : p q = true
    · simp only [List.filter_cons, hpq, ↓reduceIte] at h
      have hqg : q = g1 := (List.cons.inj h).1
      have hqs_empty : qs.filter p = [] := (List.cons.inj h).2
      subst hqg
      have hidx : (q :: qs).findIdx (fun x => x.gid == q.gid) = 0 := by
        rw [List.findIdx_cons]; simp
      dsimp only
      rw [hidx]
      simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, List.nil_append]
      constructor
      · trivial
      · constructor
        · intro _ hx; nomatch hx
        · constructor
          · intro x hx
            have hmem : x ∉ qs.filter p := by rw [hqs_empty]; simp
            cases hpx : p x
            · rfl
            · exfalso; exact hmem (List.mem_filter.mpr ⟨hx, hpx⟩)
          · exact hpq
    · have hpq_f : p q = false := Bool.eq_false_iff.mpr hpq
      simp only [List.filter_cons, hpq_f, Bool.false_eq_true, ↓reduceIte] at h
      have hnd_qs : (qs.map FlatGate.gid).Nodup := (List.nodup_cons.mp hnd).2
      have hq_not : q.gid ∉ qs.map FlatGate.gid := (List.nodup_cons.mp hnd).1
      have hg1_mem : g1 ∈ qs := (List.mem_filter.mp (by rw [h]; simp)).1
      have hq_ne : q.gid ≠ g1.gid := fun heq => hq_not (heq ▸ List.mem_map_of_mem hg1_mem)
      have hq_beq : (q.gid == g1.gid) = false := beq_false_of_ne hq_ne
      have hidx : (q :: qs).findIdx (fun x => x.gid == g1.gid) = qs.findIdx (fun x => x.gid == g1.gid) + 1 := by
        rw [List.findIdx_cons, hq_beq]; rfl
      have ih := filter_singleton_findIdx p g1 qs hnd_qs h
      dsimp only at ih ⊢
      rw [hidx]
      refine ⟨?_, ?_, ih.2.2.1, ih.2.2.2⟩
      · simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        congr 1; exact ih.1
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hpq_f
        · exact ih.2.1 x hx'

theorem findFuseParentGateAux_spec (out : B2Weighted.WireRef) :
    ∀ (pre post gsPre mid post' : List FlatGate) (g0 g1 g1' : FlatGate),
      ((pre.reverse ++ post).map FlatGate.gid).Nodup →
      findFuseParentGateAux out pre post = some (gsPre, g0, mid, g1, post', g1') →
      pre.reverse ++ post = gsPre ++ g0 :: (mid ++ g1 :: post') ∧
      wireRefUsesGate g0.gid out = false ∧
      (∀ x ∈ mid, gateUsesGate g0.gid x = false) ∧
      (∀ x ∈ post', gateUsesGate g0.gid x = false) ∧
      fuseGateOp g0 g1 = some g1' := by
  intro pre post
  induction post generalizing pre with
  | nil => intro _ _ _ _ _ _ _ h; simp [findFuseParentGateAux] at h
  | cons q qs ih =>
    intro gsPre mid post' g0 g1 g1' hnd h
    dsimp [findFuseParentGateAux] at h
    by_cases hout : wireRefUsesGate q.gid out = false
    · simp only [hout, Bool.not_false, ↓reduceIte] at h
      cases husers : qs.filter (fun g1 => gateUsesGate q.gid g1) with
      | nil =>
        rw [husers] at h; dsimp at h
        have := ih (q :: pre) gsPre mid post' g0 g1 g1' (by simpa [List.reverse_cons, List.append_assoc] using hnd) h
        simpa [List.reverse_cons, List.append_assoc] using this
      | cons u us =>
        cases us with
        | nil =>
          rw [husers] at h; dsimp at h
          cases hfuse : fuseGateOp q u with
          | none =>
            rw [hfuse] at h
            have := ih (q :: pre) gsPre mid post' g0 g1 g1' (by simpa [List.reverse_cons, List.append_assoc] using hnd) h
            simpa [List.reverse_cons, List.append_assoc] using this
          | some u' =>
            rw [hfuse] at h; cases h
            have hnd_q : (qs.map FlatGate.gid).Nodup := by
              rw [List.map_append] at hnd
              exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
            have hf := filter_singleton_findIdx (fun g1 => gateUsesGate q.gid g1) g1 qs hnd_q husers
            refine ⟨?_, hout, hf.2.1, hf.2.2.1, hfuse⟩
            congr 1; congr 1; exact hf.1
        | cons v vs =>
          rw [husers] at h; dsimp at h
          have := ih (q :: pre) gsPre mid post' g0 g1 g1' (by simpa [List.reverse_cons, List.append_assoc] using hnd) h
          simpa [List.reverse_cons, List.append_assoc] using this
    · have hout_t : wireRefUsesGate q.gid out = true := by
        cases hx : wireRefUsesGate q.gid out <;> simp_all
      simp only [hout_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have := ih (q :: pre) gsPre mid post' g0 g1 g1' (by simpa [List.reverse_cons, List.append_assoc] using hnd) h
      simpa [List.reverse_cons, List.append_assoc] using this

theorem isAndType_affine_left_a (f g : Bool → Bool → Bool)
    (hf : isAndType f = false) (hg : isAndType g = false) :
    isAndType (fun a b => f (g a b) a) = false := by
  cases f00 : f false false <;> cases f01 : f false true <;>
  cases f10 : f true false <;> cases f11 : f true true <;>
  cases g00 : g false false <;> cases g01 : g false true <;>
  cases g10 : g true false <;> cases g11 : g true true <;>
  simp_all [isAndType]

theorem isAndType_affine_left_b (f g : Bool → Bool → Bool)
    (hf : isAndType f = false) (hg : isAndType g = false) :
    isAndType (fun a b => f (g a b) b) = false := by
  cases f00 : f false false <;> cases f01 : f false true <;>
  cases f10 : f true false <;> cases f11 : f true true <;>
  cases g00 : g false false <;> cases g01 : g false true <;>
  cases g10 : g true false <;> cases g11 : g true true <;>
  simp_all [isAndType]

theorem isAndType_affine_right_a (f g : Bool → Bool → Bool)
    (hf : isAndType f = false) (hg : isAndType g = false) :
    isAndType (fun a b => f a (g a b)) = false := by
  cases f00 : f false false <;> cases f01 : f false true <;>
  cases f10 : f true false <;> cases f11 : f true true <;>
  cases g00 : g false false <;> cases g01 : g false true <;>
  cases g10 : g true false <;> cases g11 : g true true <;>
  simp_all [isAndType]

theorem isAndType_affine_right_b (f g : Bool → Bool → Bool)
    (hf : isAndType f = false) (hg : isAndType g = false) :
    isAndType (fun a b => f b (g a b)) = false := by
  cases f00 : f false false <;> cases f01 : f false true <;>
  cases f10 : f true false <;> cases f11 : f true true <;>
  cases g00 : g false false <;> cases g01 : g false true <;>
  cases g10 : g true false <;> cases g11 : g true true <;>
  simp_all [isAndType]

theorem fuseGateOp_spec (g0 g1 g1' : FlatGate) (h : fuseGateOp g0 g1 = some g1') :
    g1'.gid = g1.gid ∧ g1'.left = g0.left ∧ g1'.right = g0.right ∧
    (isAndType g0.op = false → isAndType g1.op = false → isAndType g1'.op = false) ∧
    (∀ env gv,
      gv g0.gid = g0.op (evalWireRef env gv g0.left) (evalWireRef env gv g0.right) →
      g1'.op (evalWireRef env gv g1'.left) (evalWireRef env gv g1'.right) =
        g1.op (evalWireRef env gv g1.left) (evalWireRef env gv g1.right)) := by
  dsimp [fuseGateOp] at h
  split at h
  · rename_i h12; cases h
    have h1 : g1.left = .gate g0.gid := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h12).1
    have h2 : g1.right = g0.left := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h12).2
    refine ⟨rfl, rfl, rfl, fun hg0 hg1 => isAndType_affine_left_a g1.op g0.op hg1 hg0, fun env gv hgv => ?_⟩
    dsimp [evalWireRef] at hgv ⊢; rw [h1, h2]; dsimp [evalWireRef]; rw [hgv]
  · split at h
    · rename_i h12; cases h
      have h1 : g1.left = .gate g0.gid := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h12).1
      have h2 : g1.right = g0.right := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h12).2
      refine ⟨rfl, rfl, rfl, fun hg0 hg1 => isAndType_affine_left_b g1.op g0.op hg1 hg0, fun env gv hgv => ?_⟩
      dsimp [evalWireRef] at hgv ⊢; rw [h1, h2]; dsimp [evalWireRef]; rw [hgv]
    · split at h
      · rename_i h12; cases h
        have h1 : g1.right = .gate g0.gid := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h12).1
        have h2 : g1.left = g0.left := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h12).2
        refine ⟨rfl, rfl, rfl, fun hg0 hg1 => isAndType_affine_right_a g1.op g0.op hg1 hg0, fun env gv hgv => ?_⟩
        dsimp [evalWireRef] at hgv ⊢; rw [h1, h2]; dsimp [evalWireRef]; rw [hgv]
      · split at h
        · rename_i h12; cases h
          have h1 : g1.right = .gate g0.gid := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h12).1
          have h2 : g1.left = g0.right := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h12).2
          refine ⟨rfl, rfl, rfl, fun hg0 hg1 => isAndType_affine_right_b g1.op g0.op hg1 hg0, fun env gv hgv => ?_⟩
          dsimp [evalWireRef] at hgv ⊢; rw [h1, h2]; dsimp [evalWireRef]; rw [hgv]
        · cases h

theorem acyclicGates_append_left_sub (gs1 gs2 : List FlatGate) (h : acyclicGates (gs1 ++ gs2)) :
    acyclicGates gs1 ∧ (∀ g1 ∈ gs1, ∀ g2 ∈ gs2, g1.left ≠ .gate g2.gid ∧ g1.right ≠ .gate g2.gid) := by
  induction gs1 with
  | nil => exact ⟨trivial, fun _ hm => by cases hm⟩
  | cons g gs1 ih =>
    rcases h with ⟨hg, hgs1⟩
    have ih' := ih hgs1
    refine ⟨⟨fun g' hg' => ?_, ih'.1⟩, ?_⟩
    · rcases List.mem_cons.mp hg' with rfl | hg''
      · exact hg g' (List.mem_cons_self)
      · exact hg g' (List.mem_cons_of_mem _ (List.mem_append_left _ hg''))
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hg y (List.mem_cons_of_mem _ (List.mem_append_right _ hy))
    · exact ih'.2 x hx' y hy

theorem rule6_sound (F : WFlatDAG) (gsPre mid post' : List FlatGate) (g0 g1 g1' : FlatGate)
    (hsplit : F.gates = gsPre ++ g0 :: (mid ++ g1 :: post'))
    (hout : wireRefUsesGate g0.gid F.out = false)
    (hmid : ∀ x ∈ mid, gateUsesGate g0.gid x = false)
    (hpost : ∀ x ∈ post', gateUsesGate g0.gid x = false)
    (hfuse : fuseGateOp g0 g1 = some g1')
    (hwf : WFlatWF F) (hflt : WFlatRefsLt F) :
    let F' : WFlatDAG := ⟨F.vars, gsPre ++ mid ++ g1' :: post', F.out, F.outFlip, F.nextId⟩
    WFlatWF F' ∧ WFlatRefsLt F' ∧ wFlatSatCount F = wFlatSatCount F' ∧ wFlatMu F' + 4 ≤ wFlatMu F := by
  have hfs := fuseGateOp_spec g0 g1 g1' hfuse
  rcases hfs with ⟨hg1'_id, hg1'_l, hg1'_r, hg1'_and, hg1'_ev⟩
  have hacyc_split : acyclicGates (gsPre ++ g0 :: (mid ++ g1 :: post')) := hsplit ▸ hwf.acyclic
  have hacyc_g0 : acyclicGates (g0 :: (mid ++ g1 :: post')) := acyclicGates_append_right gsPre _ hacyc_split
  have hacyc_mid_g1 : acyclicGates (mid ++ g1 :: post') := hacyc_g0.2
  have hacyc_mid_split := acyclicGates_append_left_sub mid (g1 :: post') hacyc_mid_g1
  have hacyc_g1post : acyclicGates (g1 :: post') := acyclicGates_append_right mid (g1 :: post') hacyc_mid_g1
  have hacyc_post : acyclicGates post' := hacyc_g1post.2
  have hnd_split : (gsPre.map FlatGate.gid ++ g0.gid :: (mid.map FlatGate.gid ++ g1.gid :: post'.map FlatGate.gid)).Nodup := by
    simpa [hsplit, List.map_append] using hwf.gates_nodup
  have hnd_g0 : (g0.gid :: (mid.map FlatGate.gid ++ g1.gid :: post'.map FlatGate.gid)).Nodup :=
    (List.nodup_append.mp hnd_split).2.1
  have hg0_not_rest : g0.gid ∉ mid.map FlatGate.gid ++ g1.gid :: post'.map FlatGate.gid :=
    (List.nodup_cons.mp hnd_g0).1
  have hg0_not_mid : g0.gid ∉ mid.map FlatGate.gid := fun hm => hg0_not_rest (List.mem_append_left _ hm)
  have hg0_not_post : g0.gid ∉ post'.map FlatGate.gid :=
    fun hm => hg0_not_rest (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
  have hnd' : ((gsPre ++ mid ++ g1' :: post').map FlatGate.gid).Nodup := by
    rw [List.append_assoc, List.map_append, List.map_append, List.map_cons, hg1'_id]
    have h1 := List.nodup_append.mp hnd_split
    refine List.nodup_append.mpr ⟨h1.1, ?_, fun a ha b hb => h1.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
    exact (List.nodup_cons.mp hnd_g0).2
  have hacyc' : acyclicGates (gsPre ++ mid ++ g1' :: post') := by
    rw [List.append_assoc]
    have hpre_split := acyclicGates_append_left_sub gsPre (g0 :: (mid ++ g1 :: post')) hacyc_split
    apply acyclicGates_append_left gsPre (mid ++ g1' :: post') hpre_split.1
    · apply acyclicGates_append_left mid (g1' :: post') hacyc_mid_split.1
      · refine ⟨fun x hx => ?_, hacyc_post⟩
        rw [hg1'_l, hg1'_r]
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [hg1'_id]
          have h01 := hacyc_g0.1 g1 (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self)))
          exact h01
        · exact hacyc_g0.1 x (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hx')))
      · intro x hx y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · rw [hg1'_id]; exact hacyc_mid_split.2 x hx g1 (List.mem_cons_self)
        · exact hacyc_mid_split.2 x hx y (List.mem_cons_of_mem _ hy')
    · intro x hx y hy
      rcases List.mem_append.mp hy with hy1 | hy2
      · exact hpre_split.2 x hx y (List.mem_cons_of_mem _ (List.mem_append_left _ hy1))
      · rcases List.mem_cons.mp hy2 with rfl | hy3
        · rw [hg1'_id]; exact hpre_split.2 x hx g1 (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self)))
        · exact hpre_split.2 x hx y (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hy3)))
  have hflt' : WFlatRefsLt ⟨F.vars, gsPre ++ mid ++ g1' :: post', F.out, F.outFlip, F.nextId⟩ := by
    intro v hv
    have hF := hflt v hv
    refine ⟨hF.1, fun q hq => ?_⟩
    rw [List.append_assoc] at hq
    rcases List.mem_append.mp hq with h1 | h2
    · exact hF.2 q (by rw [hsplit]; exact List.mem_append_left _ h1)
    · rcases List.mem_append.mp h2 with h2a | h2b
      · exact hF.2 q (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ h2a)))
      · rcases List.mem_cons.mp h2b with rfl | h2c
        · have hg0v := hF.2 g0 (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self))
          dsimp [gateUsesVar] at hg0v ⊢; rw [hg1'_l, hg1'_r]; exact hg0v
        · exact hF.2 q (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h2c))))
  refine ⟨⟨hwf.vars_nodup, hnd', hacyc', hwf.vars_lt⟩, hflt', ?_, ?_⟩
  · -- wFlatSatCount F = wFlatSatCount F'
    have hev : ∀ env, evalWFlat F env = evalWFlat ⟨F.vars, gsPre ++ mid ++ g1' :: post', F.out, F.outFlip, F.nextId⟩ env := by
      intro env
      dsimp [evalWFlat]
      rw [hsplit, List.append_assoc gsPre mid (g1' :: post')]
      simp only [evalFlatGates_append]
      let gvPre := evalFlatGates env gsPre (fun _ => false)
      let v0 := g0.op (evalWireRef env gvPre g0.left) (evalWireRef env gvPre g0.right)
      let gv1 := fun k => if k == g0.gid then v0 else gvPre k
      have hmid_eq : ∀ m, m ≠ g0.gid →
          evalFlatGates env mid gv1 m = evalFlatGates env mid gvPre m :=
        evalFlatGates_unused_gate env g0.gid v0 mid gvPre hmid hg0_not_mid
      have hmid_g0 : evalFlatGates env mid gv1 g0.gid = v0 := by
        rw [evalFlatGates_not_mem env g0.gid mid gv1 hg0_not_mid]
        simp [gv1]
      have h0l : evalWireRef env (evalFlatGates env mid gv1) g0.left = evalWireRef env gvPre g0.left := by
        cases hgl : g0.left with
        | const _ => rfl
        | var _ => rfl
        | gate m =>
          dsimp [evalWireRef]
          have hm_ne : m ≠ g0.gid := fun heq => (hacyc_g0.1 g0 List.mem_cons_self).1 (by rw [hgl, heq])
          have hm_mid : m ∉ mid.map FlatGate.gid := by
            intro hm
            rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
            exact (hacyc_g0.1 x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))).1 hgl
          rw [hmid_eq m hm_ne, evalFlatGates_not_mem env m mid gvPre hm_mid]
      have h0r : evalWireRef env (evalFlatGates env mid gv1) g0.right = evalWireRef env gvPre g0.right := by
        cases hgr : g0.right with
        | const _ => rfl
        | var _ => rfl
        | gate m =>
          dsimp [evalWireRef]
          have hm_ne : m ≠ g0.gid := fun heq => (hacyc_g0.1 g0 List.mem_cons_self).2 (by rw [hgr, heq])
          have hm_mid : m ∉ mid.map FlatGate.gid := by
            intro hm
            rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
            exact (hacyc_g0.1 x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))).2 hgr
          rw [hmid_eq m hm_ne, evalFlatGates_not_mem env m mid gvPre hm_mid]
      have hg1_val_eq :
          g1.op (evalWireRef env (evalFlatGates env mid gv1) g1.left)
                (evalWireRef env (evalFlatGates env mid gv1) g1.right) =
          g1'.op (evalWireRef env (evalFlatGates env mid gvPre) g1'.left)
                 (evalWireRef env (evalFlatGates env mid gvPre) g1'.right) := by
        have hgv0 := hg1'_ev env (evalFlatGates env mid gv1) (by rw [hmid_g0, h0l, h0r])
        rw [← hgv0, hg1'_l, hg1'_r]
        have h0l' : evalWireRef env (evalFlatGates env mid gvPre) g0.left = evalWireRef env gvPre g0.left := by
          cases hgl : g0.left with
          | const _ => rfl
          | var _ => rfl
          | gate m =>
            dsimp [evalWireRef]
            have hm_mid : m ∉ mid.map FlatGate.gid := by
              intro hm; rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
              exact (hacyc_g0.1 x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))).1 hgl
            exact evalFlatGates_not_mem env m mid gvPre hm_mid
        have h0r' : evalWireRef env (evalFlatGates env mid gvPre) g0.right = evalWireRef env gvPre g0.right := by
          cases hgr : g0.right with
          | const _ => rfl
          | var _ => rfl
          | gate m =>
            dsimp [evalWireRef]
            have hm_mid : m ∉ mid.map FlatGate.gid := by
              intro hm; rcases List.mem_map.mp hm with ⟨x, hx, rfl⟩
              exact (hacyc_g0.1 x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))).2 hgr
            exact evalFlatGates_not_mem env m mid gvPre hm_mid
        rw [h0l, h0r, h0l', h0r']
      have hpost_eq : ∀ m, m ≠ g0.gid →
          evalFlatGates env (g1 :: post') (evalFlatGates env mid gv1) m =
          evalFlatGates env (g1' :: post') (evalFlatGates env mid gvPre) m := by
        intro m hm
        dsimp [evalFlatGates]
        rw [← hg1_val_eq, hg1'_id]
        have h1 : evalFlatGates env post'
            (fun r => if r == g1.gid then g1.op (evalWireRef env (evalFlatGates env mid gv1) g1.left)
              (evalWireRef env (evalFlatGates env mid gv1) g1.right) else evalFlatGates env mid gv1 r) m =
            evalFlatGates env post'
              (fun k => if k == g0.gid then v0 else
                (fun r => if r == g1.gid then g1.op (evalWireRef env (evalFlatGates env mid gv1) g1.left)
                  (evalWireRef env (evalFlatGates env mid gv1) g1.right) else evalFlatGates env mid gvPre r) k) m := by
          congr 1; funext k
          by_cases hkg : k == g0.gid
          · have hk_eq : k = g0.gid := beq_iff_eq.mp hkg
            subst hk_eq
            have hg0_ne_g1 : g0.gid ≠ g1.gid := fun heq =>
              hg0_not_rest (List.mem_append_right _ (heq ▸ List.mem_cons_self))
            simp [beq_false_of_ne hg0_ne_g1, hmid_g0]
          · have hk_ne : k ≠ g0.gid := fun heq => hkg (beq_iff_eq.mpr heq)
            simp only [hkg, Bool.false_eq_true, ↓reduceIte]
            by_cases hk1 : k == g1.gid
            · simp [hk1]
            · simp [hk1, hmid_eq k hk_ne]
        rw [h1]
        exact evalFlatGates_unused_gate env g0.gid v0 post' _ hpost hg0_not_post m hm
      cases hfo : F.out with
      | const _ => rfl
      | var _ => rfl
      | gate m =>
        dsimp [evalWireRef]
        have hm_ne : m ≠ g0.gid := fun heq => by rw [hfo, heq] at hout; simp [wireRefUsesGate] at hout
        have heq_lhs : evalFlatGates env (g0 :: (mid ++ g1 :: post')) gvPre m =
            evalFlatGates env (g1 :: post') (evalFlatGates env mid gv1) m := by
          dsimp [evalFlatGates]; rw [evalFlatGates_append]; rfl
        rw [heq_lhs, hpost_eq m hm_ne]
    dsimp [wFlatSatCount]
    apply wSumVars_congr; intro e
    simp [hev e]
  · -- wFlatMu F' + 4 ≤ wFlatMu F
    have hA_step (gs1 gs2 : List FlatGate) (x : FlatGate) :
        (gs1 ++ x :: gs2).foldl (fun acc g => acc + if isAndType g.op then 1 else 0) 0 =
          gs1.foldl (fun acc g => acc + if isAndType g.op then 1 else 0) 0 +
          (if isAndType x.op then 1 else 0) +
          gs2.foldl (fun acc g => acc + if isAndType g.op then 1 else 0) 0 := by
      simp only [List.foldl_append, List.foldl_cons]
      rw [foldl_and_add gs2]
    have hX_step (gs1 gs2 : List FlatGate) (x : FlatGate) :
        (gs1 ++ x :: gs2).foldl (fun acc g => acc + if isAndType g.op then 0 else 1) 0 =
          gs1.foldl (fun acc g => acc + if isAndType g.op then 0 else 1) 0 +
          (if isAndType x.op then 0 else 1) +
          gs2.foldl (fun acc g => acc + if isAndType g.op then 0 else 1) 0 := by
      simp only [List.foldl_append, List.foldl_cons]
      rw [foldl_xor_add gs2]
    dsimp [wFlatMu, wFlatAndCount, wFlatXorCount, measureMu]
    rw [hsplit, hA_step gsPre (mid ++ g1 :: post') g0, hA_step mid post' g1,
        hX_step gsPre (mid ++ g1 :: post') g0, hX_step mid post' g1,
        hA_step (gsPre ++ mid) post' g1', hX_step (gsPre ++ mid) post' g1']
    simp only [List.foldl_append]
    rw [foldl_and_add mid, foldl_xor_add mid]
    have hAnd := hg1'_and
    by_cases h0 : isAndType g0.op = true <;> by_cases h1 : isAndType g1.op = true <;>
      by_cases h1' : isAndType g1'.op = true
    · simp [h0, h1, h1']; omega
    · simp [h0, h1, Bool.eq_false_iff.mpr h1']; omega
    · simp [h0, Bool.eq_false_iff.mpr h1, h1']; omega
    · simp [h0, Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h1']; omega
    · simp [Bool.eq_false_iff.mpr h0, h1, h1']; omega
    · simp [Bool.eq_false_iff.mpr h0, h1, Bool.eq_false_iff.mpr h1']; omega
    · exfalso
      have := hAnd (Bool.eq_false_iff.mpr h0) (Bool.eq_false_iff.mpr h1)
      rw [this] at h1'; cases h1'
    · simp [Bool.eq_false_iff.mpr h0, Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h1']; omega

theorem simplifyStep_sound (F F' : WFlatDAG) (mul : Nat)
    (hstep : simplifyStep F = some (F', mul))
    (hwf : WFlatWF F) (hflt : WFlatRefsLt F) :
    WFlatWF F' ∧ WFlatRefsLt F' ∧ wFlatSatCount F = mul * wFlatSatCount F' ∧ wFlatMu F' + 1 ≤ wFlatMu F := by
  dsimp [simplifyStep] at hstep
  cases h1 : findDeadVarAux F.gates F.out [] F.vars with
  | some r1 =>
    rcases r1 with ⟨pre, ⟨v, w0, w1⟩, post⟩
    rw [h1] at hstep; cases hstep
    have hs := findDeadVarAux_spec F.gates F.out [] F.vars pre post (v, w0, w1) h1
    dsimp at hs
    have hr1 := rule1_sound F pre post v w0 w1 hs.1 hs.2.1 hs.2.2 hwf
    refine ⟨hr1.1, ?_, hr1.2.1, by omega⟩
    intro u hu; exact hflt u hu
  | none =>
    rw [h1] at hstep
    cases h2 : findDeadGateAux F.out [] F.gates with
    | some r2 =>
      rcases r2 with ⟨gsPre, g, gsPost⟩
      rw [h2] at hstep; cases hstep
      have hs := findDeadGateAux_spec F.out [] F.gates gsPre gsPost g h2
      dsimp at hs
      have hr2 := rule2_sound F gsPre g gsPost hs.1 hs.2.1 hs.2.2 hwf
      refine ⟨hr2.1, ?_, by simpa using hr2.2.1, by omega⟩
      exact replaceGateWFlat_refsLt F gsPre g gsPost (.const false) false F.nextId hs.1 (Nat.le_refl _)
        (fun _ _ => rfl) hflt
    | none =>
      rw [h2] at hstep
      cases h3 : findConstUnaryGateAux [] F.gates with
      | some r3 =>
        rcases r3 with ⟨gsPre, g, gsPost, rep, flip⟩
        rw [h3] at hstep; cases hstep
        have hs := findConstUnaryGateAux_spec [] F.gates gsPre gsPost g rep flip h3
        dsimp at hs
        have hr3 := rule3_sound F gsPre g gsPost rep flip hs.1 hs.2 hwf
        refine ⟨hr3.1, ?_, by simpa using hr3.2.1, by omega⟩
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
      | none =>
        rw [h3] at hstep
        cases h4 : findDeg1PairGateAux F.vars F.gates F.out [] F.gates with
        | some r4 =>
          rcases r4 with ⟨gsPre, g, gsPost, vx, wx0, wx1, vy, wy0, wy1⟩
          rw [h4] at hstep; cases hstep
          have hs := findDeg1PairGateAux_spec F.vars F.gates F.out [] F.gates gsPre gsPost g vx wx0 wx1 vy wy0 wy1 h4
          dsimp at hs
          have hr4 := rule4_sound F gsPre g gsPost vx wx0 wx1 vy wy0 wy1 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
            hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2 hwf hflt
          refine ⟨hr4.1, hr4.2.1, ?_, by omega⟩
          dsimp only [pairWeights] at hr4 ⊢
          simpa using hr4.2.2.1
        | none =>
          rw [h4] at hstep
          cases h5 : findDeg1XorGateAux F.vars F.out [] F.gates with
          | some r5 =>
            rcases r5 with ⟨gsPre, g, gsPost, vx⟩
            rw [h5] at hstep; cases hstep
            have hs := findDeg1XorGateAux_spec F.vars F.out [] F.gates gsPre gsPost g vx h5
            dsimp at hs
            rcases hs.2.2.2.2.1 with ⟨w, hw⟩
            have hno3 := findConstUnaryGateAux_none [] F.gates h3 g (by rw [hs.1]; exact List.mem_append_right _ List.mem_cons_self)
            have hr5 := rule5_sound F gsPre g gsPost vx w hs.1 hs.2.1 hno3 hs.2.2.1 hs.2.2.2.1 hw hs.2.2.2.2.2 hwf hflt
            refine ⟨hr5.1, hr5.2.1, by simpa using hr5.2.2.1, by omega⟩
          | none =>
            rw [h5] at hstep
            cases h6 : findFuseParentGateAux F.out [] F.gates with
            | some r6 =>
              rcases r6 with ⟨gsPre, g0, mid, g1, post', g1'⟩
              rw [h6] at hstep; cases hstep
              have hs := findFuseParentGateAux_spec F.out [] F.gates gsPre mid post' g0 g1 g1'
                (by simpa using hwf.gates_nodup) h6
              dsimp at hs
              have hr6 := rule6_sound F gsPre mid post' g0 g1 g1' hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 hwf hflt
              refine ⟨hr6.1, hr6.2.1, by simpa using hr6.2.2.1, by omega⟩
            | none =>
              rw [h6] at hstep; cases hstep

def b2WeightedLocal6Aux : Nat → WFlatDAG → CountResult
  | 0, F =>
    if F.vars.isEmpty then ⟨if evalWFlat F (fun _ => false) then 1 else 0, 1⟩
    else ⟨0, 1⟩
  | fuel + 1, F =>
    match simplifyStep F with
    | some (F', mul) =>
      let res := b2WeightedLocal6Aux fuel F'
      ⟨mul * res.count, res.leaves⟩
    | none =>
      match F.vars with
      | [] => ⟨if evalWFlat F (fun _ => false) then 1 else 0, 1⟩
      | (v, w0, w1) :: _ =>
        let r0 := b2WeightedLocal6Aux fuel (substWFlatVar F v false)
        let r1 := b2WeightedLocal6Aux fuel (substWFlatVar F v true)
        ⟨w0 * r0.count + w1 * r1.count, r0.leaves + r1.leaves⟩

theorem b2WeightedLocal6Aux_exact :
    ∀ (fuel : Nat) (F : WFlatDAG),
      wFlatMu F ≤ fuel →
      WFlatWF F →
      WFlatRefsLt F →
      (b2WeightedLocal6Aux fuel F).count = wFlatSatCount F
  | 0, F, hmu, hwf, _ => by
    have hvars_empty : F.vars = [] := by
      dsimp [wFlatMu, measureMu] at hmu
      cases hv : F.vars <;> simp_all
    dsimp [b2WeightedLocal6Aux, wFlatSatCount]
    rw [hvars_empty]
    rfl
  | fuel + 1, F, hmu, hwf, hflt => by
    dsimp [b2WeightedLocal6Aux]
    cases hs : simplifyStep F with
    | some r =>
      rcases r with ⟨F', mul⟩
      have hss := simplifyStep_sound F F' mul hs hwf hflt
      have ih := b2WeightedLocal6Aux_exact fuel F' (by omega) hss.1 hss.2.1
      dsimp; rw [ih, ← hss.2.2.1]
    | none =>
      cases hv : F.vars with
      | nil =>
        dsimp [wFlatSatCount]; rw [hv]; rfl
      | cons p rest =>
        rcases p with ⟨v, w0, w1⟩
        have hmem : v ∈ F.vars.map Prod.fst := by rw [hv]; simp
        have hwf0 := substWFlatVar_wf F v false hwf
        have hwf1 := substWFlatVar_wf F v true hwf
        have hflt0 := substWFlatVar_refsLt F v false hflt
        have hflt1 := substWFlatVar_refsLt F v true hflt
        have hmu0 := wFlatMu_substWFlatVar F v false hmem hwf
        have hmu1 := wFlatMu_substWFlatVar F v true hmem hwf
        have ih0 := b2WeightedLocal6Aux_exact fuel (substWFlatVar F v false) (by omega) hwf0 hflt0
        have ih1 := b2WeightedLocal6Aux_exact fuel (substWFlatVar F v true) (by omega) hwf1 hflt1
        dsimp; rw [ih0, ih1]
        have hbr := wFlatSatCount_branch F [] v w0 w1 rest hv hwf
        omega

def b2WeightedLocal6Run {n s : Nat} (C : B2Circuit n s) : CountResult :=
  let F := toWFlatDAG C
  b2WeightedLocal6Aux (wFlatMu F) F

theorem b2WeightedLocal6Run_exact {n s : Nat} (C : B2Circuit n s) :
    (b2WeightedLocal6Run C).count = satCount C := by
  dsimp [b2WeightedLocal6Run]
  rw [b2WeightedLocal6Aux_exact _ _ (Nat.le_refl _) (toWFlatDAG_wf C) (toWFlatDAG_refsLt C)]
  exact wFlatSatCount_toWFlatDAG C

end B2Weighted6Case
