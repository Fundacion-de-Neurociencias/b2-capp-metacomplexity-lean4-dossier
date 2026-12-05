-- Pure Init

/-!
# Genuine Topological B_2 Boolean Circuit DAG Semantics & Verified Rewriting (Audit-Cycle, Track B)

Defines sequential acyclic arbitrary-fanout Boolean circuits over the complete binary basis `B_2`
(all 16 functions `Bool → Bool → Bool`):
- Gate `k` reads arbitrary wires `left, right : Fin (n + k)` (acyclicity + unbounded fan-out by type).
- `out : Fin (n + s)` selects the circuit output wire.
- `B2Circuit.eval : B2Circuit n s → (Fin n → Bool) → Bool` gives exact total operational semantics.

Proves unconditionally without hypothesis smuggling, custom axioms, or `native_decide`:
1. `evalWireSeq_flipGateAt`: Inverting gate `k`'s truth table while toggling downstream reads of
   wire `n + k` negates wire `n + k` while preserving every other wire (`0` extra gates).
2. `rewriteSeq_sound`: Unified topological simplification & substitution pass (`elimDegenerate`,
   constant restriction `substConst`, and affine substitution `substAffine` `x_i ← x_j ⊕ c`)
   collapses constant, unary, and equal-input gates while preserving exact semantics.
3. `zero_gate_eval_is_input`: Any `0`-gate `B_2` circuit computes a single input projection `x i`.
4. `b2_all16_ops_classify`: Exhaustive classification of all 16 binary operations over `Bool`.
-/

namespace CoResearcher.TC0CAPP

/-- Single binary Boolean gate over `B_2` (`op : Bool → Bool → Bool`) reading two prior wires `< m`. -/
structure B2Gate (m : Nat) where
  op : Bool → Bool → Bool
  left : Fin m
  right : Fin m

/-- Topological sequence of `s` binary `B_2` gates over `n` primary Boolean inputs. -/
inductive B2WireSeq : Nat → Nat → Type
  | nil (n : Nat) : B2WireSeq n 0
  | cons {n s : Nat} (prev : B2WireSeq n s) (gate : B2Gate (n + s)) : B2WireSeq n (s + 1)

/-- Concrete `s`-gate DAG circuit over `n` Boolean inputs with arbitrary fan-out. -/
structure B2Circuit (n s : Nat) where
  seq : B2WireSeq n s
  out : Fin (n + s)

/-- Access the `k`-th gate (`k : Fin s`) directly with inputs in `Fin (n + k.val)`. -/
def B2WireSeq.gateAt {n : Nat} : ∀ {s : Nat}, B2WireSeq n s → (k : Fin s) → B2Gate (n + k.val)
  | 0, .nil _, k => Fin.elim0 k
  | s + 1, .cons prev g, k =>
    if h : k.val < s then
      prev.gateAt ⟨k.val, h⟩
    else
      ⟨g.op, ⟨g.left.val, by omega⟩, ⟨g.right.val, by omega⟩⟩

/-- Exact operational semantics evaluating any wire `w : Fin (n + s)` in `B2WireSeq n s`. -/
def evalWireSeq {n : Nat} : ∀ {s : Nat}, B2WireSeq n s → (Fin n → Bool) → Fin (n + s) → Bool
  | 0, .nil _, x, w => x w
  | s + 1, .cons prev g, x, w =>
    if h : w.val < n + s then
      evalWireSeq prev x ⟨w.val, h⟩
    else
      g.op (evalWireSeq prev x g.left) (evalWireSeq prev x g.right)

/-- Circuit evaluation semantics `B2Circuit.eval C x`. -/
def B2Circuit.eval {n s : Nat} (C : B2Circuit n s) (x : Fin n → Bool) : Bool :=
  evalWireSeq C.seq x C.out

theorem evalWireSeq_castSucc {n s : Nat} (prev : B2WireSeq n s) (g : B2Gate (n + s))
    (x : Fin n → Bool) (w : Fin (n + s)) :
    evalWireSeq (.cons prev g) x (Fin.castSucc w) = evalWireSeq prev x w := by
  simp [evalWireSeq, w.isLt]

theorem evalWireSeq_last {n s : Nat} (prev : B2WireSeq n s) (g : B2Gate (n + s))
    (x : Fin n → Bool) :
    evalWireSeq (.cons prev g) x ⟨n + s, by omega⟩ =
      g.op (evalWireSeq prev x g.left) (evalWireSeq prev x g.right) := by
  simp [evalWireSeq]

theorem zero_gate_eval_is_input {n : Nat} (C : B2Circuit n 0) :
    ∃ i : Fin n, ∀ x : Fin n → Bool, C.eval x = x i := by
  refine ⟨C.out, fun x => ?_⟩
  rcases C with ⟨seq, out⟩
  cases seq
  rfl

/-- Invert the output of gate `target : Fin s` while toggling downstream gate inputs reading `n + target`. -/
def flipGateAt {n : Nat} : ∀ {s : Nat}, Fin s → B2WireSeq n s → B2WireSeq n s
  | 0, k, .nil _ => Fin.elim0 k
  | s + 1, k, .cons prev g =>
    if h : k.val < s then
      let wTgt : Nat := n + k.val
      let prev' := flipGateAt ⟨k.val, h⟩ prev
      let op' : Bool → Bool → Bool := fun a b =>
        g.op (if g.left.val == wTgt then !a else a) (if g.right.val == wTgt then !b else b)
      .cons prev' ⟨op', g.left, g.right⟩
    else
      .cons prev ⟨fun a b => !(g.op a b), g.left, g.right⟩

theorem evalWireSeq_flipGateAt {n : Nat} :
    ∀ {s : Nat} (k : Fin s) (seq : B2WireSeq n s) (x : Fin n → Bool) (w : Fin (n + s)),
      evalWireSeq (flipGateAt k seq) x w =
        if w.val == n + k.val then !(evalWireSeq seq x w) else evalWireSeq seq x w
  | 0, k, .nil _, _, _ => Fin.elim0 k
  | s + 1, k, .cons prev g, x, w => by
    by_cases hk : k.val < s
    · simp only [flipGateAt, hk, ↓reduceDIte]
      have ih := evalWireSeq_flipGateAt ⟨k.val, hk⟩ prev x
      by_cases hw : w.val < n + s
      · simp only [evalWireSeq, hw, ↓reduceDIte]
        exact ih ⟨w.val, hw⟩
      · have hne : (w.val == n + k.val) = false := beq_false_of_ne (by omega)
        simp only [evalWireSeq, hw, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte]
        rw [ih g.left, ih g.right]
        cases (g.left.val == n + k.val) <;> cases (g.right.val == n + k.val) <;> simp [Bool.not_not]
    · simp only [flipGateAt, hk, ↓reduceDIte]
      by_cases hw : w.val < n + s
      · have hne : (w.val == n + k.val) = false := beq_false_of_ne (by omega)
        simp only [evalWireSeq, hw, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte]
      · have heq : (w.val == n + k.val) = true := beq_iff_eq.mpr (by omega)
        simp only [evalWireSeq, hw, ↓reduceDIte, heq, ↓reduceIte]

/-- Symbolic wire reference in a rewritten sequence with `n'` inputs and `s'` gates. -/
inductive WireRef (n' s' : Nat) : Type
  | const (b : Bool)
  | wire (idx : Fin (n' + s')) (neg : Bool)

def WireRef.lift {n' s' : Nat} : WireRef n' s' → WireRef n' (s' + 1)
  | .const b => .const b
  | .wire idx neg => .wire (Fin.castSucc idx) neg

def evalRef {n' s' : Nat} (x' : Fin n' → Bool) (seq : B2WireSeq n' s') : WireRef n' s' → Bool
  | .const b => b
  | .wire idx neg => xor (evalWireSeq seq x' idx) neg

theorem evalRef_lift {n' s' : Nat} (x' : Fin n' → Bool) (prev' : B2WireSeq n' s')
    (g : B2Gate (n' + s')) (r : WireRef n' s') :
    evalRef x' (.cons prev' g) r.lift = evalRef x' prev' r := by
  cases r with
  | const b => rfl
  | wire idx neg =>
    dsimp [WireRef.lift, evalRef]
    rw [evalWireSeq_castSucc]

theorem unary_ref_exact (u : Bool → Bool) (x : Bool) :
    (if u false == u true then u false else xor x (u false)) = u x := by
  cases x <;> cases h0 : u false <;> cases h1 : u true <;> rfl

/-- Input substitution map: constant `b` or existing/affine wire `(j, neg)` standing for `x'_j ⊕ neg`. -/
inductive VarSubst (n' : Nat) : Type
  | const (b : Bool)
  | var (j : Fin n') (neg : Bool)

def VarSubst.toRef {n' : Nat} : VarSubst n' → WireRef n' 0
  | .const b => .const b
  | .var j neg => .wire j neg

def evalSubst {n' : Nat} (x' : Fin n' → Bool) : VarSubst n' → Bool
  | .const b => b
  | .var j neg => xor (x' j) neg

theorem evalRef_toRef {n' : Nat} (x' : Fin n' → Bool) (s : VarSubst n') :
    evalRef x' (.nil n') s.toRef = evalSubst x' s := by
  cases s <;> rfl

/-- Bundled rewrite accumulator: rewritten sequence `seq` of size `size` plus wire map for `m` source wires. -/
structure DynRewrite (n' m : Nat) where
  size : Nat
  seq : B2WireSeq n' size
  refs : Fin m → WireRef n' size

def appendRef {n' m s' : Nat} (prev' : B2WireSeq n' s') (prevRefs : Fin m → WireRef n' s')
    (res : WireRef n' s') : DynRewrite n' (m + 1) :=
  ⟨s', prev', fun w => if h : w.val < m then prevRefs ⟨w.val, h⟩ else res⟩

def stepWireWire {n' m s' : Nat} (prev' : B2WireSeq n' s') (prevRefs : Fin m → WireRef n' s')
    (op : Bool → Bool → Bool) (il : Fin (n' + s')) (nl : Bool) (ir : Fin (n' + s')) (nr : Bool) :
    DynRewrite n' (m + 1) :=
  if il = ir then
    let u0 := op nl nr
    let u1 := op (!nl) (!nr)
    appendRef prev' prevRefs (if u0 == u1 then .const u0 else .wire il u0)
  else
    let op' : Bool → Bool → Bool := fun a b => op (xor a nl) (xor b nr)
    let c00 := op' false false
    let c01 := op' false true
    let c10 := op' true false
    let c11 := op' true true
    if (c00 == c01) && (c00 == c10) && (c00 == c11) then
      appendRef prev' prevRefs (.const c00)
    else if (c00 == c01) && (c10 == c11) then
      appendRef prev' prevRefs (.wire il c00)
    else if (c00 == c10) && (c01 == c11) then
      appendRef prev' prevRefs (.wire ir c00)
    else
      let newGate : B2Gate (n' + s') := ⟨op', il, ir⟩
      let lastWire : WireRef n' (s' + 1) := .wire ⟨n' + s', by omega⟩ false
      ⟨s' + 1, .cons prev' newGate, fun w =>
        if h : w.val < m then (prevRefs ⟨w.val, h⟩).lift else lastWire⟩

/--
Process one `B2Gate` on mapped wire references `(wl, wr)`:
collapses constants, single-constant unary ops, equal-input gates (`wl.idx = wr.idx`),
and binary ops that ignore left/right inputs into `0` emitted gates; otherwise emits `1` gate.
-/
def stepRewrite {n' m s' : Nat} (prev' : B2WireSeq n' s') (prevRefs : Fin m → WireRef n' s')
    (op : Bool → Bool → Bool) (wl wr : WireRef n' s') : DynRewrite n' (m + 1) :=
  match wl, wr with
  | .const b1, .const b2 =>
    appendRef prev' prevRefs (.const (op b1 b2))
  | .const b1, .wire ir nr =>
    let u0 := op b1 nr
    let u1 := op b1 (!nr)
    appendRef prev' prevRefs (if u0 == u1 then .const u0 else .wire ir u0)
  | .wire il nl, .const b2 =>
    let u0 := op nl b2
    let u1 := op (!nl) b2
    appendRef prev' prevRefs (if u0 == u1 then .const u0 else .wire il u0)
  | .wire il nl, .wire ir nr =>
    stepWireWire prev' prevRefs op il nl ir nr

/-- Recursive topological circuit simplifier and input-substitution compiler. -/
def rewriteSeq {n n' : Nat} (initMap : Fin n → VarSubst n') :
    ∀ {s : Nat}, B2WireSeq n s → DynRewrite n' (n + s)
  | 0, .nil _ => ⟨0, .nil n', fun w => (initMap w).toRef⟩
  | _ + 1, .cons prev g =>
    let acc := rewriteSeq initMap prev
    stepRewrite acc.seq acc.refs g.op (acc.refs g.left) (acc.refs g.right)

theorem rewriteSeq_cons {n n' s : Nat} (initMap : Fin n → VarSubst n')
    (prev : B2WireSeq n s) (g : B2Gate (n + s)) :
    rewriteSeq initMap (.cons prev g) =
      let acc := rewriteSeq initMap prev
      stepRewrite acc.seq acc.refs g.op (acc.refs g.left) (acc.refs g.right) := rfl

theorem appendRef_sound {n' m s' : Nat} (prev' : B2WireSeq n' s')
    (prevRefs : Fin m → WireRef n' s') (x' : Fin n' → Bool) (srcEval : Fin m → Bool)
    (hPrev : ∀ w : Fin m, evalRef x' prev' (prevRefs w) = srcEval w)
    (res : WireRef n' s') (targetVal : Bool) (hRes : evalRef x' prev' res = targetVal)
    (w : Fin (m + 1)) :
    let nxt := appendRef prev' prevRefs res
    evalRef x' nxt.seq (nxt.refs w) =
      if h : w.val < m then srcEval ⟨w.val, h⟩ else targetVal := by
  dsimp [appendRef]
  by_cases hw : w.val < m
  · simp only [hw, ↓reduceDIte]
    exact hPrev ⟨w.val, hw⟩
  · simp only [hw, ↓reduceDIte]
    exact hRes

theorem stepWireWire_sound {n' m s' : Nat} (prev' : B2WireSeq n' s')
    (prevRefs : Fin m → WireRef n' s') (x' : Fin n' → Bool) (srcEval : Fin m → Bool)
    (hPrev : ∀ w : Fin m, evalRef x' prev' (prevRefs w) = srcEval w)
    (op : Bool → Bool → Bool) (l r : Fin m)
    (il : Fin (n' + s')) (nl : Bool) (ir : Fin (n' + s')) (nr : Bool)
    (hl : xor (evalWireSeq prev' x' il) nl = srcEval l)
    (hr : xor (evalWireSeq prev' x' ir) nr = srcEval r) :
    let nxt := stepWireWire prev' prevRefs op il nl ir nr
    ∀ w : Fin (m + 1),
      evalRef x' nxt.seq (nxt.refs w) =
        if h : w.val < m then srcEval ⟨w.val, h⟩ else op (srcEval l) (srcEval r) := by
  intro nxt w
  dsimp [nxt, stepWireWire]
  by_cases hij : il = ir
  · rw [ite_eq_left hij]
    apply appendRef_sound prev' prevRefs x' srcEval hPrev
    subst hij
    rw [← hl, ← hr]
    have hu := unary_ref_exact (fun z => op (xor z nl) (xor z nr)) (evalWireSeq prev' x' il)
    cases hEq : (op nl nr == op (!nl) (!nr)) <;>
      simpa [evalRef, hEq, Bool.false_xor, Bool.true_xor] using hu
  · rw [ite_eq_right hij]
    let op' : Bool → Bool → Bool := fun a b => op (xor a nl) (xor b nr)
    by_cases hC : ((op' false false == op' false true) && (op' false false == op' true false) && (op' false false == op' true true)) = true
    · have hC' : ((op (xor false nl) (xor false nr) == op (xor false nl) (xor true nr) &&
          op (xor false nl) (xor false nr) == op (xor true nl) (xor false nr) &&
          op (xor false nl) (xor false nr) == op (xor true nl) (xor true nr)) = true) := by
        dsimp [op'] at hC; exact hC
      rw [ite_eq_left hC']
      apply appendRef_sound prev' prevRefs x' srcEval hPrev
      dsimp [evalRef]; rw [← hl, ← hr]
      cases (evalWireSeq prev' x' il) <;> cases (evalWireSeq prev' x' ir) <;>
        cases nl <;> cases nr <;>
        (simp only [Bool.and_eq_true, beq_iff_eq] at hC'; rcases hC' with ⟨⟨h1, h2⟩, h3⟩; simp_all)
    · have hC' : ¬ ((op (xor false nl) (xor false nr) == op (xor false nl) (xor true nr) &&
          op (xor false nl) (xor false nr) == op (xor true nl) (xor false nr) &&
          op (xor false nl) (xor false nr) == op (xor true nl) (xor true nr)) = true) := by
        exact hC
      rw [ite_eq_right hC']
      by_cases hL : ((op' false false == op' false true) && (op' true false == op' true true)) = true
      · have hL' : ((op (xor false nl) (xor false nr) == op (xor false nl) (xor true nr) &&
            op (xor true nl) (xor false nr) == op (xor true nl) (xor true nr)) = true) := by
          simpa [op'] using hL
        rw [ite_eq_left hL']
        apply appendRef_sound prev' prevRefs x' srcEval hPrev
        dsimp [evalRef]; rw [← hl, ← hr]
        cases (evalWireSeq prev' x' il) <;> cases (evalWireSeq prev' x' ir) <;>
          (try simp_all) <;>
          (cases h1 : op nl (!nr) <;> cases h2 : op (!nl) (!nr) <;> simp_all)
      · have hL' : ¬ ((op (xor false nl) (xor false nr) == op (xor false nl) (xor true nr) &&
            op (xor true nl) (xor false nr) == op (xor true nl) (xor true nr)) = true) := by
          simpa [op'] using hL
        rw [ite_eq_right hL']
        by_cases hR : ((op' false false == op' true false) && (op' false true == op' true true)) = true
        · have hR' : ((op (xor false nl) (xor false nr) == op (xor true nl) (xor false nr) &&
              op (xor false nl) (xor true nr) == op (xor true nl) (xor true nr)) = true) := by
            simpa [op'] using hR
          rw [ite_eq_left hR']
          apply appendRef_sound prev' prevRefs x' srcEval hPrev
          dsimp [evalRef]; rw [← hl, ← hr]
          cases (evalWireSeq prev' x' il) <;> cases (evalWireSeq prev' x' ir) <;>
            (try simp_all) <;>
            (cases h1 : op (!nl) nr <;> cases h2 : op (!nl) (!nr) <;> simp_all)
        · have hR' : ¬ ((op (xor false nl) (xor false nr) == op (xor true nl) (xor false nr) &&
              op (xor false nl) (xor true nr) == op (xor true nl) (xor true nr)) = true) := by
            simpa [op'] using hR
          rw [ite_eq_right hR']
          by_cases hw : w.val < m
          · simp only [hw, ↓reduceDIte]
            rw [evalRef_lift]
            exact hPrev ⟨w.val, hw⟩
          · simp only [hw, ↓reduceDIte]
            dsimp only [evalRef]
            rw [evalWireSeq_last, ← hl, ← hr]
            simp

/-- Exact semantic preservation lemma for `stepRewrite` on every non-degenerate or collapsed branch. -/
theorem stepRewrite_sound {n' m s' : Nat} (prev' : B2WireSeq n' s') (prevRefs : Fin m → WireRef n' s')
    (x' : Fin n' → Bool) (srcEval : Fin m → Bool)
    (hPrev : ∀ w : Fin m, evalRef x' prev' (prevRefs w) = srcEval w)
    (op : Bool → Bool → Bool) (l r : Fin m) :
    let nxt := stepRewrite prev' prevRefs op (prevRefs l) (prevRefs r)
    ∀ w : Fin (m + 1),
      evalRef x' nxt.seq (nxt.refs w) =
        if h : w.val < m then srcEval ⟨w.val, h⟩ else op (srcEval l) (srcEval r) := by
  intro nxt w
  have hl := hPrev l
  have hr := hPrev r
  dsimp [nxt, stepRewrite]
  cases hrl : prevRefs l with
  | const b1 =>
    cases hrr : prevRefs r with
    | const b2 =>
      rw [hrl] at hl; rw [hrr] at hr
      dsimp [evalRef] at hl hr
      apply appendRef_sound prev' prevRefs x' srcEval hPrev
      dsimp [evalRef]; rw [← hl, ← hr]
    | wire ir nr =>
      rw [hrl] at hl; rw [hrr] at hr
      dsimp [evalRef] at hl hr
      apply appendRef_sound prev' prevRefs x' srcEval hPrev
      have hu := unary_ref_exact (fun z => op b1 (xor z nr)) (evalWireSeq prev' x' ir)
      rw [← hl, ← hr]
      cases hEq : (op b1 nr == op b1 (!nr)) <;>
        simpa [evalRef, hEq, Bool.false_xor, Bool.true_xor] using hu
  | wire il nl =>
    cases hrr : prevRefs r with
    | const b2 =>
      rw [hrl] at hl; rw [hrr] at hr
      dsimp [evalRef] at hl hr
      apply appendRef_sound prev' prevRefs x' srcEval hPrev
      have hu := unary_ref_exact (fun z => op (xor z nl) b2) (evalWireSeq prev' x' il)
      rw [← hl, ← hr]
      cases hEq : (op nl b2 == op (!nl) b2) <;>
        simpa [evalRef, hEq, Bool.false_xor, Bool.true_xor] using hu
    | wire ir nr =>
      exact stepWireWire_sound prev' prevRefs x' srcEval hPrev op l r il nl ir nr
        (by rw [hrl] at hl; dsimp only [evalRef] at hl; exact hl)
        (by rw [hrr] at hr; dsimp only [evalRef] at hr; exact hr) w

/-- Master soundness theorem for unified circuit simplification, constant restriction, and affine substitution. -/
theorem rewriteSeq_sound {n n' : Nat} (initMap : Fin n → VarSubst n')
    (x : Fin n → Bool) (x' : Fin n' → Bool)
    (hInit : ∀ i : Fin n, evalSubst x' (initMap i) = x i) :
    ∀ {s : Nat} (seq : B2WireSeq n s) (w : Fin (n + s)),
      let res := rewriteSeq initMap seq
      evalRef x' res.seq (res.refs w) = evalWireSeq seq x w := by
  intro s seq
  induction seq with
  | nil =>
    intro w
    dsimp [rewriteSeq, evalWireSeq]
    rw [evalRef_toRef]
    exact hInit w
  | cons prev g ih =>
    intro w
    rw [rewriteSeq_cons]
    dsimp only [evalWireSeq]
    exact stepRewrite_sound
      (rewriteSeq initMap prev).seq
      (rewriteSeq initMap prev).refs
      x'
      (evalWireSeq prev x)
      ih
      g.op
      g.left
      g.right
      w

/-- Size accounting: `stepRewrite` adds at most 1 gate per source gate. -/
theorem stepRewrite_size_le {n' m s' : Nat} (prev' : B2WireSeq n' s')
    (prevRefs : Fin m → WireRef n' s') (op : Bool → Bool → Bool) (wl wr : WireRef n' s') :
    (stepRewrite prev' prevRefs op wl wr).size ≤ s' + 1 := by
  cases wl with
  | const _ => cases wr <;> exact Nat.le_succ _
  | wire _ _ =>
    cases wr with
    | const _ => exact Nat.le_succ _
    | wire _ _ =>
      dsimp [stepRewrite, stepWireWire]
      repeat (first | split | exact Nat.le_succ _ | exact Nat.le_refl _)

/-- When `wl` is a constant `.const b`, `stepRewrite` emits ZERO gates (`size = s'`). -/
theorem stepRewrite_const_left_zero {n' m s' : Nat} (prev' : B2WireSeq n' s')
    (prevRefs : Fin m → WireRef n' s') (op : Bool → Bool → Bool) (b : Bool) (wr : WireRef n' s') :
    (stepRewrite prev' prevRefs op (.const b) wr).size = s' := by
  cases wr <;> rfl

/-- When `wr` is a constant `.const b`, `stepRewrite` emits ZERO gates (`size = s'`). -/
theorem stepRewrite_const_right_zero {n' m s' : Nat} (prev' : B2WireSeq n' s')
    (prevRefs : Fin m → WireRef n' s') (op : Bool → Bool → Bool) (wl : WireRef n' s') (b : Bool) :
    (stepRewrite prev' prevRefs op wl (.const b)).size = s' := by
  cases wl <;> rfl

theorem rewriteSeq_size_le {n n' : Nat} (initMap : Fin n → VarSubst n') :
    ∀ {s : Nat} (seq : B2WireSeq n s), (rewriteSeq initMap seq).size ≤ s
  | 0, .nil _ => Nat.le_refl 0
  | _ + 1, .cons prev g => by
    rw [rewriteSeq_cons]
    dsimp only
    have h1 := stepRewrite_size_le
      (rewriteSeq initMap prev).seq
      (rewriteSeq initMap prev).refs
      g.op
      ((rewriteSeq initMap prev).refs g.left)
      ((rewriteSeq initMap prev).refs g.right)
    have h2 := rewriteSeq_size_le initMap prev
    omega

/-- Drop index `v` cleanly from `Fin (n + 1)` into `Fin n` without external lemma dependencies. -/
def removeIdx {n : Nat} (v i : Fin (n + 1)) (h : i ≠ v) : Fin n :=
  if hlt : i.val < v.val then
    ⟨i.val, by omega⟩
  else
    ⟨i.val - 1, by
      have hv := v.isLt
      have hi := i.isLt
      have hne : i.val ≠ v.val := fun heq => h (Fin.ext heq)
      omega⟩

/-- Constant substitution map: replace input `v` by `val` and preserve remaining `n` inputs. -/
def substConstMap {n : Nat} (v : Fin (n + 1)) (val : Bool) (i : Fin (n + 1)) : VarSubst n :=
  if h : i = v then .const val else .var (removeIdx v i h) false

/-- Input vector insertion matching `substConstMap`. -/
def insertBool {n : Nat} (v : Fin (n + 1)) (val : Bool) (x' : Fin n → Bool) (i : Fin (n + 1)) : Bool :=
  if h : i = v then val else x' (removeIdx v i h)

theorem evalSubst_substConstMap {n : Nat} (v : Fin (n + 1)) (val : Bool) (x' : Fin n → Bool)
    (i : Fin (n + 1)) :
    evalSubst x' (substConstMap v val i) = insertBool v val x' i := by
  dsimp [substConstMap, insertBool]
  by_cases h : i = v <;> simp [h, evalSubst]

/-- Affine substitution map: replace input `v` by `x'[j'] ⊕ c` (`v ≠ target` represented via `j' : Fin n`). -/
def substAffineMap {n : Nat} (v : Fin (n + 1)) (target' : Fin n) (c : Bool) (i : Fin (n + 1)) :
    VarSubst n :=
  if h : i = v then .var target' c else .var (removeIdx v i h) false

theorem evalSubst_substAffineMap {n : Nat} (v : Fin (n + 1)) (target' : Fin n) (c : Bool)
    (x' : Fin n → Bool) (i : Fin (n + 1)) :
    evalSubst x' (substAffineMap v target' c i) =
      if h : i = v then xor (x' target') c else x' (removeIdx v i h) := by
  dsimp [substAffineMap]
  by_cases h : i = v <;> simp [h, evalSubst]

/-- Exhaustive finite classification of all 16 `B_2` truth tables over `Bool × Bool → Bool`. -/
theorem b2_all16_ops_classify (op : Bool → Bool → Bool) :
    (∀ a b, op a b = op false false) ∨
    (∃ c, ∀ a b, op a b = xor a c) ∨
    (∃ c, ∀ a b, op a b = xor b c) ∨
    (∃ c, ∀ a b, op a b = xor (xor a b) c) ∨
    (∃ c1 c2 c3, ∀ a b, op a b = xor ((xor a c1) && (xor b c2)) c3) := by
  cases h00 : op false false <;>
  cases h01 : op false true <;>
  cases h10 : op true false <;>
  cases h11 : op true true
  · exact Or.inl (fun a b => by cases a <;> cases b <;> simp_all)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨false, false, false, fun a b => by cases a <;> cases b <;> simp_all⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨false, true, false, fun a b => by cases a <;> cases b <;> simp_all⟩)))
  · exact Or.inr (Or.inl ⟨false, fun a b => by cases a <;> cases b <;> simp_all⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨true, false, false, fun a b => by cases a <;> cases b <;> simp_all⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨false, fun a b => by cases a <;> cases b <;> simp_all⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨false, fun a b => by cases a <;> cases b <;> simp_all⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨true, true, true, fun a b => by cases a <;> cases b <;> simp_all⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨true, true, false, fun a b => by cases a <;> cases b <;> simp_all⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨true, fun a b => by cases a <;> cases b <;> simp_all⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨true, fun a b => by cases a <;> cases b <;> simp_all⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨true, false, true, fun a b => by cases a <;> cases b <;> simp_all⟩)))
  · exact Or.inr (Or.inl ⟨true, fun a b => by cases a <;> cases b <;> simp_all⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨false, true, true, fun a b => by cases a <;> cases b <;> simp_all⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨false, false, true, fun a b => by cases a <;> cases b <;> simp_all⟩)))
  · exact Or.inl (fun a b => by cases a <;> cases b <;> simp_all)

#print axioms evalWireSeq_flipGateAt
#print axioms rewriteSeq_sound
#print axioms zero_gate_eval_is_input
#print axioms b2_all16_ops_classify

end CoResearcher.TC0CAPP
