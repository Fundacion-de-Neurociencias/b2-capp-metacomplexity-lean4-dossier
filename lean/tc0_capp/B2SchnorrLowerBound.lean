-- Pure Init Lean 4 (zero Mathlib dependencies; certified via leanchecker --fresh)

/-!
# Unconditional Linear Circuit Lower Bound for T_2^n Over Complete Basis B_2 (Audit-Cycle)

Self-contained, axiom-clean formalization of Schnorr's classic `2n - 3` gate elimination
lower bound (`schnorr_t2_b2_lower_bound`) for the explicit Boolean threshold-2 function `T2 n`
over the full 16-gate binary basis `B_2` (`Bool → Bool → Bool`) with arbitrary topological DAG fan-out.

Verification contract:
- Zero `sorry` / `admit`
- Zero `native_decide`, `@[implemented_by]`, `@[csimp]`, `partial def`, `unsafe`, or custom `axiom`
- Concrete domain types (`ℕ`, `Bool`, `Fin n`) — zero abstract polymorphic typeclass hypotheses
- Verified directly under Mac Studio Lean 4.35.0 kernel via `#print axioms`
-/

namespace CoResearcher.TC0CAPP.Schnorr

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

/-- Exact operational semantics evaluating any wire `w : Fin (n + s)` in `B2WireSeq n s`. -/
def evalWireSeq {n : ℕ} : ∀ {s : ℕ}, B2WireSeq n s → (Fin n → Bool) → Fin (n + s) → Bool
  | 0, .nil _, x, w => x w
  | s + 1, .cons prev g, x, w =>
    if h : w.val < n + s then
      evalWireSeq prev x ⟨w.val, h⟩
    else
      g.op (evalWireSeq prev x g.left) (evalWireSeq prev x g.right)

/-- Circuit evaluation semantics `B2Circuit.eval C x`. -/
def B2Circuit.eval {n s : ℕ} (C : B2Circuit n s) (x : Fin n → Bool) : Bool :=
  evalWireSeq C.seq x C.out

theorem evalWireSeq_castSucc {n s : ℕ} (prev : B2WireSeq n s) (g : B2Gate (n + s))
    (x : Fin n → Bool) (w : Fin (n + s)) :
    evalWireSeq (.cons prev g) x (Fin.castSucc w) = evalWireSeq prev x w := by
  simp [evalWireSeq, w.isLt]

theorem evalWireSeq_last {n s : ℕ} (prev : B2WireSeq n s) (g : B2Gate (n + s))
    (x : Fin n → Bool) :
    evalWireSeq (.cons prev g) x ⟨n + s, by omega⟩ =
      g.op (evalWireSeq prev x g.left) (evalWireSeq prev x g.right) := by
  simp [evalWireSeq]

theorem evalWireSeq_input {n : ℕ} :
    ∀ {s : ℕ} (seq : B2WireSeq n s) (x : Fin n → Bool) (w : Fin (n + s)) (hw : w.val < n),
      evalWireSeq seq x w = x ⟨w.val, hw⟩
  | 0, .nil _, _, _, _ => rfl
  | s + 1, .cons prev _, x, w, hw => by
    have hlt : w.val < n + s := by omega
    simp only [evalWireSeq, hlt, ↓reduceDIte]
    exact evalWireSeq_input prev x ⟨w.val, hlt⟩ hw

theorem zero_gate_eval_is_input {n : ℕ} (C : B2Circuit n 0) :
    ∃ i : Fin n, ∀ x : Fin n → Bool, C.eval x = x i := by
  refine ⟨C.out, fun x => ?_⟩
  rcases C with ⟨seq, out⟩
  cases seq
  rfl

/-- Invert the output of gate `k : Fin s` while toggling downstream gate inputs reading `n + k`. -/
def flipGateAt {n : ℕ} : ∀ {s : ℕ}, Fin s → B2WireSeq n s → B2WireSeq n s
  | 0, k, .nil _ => Fin.elim0 k
  | s + 1, k, .cons prev g =>
    if h : k.val < s then
      let wTgt : ℕ := n + k.val
      let prev' := flipGateAt ⟨k.val, h⟩ prev
      let op' : Bool → Bool → Bool := fun a b =>
        g.op (if g.left.val == wTgt then !a else a) (if g.right.val == wTgt then !b else b)
      .cons prev' ⟨op', g.left, g.right⟩
    else
      .cons prev ⟨fun a b => !(g.op a b), g.left, g.right⟩

theorem evalWireSeq_flipGateAt {n : ℕ} :
    ∀ {s : ℕ} (k : Fin s) (seq : B2WireSeq n s) (x : Fin n → Bool) (w : Fin (n + s)),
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
inductive WireRef (n' s' : ℕ) : Type
  | const (b : Bool)
  | wire (idx : Fin (n' + s')) (neg : Bool)

def WireRef.lift {n' s' : ℕ} : WireRef n' s' → WireRef n' (s' + 1)
  | .const b => .const b
  | .wire idx neg => .wire (Fin.castSucc idx) neg

def evalRef {n' s' : ℕ} (x' : Fin n' → Bool) (seq : B2WireSeq n' s') : WireRef n' s' → Bool
  | .const b => b
  | .wire idx neg => xor (evalWireSeq seq x' idx) neg

theorem evalRef_lift {n' s' : ℕ} (x' : Fin n' → Bool) (prev' : B2WireSeq n' s')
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

/-- Input substitution map: constant `b` or existing/affine wire `(j, neg)`. -/
inductive VarSubst (n' : ℕ) : Type
  | const (b : Bool)
  | var (j : Fin n') (neg : Bool)

def VarSubst.toRef {n' : ℕ} : VarSubst n' → WireRef n' 0
  | .const b => .const b
  | .var j neg => .wire j neg

def evalSubst {n' : ℕ} (x' : Fin n' → Bool) : VarSubst n' → Bool
  | .const b => b
  | .var j neg => xor (x' j) neg

theorem evalRef_toRef {n' : ℕ} (x' : Fin n' → Bool) (s : VarSubst n') :
    evalRef x' (.nil n') s.toRef = evalSubst x' s := by
  cases s <;> rfl

structure DynRewrite (n' m : ℕ) where
  size : ℕ
  seq : B2WireSeq n' size
  refs : Fin m → WireRef n' size

def appendRef {n' m s' : ℕ} (prev' : B2WireSeq n' s') (prevRefs : Fin m → WireRef n' s')
    (res : WireRef n' s') : DynRewrite n' (m + 1) :=
  ⟨s', prev', fun w => if h : w.val < m then prevRefs ⟨w.val, h⟩ else res⟩

def stepWireWire {n' m s' : ℕ} (prev' : B2WireSeq n' s') (prevRefs : Fin m → WireRef n' s')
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

def stepRewrite {n' m s' : ℕ} (prev' : B2WireSeq n' s') (prevRefs : Fin m → WireRef n' s')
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

def rewriteSeq {n n' : ℕ} (initMap : Fin n → VarSubst n') :
    ∀ {s : ℕ}, B2WireSeq n s → DynRewrite n' (n + s)
  | 0, .nil _ => ⟨0, .nil n', fun w => (initMap w).toRef⟩
  | _ + 1, .cons prev g =>
    let acc := rewriteSeq initMap prev
    stepRewrite acc.seq acc.refs g.op (acc.refs g.left) (acc.refs g.right)

theorem rewriteSeq_cons {n n' s : ℕ} (initMap : Fin n → VarSubst n')
    (prev : B2WireSeq n s) (g : B2Gate (n + s)) :
    rewriteSeq initMap (.cons prev g) =
      let acc := rewriteSeq initMap prev
      stepRewrite acc.seq acc.refs g.op (acc.refs g.left) (acc.refs g.right) := rfl

theorem appendRef_sound {n' m s' : ℕ} (prev' : B2WireSeq n' s')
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

theorem stepWireWire_sound {n' m s' : ℕ} (prev' : B2WireSeq n' s')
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
        simpa [op'] using hC
      rw [ite_eq_left hC']
      apply appendRef_sound prev' prevRefs x' srcEval hPrev
      dsimp [evalRef]; rw [← hl, ← hr]
      cases (evalWireSeq prev' x' il) <;> cases (evalWireSeq prev' x' ir) <;> simp_all [op']
    · have hC' : ¬ ((op (xor false nl) (xor false nr) == op (xor false nl) (xor true nr) &&
          op (xor false nl) (xor false nr) == op (xor true nl) (xor false nr) &&
          op (xor false nl) (xor false nr) == op (xor true nl) (xor true nr)) = true) := by
        simpa [op'] using hC
      rw [ite_eq_right hC']
      by_cases hL : ((op' false false == op' false true) && (op' true false == op' true true)) = true
      · have hL' : ((op (xor false nl) (xor false nr) == op (xor false nl) (xor true nr) &&
            op (xor true nl) (xor false nr) == op (xor true nl) (xor true nr)) = true) := by
          simpa [op'] using hL
        rw [ite_eq_left hL']
        apply appendRef_sound prev' prevRefs x' srcEval hPrev
        dsimp [evalRef]; rw [← hl, ← hr]
        cases (evalWireSeq prev' x' il) <;> cases (evalWireSeq prev' x' ir) <;>
          (try simp_all [op']) <;>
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
            (try simp_all [op']) <;>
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

theorem stepRewrite_sound {n' m s' : ℕ} (prev' : B2WireSeq n' s') (prevRefs : Fin m → WireRef n' s')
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

theorem rewriteSeq_sound {n n' : ℕ} (initMap : Fin n → VarSubst n')
    (x : Fin n → Bool) (x' : Fin n' → Bool)
    (hInit : ∀ i : Fin n, evalSubst x' (initMap i) = x i) :
    ∀ {s : ℕ} (seq : B2WireSeq n s) (w : Fin (n + s)),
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

theorem stepRewrite_size_le {n' m s' : ℕ} (prev' : B2WireSeq n' s')
    (prevRefs : Fin m → WireRef n' s') (op : Bool → Bool → Bool) (wl wr : WireRef n' s') :
    (stepRewrite prev' prevRefs op wl wr).size ≤ s' + 1 := by
  cases wl <;> cases wr
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  · dsimp [stepRewrite, stepWireWire]
    repeat (first | split | exact Nat.le_succ _ | exact Nat.le_refl _)

theorem stepRewrite_const_left_zero {n' m s' : ℕ} (prev' : B2WireSeq n' s')
    (prevRefs : Fin m → WireRef n' s') (op : Bool → Bool → Bool) (b : Bool) (wr : WireRef n' s') :
    (stepRewrite prev' prevRefs op (.const b) wr).size = s' := by
  cases wr <;> rfl

theorem stepRewrite_const_right_zero {n' m s' : ℕ} (prev' : B2WireSeq n' s')
    (prevRefs : Fin m → WireRef n' s') (op : Bool → Bool → Bool) (wl : WireRef n' s') (b : Bool) :
    (stepRewrite prev' prevRefs op wl (.const b)).size = s' := by
  cases wl <;> rfl

theorem rewriteSeq_size_le {n n' : ℕ} (initMap : Fin n → VarSubst n') :
    ∀ {s : ℕ} (seq : B2WireSeq n s), (rewriteSeq initMap seq).size ≤ s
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

/-! ## Explicit Boolean Threshold-2 Function `T2 n` and Index Operations -/

/-- Explicit NP/P Boolean threshold-2 function: true iff at least two input coordinates are `true`. -/
def T2 (n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (∃ i j : Fin n, i ≠ j ∧ x i = true ∧ x j = true)

theorem T2_not_const {n : ℕ} (hn : 2 ≤ n) (b : Bool) :
    ¬ (∀ x : Fin n → Bool, T2 n x = b) := by
  intro h
  have h0 := h (fun _ => false)
  have h1 := h (fun _ => true)
  have ht0 : T2 n (fun _ => false) = false := by simp [T2]
  have ht1 : T2 n (fun _ => true) = true := by
    refine decide_eq_true ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, rfl, rfl⟩
    intro heq
    have hv : (0 : ℕ) = 1 := congrArg Fin.val heq
    omega
  rw [ht0] at h0
  rw [ht1] at h1
  subst h0
  exact Bool.false_ne_true h1.symm

theorem T2_not_literal {n : ℕ} (_hn : 2 ≤ n) (k : Fin n) (neg : Bool) :
    ¬ (∀ x : Fin n → Bool, T2 n x = xor (x k) neg) := by
  intro h
  have h0 := h (fun _ => false)
  have ht0 : T2 n (fun _ => false) = false := by simp [T2]
  rw [ht0, Bool.false_xor] at h0
  have hneg : neg = false := h0.symm
  subst hneg
  have h1 := h (fun i => decide (i = k))
  have ht1 : T2 n (fun i => decide (i = k)) = false := by
    refine decide_eq_false ?_
    rintro ⟨i, j, hij, hi, hj⟩
    simp only [decide_eq_true_eq] at hi hj
    exact hij (hi.trans hj.symm)
  simp only [decide_true, Bool.xor_false] at h1
  rw [ht1] at h1
  exact Bool.false_ne_true h1

/-- Construct a real `B2Circuit m s` computing `T2 m` from any `WireRef m s` evaluating to `T2 m`. -/
theorem exists_circuit_of_evalRef {m s : ℕ} (hm : 2 ≤ m) (seq : B2WireSeq m s) (ref : WireRef m s)
    (heval : ∀ x : Fin m → Bool, evalRef x seq ref = T2 m x) :
    ∃ C : B2Circuit m s, C.eval = T2 m := by
  cases ref with
  | const b =>
    exact False.elim (T2_not_const hm b (fun x => (heval x).symm))
  | wire idx neg =>
    by_cases hlt : idx.val < m
    · exfalso
      apply T2_not_literal hm ⟨idx.val, hlt⟩ neg
      intro x
      rw [← heval x, evalRef, evalWireSeq_input seq x idx hlt]
    · have hge : m ≤ idx.val := by omega
      have hks : idx.val - m < s := by omega
      let k : Fin s := ⟨idx.val - m, hks⟩
      cases neg with
      | false =>
        refine ⟨⟨seq, idx⟩, funext fun x => ?_⟩
        dsimp [B2Circuit.eval]
        rw [← heval x, evalRef, Bool.xor_false]
      | true =>
        refine ⟨⟨flipGateAt k seq, idx⟩, funext fun x => ?_⟩
        dsimp [B2Circuit.eval]
        rw [evalWireSeq_flipGateAt]
        have heq : (idx.val == m + k.val) = true := beq_iff_eq.mpr (by dsimp [k]; omega)
        simp only [heq, ↓reduceIte]
        rw [← heval x, evalRef, Bool.xor_true]

def removeIdx {n : ℕ} (v i : Fin (n + 1)) (h : i ≠ v) : Fin n :=
  if hlt : i.val < v.val then
    ⟨i.val, by omega⟩
  else
    ⟨i.val - 1, by
      have hv := v.isLt
      have hi := i.isLt
      have hne : i.val ≠ v.val := fun heq => h (Fin.ext heq)
      omega⟩

def insertIdx {n : ℕ} (v : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.val < v.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

theorem removeIdx_injective {n : ℕ} (v a b : Fin (n + 1)) (ha : a ≠ v) (hb : b ≠ v)
    (h : removeIdx v a ha = removeIdx v b hb) : a = b := by
  have haLt := a.isLt
  have hbLt := b.isLt
  have hvLt := v.isLt
  have hav : a.val ≠ v.val := fun heq => ha (Fin.ext heq)
  have hbv : b.val ≠ v.val := fun heq => hb (Fin.ext heq)
  dsimp [removeIdx] at h
  by_cases ha' : a.val < v.val <;> by_cases hb' : b.val < v.val <;>
    simp only [ha', hb', ↓reduceDIte, Fin.mk.injEq] at h <;> exact Fin.ext (by omega)

theorem insertIdx_ne {n : ℕ} (v : Fin (n + 1)) (j : Fin n) : insertIdx v j ≠ v := by
  have hvLt := v.isLt
  have hjLt := j.isLt
  dsimp [insertIdx]
  by_cases hlt : j.val < v.val <;>
    simp only [hlt, ↓reduceIte] <;> intro h <;> have hval := congrArg Fin.val h <;> dsimp only at hval <;> omega

theorem insertIdx_injective {n : ℕ} (v : Fin (n + 1)) {i j : Fin n}
    (h : insertIdx v i = insertIdx v j) : i = j := by
  have hvLt := v.isLt
  have hiLt := i.isLt
  have hjLt := j.isLt
  dsimp [insertIdx] at h
  by_cases hi' : i.val < v.val <;> by_cases hj' : j.val < v.val <;>
    simp only [hi', hj', ↓reduceIte, Fin.mk.injEq] at h <;> exact Fin.ext (by omega)

theorem removeIdx_insertIdx {n : ℕ} (v : Fin (n + 1)) (j : Fin n)
    (hne : insertIdx v j ≠ v) : removeIdx v (insertIdx v j) hne = j := by
  have hvLt := v.isLt
  have hjLt := j.isLt
  unfold removeIdx
  by_cases hlt : j.val < v.val
  · have hval : (insertIdx v j).val = j.val := by simp [insertIdx, hlt]
    have h1 : (insertIdx v j).val < v.val := by omega
    simp only [h1, ↓reduceDIte]
    exact Fin.ext hval
  · have hval : (insertIdx v j).val = j.val + 1 := by simp [insertIdx, hlt]
    have h2 : ¬ ((insertIdx v j).val < v.val) := by omega
    simp only [h2, ↓reduceDIte]
    exact Fin.ext (by dsimp only; rw [hval]; omega)

def substConstMap {n : ℕ} (v : Fin (n + 1)) (val : Bool) (i : Fin (n + 1)) : VarSubst n :=
  if h : i = v then .const val else .var (removeIdx v i h) false

def insertBool {n : ℕ} (v : Fin (n + 1)) (val : Bool) (x' : Fin n → Bool) (i : Fin (n + 1)) : Bool :=
  if h : i = v then val else x' (removeIdx v i h)

theorem evalSubst_substConstMap {n : ℕ} (v : Fin (n + 1)) (val : Bool) (x' : Fin n → Bool)
    (i : Fin (n + 1)) :
    evalSubst x' (substConstMap v val i) = insertBool v val x' i := by
  dsimp [substConstMap, insertBool]
  by_cases hi : i = v <;> simp [hi, evalSubst]

theorem insertBool_insertIdx {n : ℕ} (v : Fin (n + 1)) (val : Bool) (x' : Fin n → Bool)
    (j : Fin n) :
    insertBool v val x' (insertIdx v j) = x' j := by
  dsimp [insertBool]
  have hne := insertIdx_ne v j
  simp only [hne, ↓reduceDIte]
  rw [removeIdx_insertIdx]

theorem insertBool_false_ne_of_true {n : ℕ} (v : Fin (n + 1)) (x' : Fin n → Bool)
    {i : Fin (n + 1)} (h : insertBool v false x' i = true) : i ≠ v := by
  intro heq
  subst heq
  simp [insertBool] at h

theorem T2_insertBool_false {m : ℕ} (v : Fin (m + 1)) (x' : Fin m → Bool) :
    T2 (m + 1) (insertBool v false x') = T2 m x' := by
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    have hiv := insertBool_false_ne_of_true v x' hi
    have hjv := insertBool_false_ne_of_true v x' hj
    refine ⟨removeIdx v i hiv, removeIdx v j hjv, ?_, ?_, ?_⟩
    · intro heq
      exact hij (removeIdx_injective v i j hiv hjv heq)
    · simpa [insertBool, hiv] using hi
    · simpa [insertBool, hjv] using hj
  · rintro ⟨a, b, hab, ha, hb⟩
    refine ⟨insertIdx v a, insertIdx v b, ?_, ?_, ?_⟩
    · intro heq
      exact hab (insertIdx_injective v heq)
    · rw [insertBool_insertIdx]; exact ha
    · rw [insertBool_insertIdx]; exact hb

/-! ## Gate-0 Fan-In / Uncompressed Normal Form / Schnorr Information Bottleneck -/

/-- Access the bottom gate (`gate 0`) of a nonempty sequence `B2WireSeq n (s + 1)`. -/
def gateZero {n : ℕ} : ∀ {s : ℕ}, B2WireSeq n (s + 1) → B2Gate n
  | 0, .cons (.nil _) g => g
  | _ + 1, .cons prev _ => gateZero prev

/-- Predicate asserting neither wire `u` nor `v` is read by any gate strictly above gate 0. -/
def wiresNotInAfterZero {n : ℕ} (u v : Fin n) : ∀ {s : ℕ}, B2WireSeq n s → Prop
  | 0, .nil _ => True
  | 1, .cons (.nil _) _ => True
  | _ + 2, .cons prev g =>
    wiresNotInAfterZero u v prev ∧
      g.left.val ≠ u.val ∧ g.right.val ≠ u.val ∧ g.left.val ≠ v.val ∧ g.right.val ≠ v.val

/-- Number of gates reading primary input wire `target : Fin n` on at least one pin. -/
def constUses {n : ℕ} (target : Fin n) : ∀ {s : ℕ}, B2WireSeq n s → ℕ
  | 0, .nil _ => 0
  | _ + 1, .cons prev g =>
    constUses target prev + (if g.left.val = target.val ∨ g.right.val = target.val then 1 else 0)

theorem one_le_constUses_gateZero {n : ℕ} :
    ∀ {s : ℕ} (seq : B2WireSeq n (s + 1)),
      1 ≤ constUses (gateZero seq).left seq ∧ 1 ≤ constUses (gateZero seq).right seq
  | 0, .cons (.nil _) g => by
    simp [gateZero, constUses]
  | s + 1, .cons prev g => by
    have ih := one_le_constUses_gateZero prev
    simp only [gateZero, constUses]
    omega

theorem constUses_ge_two_of_neg_wiresNotInAfterZero {n : ℕ} :
    ∀ {s : ℕ} (seq : B2WireSeq n (s + 1)),
      ¬ wiresNotInAfterZero (gateZero seq).left (gateZero seq).right seq →
      2 ≤ constUses (gateZero seq).left seq ∨ 2 ≤ constUses (gateZero seq).right seq
  | 0, .cons (.nil _) g, h => by
    exact False.elim (h trivial)
  | s' + 1, .cons prev g, h => by
    simp only [gateZero] at h ⊢
    by_cases hp : wiresNotInAfterZero (gateZero prev).left (gateZero prev).right prev
    · simp only [wiresNotInAfterZero] at h
      have hone := one_le_constUses_gateZero prev
      have hpin : g.left.val = (gateZero prev).left.val ∨ g.right.val = (gateZero prev).left.val ∨
          g.left.val = (gateZero prev).right.val ∨ g.right.val = (gateZero prev).right.val := by
        by_cases h1 : g.left.val = (gateZero prev).left.val
        · exact Or.inl h1
        · by_cases h2 : g.right.val = (gateZero prev).left.val
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : g.left.val = (gateZero prev).right.val
            · exact Or.inr (Or.inr (Or.inl h3))
            · by_cases h4 : g.right.val = (gateZero prev).right.val
              · exact Or.inr (Or.inr (Or.inr h4))
              · exact False.elim (h ⟨hp, h1, h2, h3, h4⟩)
      rcases hpin with hl1 | hr1 | hl2 | hr2
      · left
        have hcond : g.left.val = (gateZero prev).left.val ∨ g.right.val = (gateZero prev).left.val := Or.inl hl1
        simp only [constUses, ite_eq_left hcond]
        omega
      · left
        have hcond : g.left.val = (gateZero prev).left.val ∨ g.right.val = (gateZero prev).left.val := Or.inr hr1
        simp only [constUses, ite_eq_left hcond]
        omega
      · right
        have hcond : g.left.val = (gateZero prev).right.val ∨ g.right.val = (gateZero prev).right.val := Or.inl hl2
        simp only [constUses, ite_eq_left hcond]
        omega
      · right
        have hcond : g.left.val = (gateZero prev).right.val ∨ g.right.val = (gateZero prev).right.val := Or.inr hr2
        simp only [constUses, ite_eq_left hcond]
        omega
    · have ih := constUses_ge_two_of_neg_wiresNotInAfterZero prev hp
      simp only [constUses]
      rcases ih with ihL | ihR
      · left; omega
      · right; omega

theorem stepWireWire_preserves_constRef {n' m s' : ℕ} (prev' : B2WireSeq n' s')
    (prevRefs : Fin m → WireRef n' s') (op : Bool → Bool → Bool)
    (il : Fin (n' + s')) (nl : Bool) (ir : Fin (n' + s')) (nr : Bool)
    (w : Fin m) (val : Bool) (hw : prevRefs w = .const val) :
    (stepWireWire prev' prevRefs op il nl ir nr).refs ⟨w.val, by omega⟩ = .const val := by
  dsimp [stepWireWire]
  by_cases hij : il = ir
  · rw [ite_eq_left hij]; simp [appendRef, w.isLt, hw]
  · rw [ite_eq_right hij]
    let op' : Bool → Bool → Bool := fun a b => op (xor a nl) (xor b nr)
    by_cases hC : ((op' false false == op' false true) && (op' false false == op' true false) && (op' false false == op' true true)) = true
    · have hC' : ((op (xor false nl) (xor false nr) == op (xor false nl) (xor true nr) &&
          op (xor false nl) (xor false nr) == op (xor true nl) (xor false nr) &&
          op (xor false nl) (xor false nr) == op (xor true nl) (xor true nr)) = true) := by
        simpa [op'] using hC
      rw [ite_eq_left hC']; simp [appendRef, w.isLt, hw]
    · have hC' : ¬ ((op (xor false nl) (xor false nr) == op (xor false nl) (xor true nr) &&
          op (xor false nl) (xor false nr) == op (xor true nl) (xor false nr) &&
          op (xor false nl) (xor false nr) == op (xor true nl) (xor true nr)) = true) := by
        simpa [op'] using hC
      rw [ite_eq_right hC']
      by_cases hL : ((op' false false == op' false true) && (op' true false == op' true true)) = true
      · have hL' : ((op (xor false nl) (xor false nr) == op (xor false nl) (xor true nr) &&
            op (xor true nl) (xor false nr) == op (xor true nl) (xor true nr)) = true) := by
          simpa [op'] using hL
        rw [ite_eq_left hL']; simp [appendRef, w.isLt, hw]
      · have hL' : ¬ ((op (xor false nl) (xor false nr) == op (xor false nl) (xor true nr) &&
            op (xor true nl) (xor false nr) == op (xor true nl) (xor true nr)) = true) := by
          simpa [op'] using hL
        rw [ite_eq_right hL']
        by_cases hR : ((op' false false == op' true false) && (op' false true == op' true true)) = true
        · have hR' : ((op (xor false nl) (xor false nr) == op (xor true nl) (xor false nr) &&
              op (xor false nl) (xor true nr) == op (xor true nl) (xor true nr)) = true) := by
            simpa [op'] using hR
          rw [ite_eq_left hR']; simp [appendRef, w.isLt, hw]
        · have hR' : ¬ ((op (xor false nl) (xor false nr) == op (xor true nl) (xor false nr) &&
              op (xor false nl) (xor true nr) == op (xor true nl) (xor true nr)) = true) := by
            simpa [op'] using hR
          rw [ite_eq_right hR']
          simp [w.isLt, WireRef.lift, hw]

theorem stepRewrite_preserves_constRef {n' m s' : ℕ} (prev' : B2WireSeq n' s')
    (prevRefs : Fin m → WireRef n' s') (op : Bool → Bool → Bool) (wl wr : WireRef n' s')
    (w : Fin m) (val : Bool) (hw : prevRefs w = .const val) :
    (stepRewrite prev' prevRefs op wl wr).refs ⟨w.val, by omega⟩ = .const val := by
  cases wl <;> cases wr
  · simp [stepRewrite, appendRef, hw]
  · simp [stepRewrite, appendRef, hw]
  · simp [stepRewrite, appendRef, hw]
  · exact stepWireWire_preserves_constRef prev' prevRefs op _ _ _ _ w val hw

theorem rewriteSeq_constRef_preserved {n n' : ℕ} (target : Fin n) (val : Bool)
    (initMap : Fin n → VarSubst n') (hTarget : initMap target = .const val) :
    ∀ {s : ℕ} (seq : B2WireSeq n s),
      (rewriteSeq initMap seq).refs ⟨target.val, by omega⟩ = .const val
  | 0, .nil _ => by
    dsimp [rewriteSeq]
    rw [hTarget]
    rfl
  | s + 1, .cons prev g => by
    rw [rewriteSeq_cons]
    exact stepRewrite_preserves_constRef
      (rewriteSeq initMap prev).seq
      (rewriteSeq initMap prev).refs
      g.op
      ((rewriteSeq initMap prev).refs g.left)
      ((rewriteSeq initMap prev).refs g.right)
      ⟨target.val, by omega⟩
      val
      (rewriteSeq_constRef_preserved target val initMap hTarget prev)

theorem rewriteSeq_size_add_constUses_le {n n' : ℕ} (target : Fin n) (val : Bool)
    (initMap : Fin n → VarSubst n') (hTarget : initMap target = .const val) :
    ∀ {s : ℕ} (seq : B2WireSeq n s),
      (rewriteSeq initMap seq).size + constUses target seq ≤ s
  | 0, .nil _ => by simp [rewriteSeq, constUses]
  | s + 1, .cons prev g => by
    have ih := rewriteSeq_size_add_constUses_le target val initMap hTarget prev
    have hRef := rewriteSeq_constRef_preserved target val initMap hTarget prev
    rw [rewriteSeq_cons]
    dsimp only
    by_cases hUse : g.left.val = target.val ∨ g.right.val = target.val
    · simp only [constUses, ite_eq_left hUse]
      rcases hUse with hl | hr
      · have hgl : g.left = ⟨target.val, by omega⟩ := Fin.ext hl
        rw [hgl, hRef, stepRewrite_const_left_zero]
        omega
      · have hgr : g.right = ⟨target.val, by omega⟩ := Fin.ext hr
        rw [hgr, hRef, stepRewrite_const_right_zero]
        omega
    · simp only [constUses, ite_eq_right hUse]
      have hStep := stepRewrite_size_le
        (rewriteSeq initMap prev).seq
        (rewriteSeq initMap prev).refs
        g.op
        ((rewriteSeq initMap prev).refs g.left)
        ((rewriteSeq initMap prev).refs g.right)
      omega

/-- Identity variable substitution map used for algebraic dead-gate elimination. -/
def idSubstMap (n : ℕ) : Fin n → VarSubst n := fun i => .var i false

theorem stepWireWire_full_size_ne {n' m s' : ℕ} (prev' : B2WireSeq n' s')
    (prevRefs : Fin m → WireRef n' s') (op : Bool → Bool → Bool)
    (il : Fin (n' + s')) (nl : Bool) (ir : Fin (n' + s')) (nr : Bool)
    (hsz : (stepWireWire prev' prevRefs op il nl ir nr).size = s' + 1) :
    il ≠ ir := by
  intro heq
  subst heq
  simp [stepWireWire, appendRef] at hsz

def isPlainWire {n' s' : ℕ} (k : ℕ) : WireRef n' s' → Prop
  | .wire idx false => idx.val = k
  | _ => False

theorem isPlainWire_lift {n' s' k : ℕ} {r : WireRef n' s'} (h : isPlainWire k r) :
    isPlainWire k r.lift := by
  cases r with
  | const _ => exact h
  | wire idx neg =>
    cases neg with
    | false => exact h
    | true => exact h

theorem rewriteSeq_id_uncompressed_refs {n : ℕ} :
    ∀ {s : ℕ} (seq : B2WireSeq n s),
      (rewriteSeq (idSubstMap n) seq).size = s →
      ∀ w : Fin (n + s), isPlainWire w.val ((rewriteSeq (idSubstMap n) seq).refs w)
  | 0, .nil _, _, w => rfl
  | s + 1, .cons prev g, hsz, w => by
    rw [rewriteSeq_cons] at hsz ⊢
    dsimp only at hsz ⊢
    have hStep := stepRewrite_size_le
      (rewriteSeq (idSubstMap n) prev).seq
      (rewriteSeq (idSubstMap n) prev).refs
      g.op
      ((rewriteSeq (idSubstMap n) prev).refs g.left)
      ((rewriteSeq (idSubstMap n) prev).refs g.right)
    have hPrevLe := rewriteSeq_size_le (idSubstMap n) prev
    have hPrevEq : (rewriteSeq (idSubstMap n) prev).size = s := by omega
    have ih := rewriteSeq_id_uncompressed_refs prev hPrevEq
    have hLplain := ih g.left
    have hRplain := ih g.right
    cases hEqL : (rewriteSeq (idSubstMap n) prev).refs g.left with
    | const _ => rw [hEqL] at hLplain; exact False.elim hLplain
    | wire il nl =>
      cases nl with
      | true => rw [hEqL] at hLplain; exact False.elim hLplain
      | false =>
        rw [hEqL] at hLplain
        cases hEqR : (rewriteSeq (idSubstMap n) prev).refs g.right with
        | const _ => rw [hEqR] at hRplain; exact False.elim hRplain
        | wire ir nr =>
          cases nr with
          | true => rw [hEqR] at hRplain; exact False.elim hRplain
          | false =>
            rw [hEqR] at hRplain
            rw [hEqL, hEqR] at hsz
            dsimp [stepRewrite, stepWireWire] at hsz ⊢
            by_cases hij : il = ir
            · rw [ite_eq_left hij] at hsz
              dsimp [appendRef] at hsz
              omega
            · rw [ite_eq_right hij] at hsz ⊢
              split at hsz
              · dsimp [appendRef] at hsz; omega
              · rename_i hC
                split at hsz
                · dsimp [appendRef] at hsz; omega
                · rename_i hL
                  split at hsz
                  · dsimp [appendRef] at hsz; omega
                  · rename_i hR
                    rw [ite_eq_right hC, ite_eq_right hL, ite_eq_right hR]
                    dsimp only
                    by_cases hw : w.val < n + s
                    · simp only [hw, ↓reduceDIte]
                      exact isPlainWire_lift (ih ⟨w.val, hw⟩)
                    · simp only [hw, ↓reduceDIte]
                      dsimp [isPlainWire]
                      have hwi := w.isLt
                      omega

theorem gateZero_left_ne_right_of_uncompressed {n : ℕ} :
    ∀ {s : ℕ} (seq : B2WireSeq n (s + 1)),
      (rewriteSeq (idSubstMap n) seq).size = s + 1 →
      (gateZero seq).left ≠ (gateZero seq).right
  | 0, .cons (.nil _) g, hsz => by
    rw [rewriteSeq_cons] at hsz
    dsimp only at hsz
    have h0 : (rewriteSeq (idSubstMap n) (.nil n)).refs g.left = .wire g.left false := rfl
    have h1 : (rewriteSeq (idSubstMap n) (.nil n)).refs g.right = .wire g.right false := rfl
    rw [h0, h1] at hsz
    dsimp [stepRewrite, gateZero] at hsz ⊢
    exact stepWireWire_full_size_ne (.nil n) _ g.op g.left false g.right false hsz
  | s' + 1, .cons prev g, hsz => by
    rw [rewriteSeq_cons] at hsz
    dsimp only at hsz
    have hStep := stepRewrite_size_le
      (rewriteSeq (idSubstMap n) prev).seq
      (rewriteSeq (idSubstMap n) prev).refs
      g.op
      ((rewriteSeq (idSubstMap n) prev).refs g.left)
      ((rewriteSeq (idSubstMap n) prev).refs g.right)
    have hPrevLe := rewriteSeq_size_le (idSubstMap n) prev
    have hPrevEq : (rewriteSeq (idSubstMap n) prev).size = s' + 1 := by omega
    exact gateZero_left_ne_right_of_uncompressed prev hPrevEq

theorem evalWireSeq_eq_of_wiresNotInAfterZero {n : ℕ} :
    ∀ {s : ℕ} (seq : B2WireSeq n (s + 1)) (x1 x2 : Fin n → Bool),
      wiresNotInAfterZero (gateZero seq).left (gateZero seq).right seq →
      (∀ i : Fin n, i ≠ (gateZero seq).left → i ≠ (gateZero seq).right → x1 i = x2 i) →
      (gateZero seq).op (x1 (gateZero seq).left) (x1 (gateZero seq).right) =
        (gateZero seq).op (x2 (gateZero seq).left) (x2 (gateZero seq).right) →
      ∀ w : Fin (n + (s + 1)),
        w.val ≠ (gateZero seq).left.val → w.val ≠ (gateZero seq).right.val →
        evalWireSeq seq x1 w = evalWireSeq seq x2 w
  | 0, .cons (.nil _) g, x1, x2, _, hAgree, hGate0, w, hwu, hwv => by
    dsimp [gateZero] at hAgree hGate0 hwu hwv
    by_cases hw : w.val < n + 0
    · simp only [evalWireSeq, hw, ↓reduceDIte]
      apply hAgree
      · intro heq; exact hwu (congrArg Fin.val heq)
      · intro heq; exact hwv (congrArg Fin.val heq)
    · simp only [evalWireSeq, hw, ↓reduceDIte]
      exact hGate0
  | s' + 1, .cons prev g, x1, x2, hNot, hAgree, hGate0, w, hwu, hwv => by
    dsimp [gateZero] at hNot hAgree hGate0 hwu hwv
    rcases hNot with ⟨hNotPrev, hlu, hru, hlv, hrv⟩
    have ih := evalWireSeq_eq_of_wiresNotInAfterZero prev x1 x2 hNotPrev hAgree hGate0
    by_cases hw : w.val < n + (s' + 1)
    · simp only [evalWireSeq, hw, ↓reduceDIte]
      exact ih ⟨w.val, hw⟩ hwu hwv
    · simp only [evalWireSeq, hw, ↓reduceDIte]
      rw [ih g.left hlu hlv, ih g.right hru hrv]

theorem exists_third_index {m : ℕ} (hm : 2 ≤ m) (u v : Fin (m + 1)) :
    ∃ p : Fin (m + 1), p ≠ u ∧ p ≠ v := by
  let i0 : Fin (m + 1) := ⟨0, by omega⟩
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  let i2 : Fin (m + 1) := ⟨2, by omega⟩
  by_cases h0 : i0 ≠ u ∧ i0 ≠ v
  · exact ⟨i0, h0⟩
  · by_cases h1 : i1 ≠ u ∧ i1 ≠ v
    · exact ⟨i1, h1⟩
    · refine ⟨i2, ?_, ?_⟩ <;> intro heq <;>
        rcases u with ⟨uv, hu⟩ <;> rcases v with ⟨vv, hv⟩ <;>
        simp only [i0, i1, i2, ne_eq, Fin.mk.injEq, not_and, Classical.not_not] at h0 h1 heq <;> omega

theorem bool_triad_collision (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> simp

theorem pigeonhole_wiresInAfterZero {m s0 : ℕ} (hm : 2 ≤ m)
    (C : B2Circuit (m + 1) (s0 + 1)) (heval : C.eval = T2 (m + 1))
    (huv : (gateZero C.seq).left ≠ (gateZero C.seq).right) :
    ¬ wiresNotInAfterZero (gateZero C.seq).left (gateZero C.seq).right C.seq := by
  intro hNot
  let u := (gateZero C.seq).left
  let v := (gateZero C.seq).right
  have hOutNeU : C.out.val ≠ u.val := by
    intro hEq
    apply T2_not_literal (by omega : 2 ≤ m + 1) u false
    intro x
    have hce := congrFun heval x
    dsimp [B2Circuit.eval] at hce
    have hUlt : C.out.val < m + 1 := by rw [hEq]; exact u.isLt
    have hFin : (⟨C.out.val, hUlt⟩ : Fin (m + 1)) = u := Fin.ext hEq
    rw [← hce, evalWireSeq_input C.seq x C.out hUlt, hFin, Bool.xor_false]
  have hOutNeV : C.out.val ≠ v.val := by
    intro hEq
    apply T2_not_literal (by omega : 2 ≤ m + 1) v false
    intro x
    have hce := congrFun heval x
    dsimp [B2Circuit.eval] at hce
    have hVlt : C.out.val < m + 1 := by rw [hEq]; exact v.isLt
    have hFin : (⟨C.out.val, hVlt⟩ : Fin (m + 1)) = v := Fin.ext hEq
    rw [← hce, evalWireSeq_input C.seq x C.out hVlt, hFin, Bool.xor_false]
  rcases exists_third_index hm u v with ⟨p, hpu, hpv⟩
  let g0 := gateZero C.seq
  have huv' : u ≠ v := huv
  let mkX (a b : Bool) (rest : Fin (m + 1) → Bool) (i : Fin (m + 1)) : Bool :=
    if i = u then a else if i = v then b else rest i
  let rZero : Fin (m + 1) → Bool := fun _ => false
  let rOneP : Fin (m + 1) → Bool := fun i => decide (i = p)
  have hmkU (a b : Bool) (rest : Fin (m + 1) → Bool) : mkX a b rest u = a := by
    simp [mkX]
  have hmkV (a b : Bool) (rest : Fin (m + 1) → Bool) : mkX a b rest v = b := by
    simp [mkX, huv'.symm]
  have hmkRest (a b : Bool) (rest : Fin (m + 1) → Bool) {i : Fin (m + 1)} (hiu : i ≠ u) (hiv : i ≠ v) :
      mkX a b rest i = rest i := by
    simp [mkX, hiu, hiv]
  have hSameEval : ∀ (a1 b1 a2 b2 : Bool) (rest : Fin (m + 1) → Bool),
      g0.op a1 b1 = g0.op a2 b2 →
      T2 (m + 1) (mkX a1 b1 rest) = T2 (m + 1) (mkX a2 b2 rest) := by
    intro a1 b1 a2 b2 rest hOp
    have hc1 := congrFun heval (mkX a1 b1 rest)
    have hc2 := congrFun heval (mkX a2 b2 rest)
    rw [← hc1, ← hc2]
    dsimp [B2Circuit.eval]
    apply evalWireSeq_eq_of_wiresNotInAfterZero C.seq (mkX a1 b1 rest) (mkX a2 b2 rest) hNot
    · intro i hiu hiv
      rw [hmkRest _ _ _ hiu hiv, hmkRest _ _ _ hiu hiv]
    · rw [hmkU, hmkV, hmkU, hmkV]
      exact hOp
    · exact hOutNeU
    · exact hOutNeV
  have hTriad := bool_triad_collision (g0.op false false) (g0.op false true) (g0.op true true)
  rcases hTriad with h00_01 | h00_11 | h01_11
  · have hEq := hSameEval false false false true rOneP h00_01
    have hF : T2 (m + 1) (mkX false false rOneP) = false := by
      refine decide_eq_false ?_
      rintro ⟨i, j, hij, hi, hj⟩
      have hi' : i = p := by
        by_cases hiu : i = u
        · simp [mkX, hiu] at hi
        · by_cases hiv : i = v
          · simp [mkX, hiv] at hi
          · simp [mkX, hiu, hiv, rOneP] at hi; exact hi
      have hj' : j = p := by
        by_cases hju : j = u
        · simp [mkX, hju] at hj
        · by_cases hjv : j = v
          · simp [mkX, hjv] at hj
          · simp [mkX, hju, hjv, rOneP] at hj; exact hj
      exact hij (hi'.trans hj'.symm)
    have hT : T2 (m + 1) (mkX false true rOneP) = true := by
      refine decide_eq_true ⟨v, p, hpv.symm, ?_, ?_⟩
      · exact hmkV false true rOneP
      · rw [hmkRest false true rOneP hpu hpv]; simp [rOneP]
    rw [hF, hT] at hEq
    exact Bool.false_ne_true hEq
  · have hEq := hSameEval false false true true rZero h00_11
    have hF : T2 (m + 1) (mkX false false rZero) = false := by
      refine decide_eq_false ?_
      rintro ⟨i, j, _, hi, _⟩
      simp only [mkX, rZero] at hi
      by_cases hiu : i = u <;> by_cases hiv : i = v <;> simp [hiu, hiv] at hi
    have hT : T2 (m + 1) (mkX true true rZero) = true := by
      refine decide_eq_true ⟨u, v, huv, hmkU _ _ _, hmkV _ _ _⟩
    rw [hF, hT] at hEq
    exact Bool.false_ne_true hEq
  · have hEq := hSameEval false true true true rZero h01_11
    have hF : T2 (m + 1) (mkX false true rZero) = false := by
      refine decide_eq_false ?_
      rintro ⟨i, j, hij, hi, hj⟩
      have hi' : i = v := by
        by_cases hiu : i = u
        · simp [mkX, hiu] at hi
        · by_cases hiv : i = v
          · exact hiv
          · simp [mkX, hiv, rZero] at hi
      have hj' : j = v := by
        by_cases hju : j = u
        · simp [mkX, hju] at hj
        · by_cases hjv : j = v
          · exact hjv
          · simp [mkX, hjv, rZero] at hj
      exact hij (hi'.trans hj'.symm)
    have hT : T2 (m + 1) (mkX true true rZero) = true := by
      refine decide_eq_true ⟨u, v, huv, hmkU _ _ _, hmkV _ _ _⟩
    rw [hF, hT] at hEq
    exact Bool.false_ne_true hEq

/-! ## Unconditional Schnorr `2n - 3` Circuit Lower Bound Theorem -/

theorem schnorr_base_n2 (s : ℕ) (C : B2Circuit 2 s) (heval : C.eval = T2 2) :
    1 ≤ s := by
  cases s with
  | zero =>
    exfalso
    rcases zero_gate_eval_is_input C with ⟨i, hi⟩
    apply T2_not_literal (Nat.le_refl 2) i false
    intro x
    have hce := congrFun heval x
    rw [← hce, hi x, Bool.xor_false]
  | succ s0 =>
    omega

/--
**Schnorr's Unconditional Gate-Elimination Lower Bound (`2n - 3 ≤ s` for `2 ≤ n`).**

Any complete-basis `B_2` DAG circuit (`Bool → Bool → Bool`) computing `T2 n` over `n ≥ 2` inputs
requires at least `2n - 3` gates, proved unconditionally by double strong induction on `(n, s)`
with zero unproved axioms, zero `sorry`, and zero `native_decide`.
-/
theorem schnorr_t2_b2_lower_bound :
    ∀ (n s : ℕ), 2 ≤ n → ∀ (C : B2Circuit n s), C.eval = T2 n → 2 * n - 3 ≤ s := by
  intro n
  refine Nat.strongRecOn n (fun n ihN => ?_)
  intro s
  refine Nat.strongRecOn s (fun s ihS => ?_)
  intro hn C heval
  by_cases hn2 : n = 2
  · subst hn2
    have hs1 := schnorr_base_n2 s C heval
    omega
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    have hm : 2 ≤ m := by omega
    let resId := rewriteSeq (idSubstMap (m + 1)) C.seq
    have hSizeLe : resId.size ≤ s := rewriteSeq_size_le (idSubstMap (m + 1)) C.seq
    by_cases hDrop : resId.size < s
    · have hRefEval : ∀ x : Fin (m + 1) → Bool,
          evalRef x resId.seq (resId.refs C.out) = T2 (m + 1) x := by
        intro x
        have hSnd := rewriteSeq_sound (idSubstMap (m + 1)) x x
          (fun i => by simp [idSubstMap, evalSubst]) C.seq C.out
        rw [hSnd]
        exact congrFun heval x
      rcases exists_circuit_of_evalRef (by omega : 2 ≤ m + 1) resId.seq (resId.refs C.out) hRefEval
        with ⟨C', hC'⟩
      have hSub := ihS resId.size hDrop (by omega) C' hC'
      omega
    · have hFullSize : resId.size = s := by omega
      cases s with
      | zero =>
        exfalso
        rcases zero_gate_eval_is_input C with ⟨i, hi⟩
        apply T2_not_literal (by omega : 2 ≤ m + 1) i false
        intro x
        rw [← congrFun heval x, hi x, Bool.xor_false]
      | succ s0 =>
        have huv : (gateZero C.seq).left ≠ (gateZero C.seq).right :=
          gateZero_left_ne_right_of_uncompressed C.seq hFullSize
        have hNegNot := pigeonhole_wiresInAfterZero hm C heval huv
        have hUses := constUses_ge_two_of_neg_wiresNotInAfterZero C.seq hNegNot
        let pickTarget : { t : Fin (m + 1) // 2 ≤ constUses t C.seq } :=
          if hL : 2 ≤ constUses (gateZero C.seq).left C.seq then
            ⟨(gateZero C.seq).left, hL⟩
          else
            ⟨(gateZero C.seq).right, by omega⟩
        let target := pickTarget.1
        have hTwo : 2 ≤ constUses target C.seq := pickTarget.2
        let map0 := substConstMap target false
        let res0 := rewriteSeq map0 C.seq
        have hDrop2 : res0.size + constUses target C.seq ≤ s0 + 1 :=
          rewriteSeq_size_add_constUses_le target false map0 (by simp [map0, substConstMap]) C.seq
        have hSizeSub : res0.size + 2 ≤ s0 + 1 := by omega
        have hRefEval0 : ∀ x' : Fin m → Bool,
            evalRef x' res0.seq (res0.refs C.out) = T2 m x' := by
          intro x'
          have hSnd := rewriteSeq_sound map0 (insertBool target false x') x'
            (fun i => evalSubst_substConstMap target false x' i) C.seq C.out
          rw [hSnd]
          have hCe := congrFun heval (insertBool target false x')
          change B2Circuit.eval C (insertBool target false x') = T2 (m + 1) (insertBool target false x') at hCe
          dsimp [B2Circuit.eval] at hCe
          rw [hCe, T2_insertBool_false]
        rcases exists_circuit_of_evalRef hm res0.seq (res0.refs C.out) hRefEval0
          with ⟨C', hC'⟩
        have hLower := ihN m (Nat.lt_succ_self m) res0.size hm C' hC'
        omega

#print axioms schnorr_t2_b2_lower_bound

end CoResearcher.TC0CAPP.Schnorr
