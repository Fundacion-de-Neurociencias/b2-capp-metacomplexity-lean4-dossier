import tc0_capp.B2CircuitDAG
import tc0_capp.B2LinearCAPPSpec
import tc0_capp.B2HybridCAPP205Spec

namespace B2Weighted

open CoResearcher.TC0CAPP
open B2CAPP
open B2Hybrid205

/-- Flat wire reference: constant `Bool`, primary variable `Nat`, or gate output `Nat`. -/
inductive WireRef : Type
  | const (b : Bool) : WireRef
  | var (v : Nat) : WireRef
  | gate (g : Nat) : WireRef
  deriving DecidableEq

/-- Flat `B_2` gate with explicit `Nat` gate ID (no dependent `Fin` indices). -/
structure FlatGate where
  gid : Nat
  op : Bool → Bool → Bool
  left : WireRef
  right : WireRef

/-- Flat topological `B_2` DAG over active variable list `vars`. -/
structure FlatDAG where
  vars : List Nat
  gates : List FlatGate
  out : WireRef

def evalWireRef (env : Nat → Bool) (gval : Nat → Bool) : WireRef → Bool
  | .const b => b
  | .var v => env v
  | .gate g => gval g

def evalFlatGates (env : Nat → Bool) : List FlatGate → (Nat → Bool) → (Nat → Bool)
  | [], gval => gval
  | g :: gs, gval =>
    let v := g.op (evalWireRef env gval g.left) (evalWireRef env gval g.right)
    let gval' : Nat → Bool := fun k => if k == g.gid then v else gval k
    evalFlatGates env gs gval'

def evalFlat (F : FlatDAG) (env : Nat → Bool) : Bool :=
  let gval := evalFlatGates env F.gates (fun _ => false)
  evalWireRef env gval F.out

/-- Exact `#SAT` count over `F.vars` (list of distinct active variable IDs). -/
def sumVars (vars : List Nat) (env : Nat → Bool) (f : (Nat → Bool) → Nat) : Nat :=
  match vars with
  | [] => f env
  | v :: vs =>
    sumVars vs (fun k => if k == v then false else env k) f +
    sumVars vs (fun k => if k == v then true else env k) f

def flatSatCount (F : FlatDAG) : Nat :=
  sumVars F.vars (fun _ => false) (fun env => if evalFlat F env then 1 else 0)

def flatAndCount (F : FlatDAG) : Nat :=
  F.gates.foldl (fun acc g => acc + if isAndType g.op then 1 else 0) 0

def flatXorCount (F : FlatDAG) : Nat :=
  F.gates.foldl (fun acc g => acc + if isAndType g.op then 0 else 1) 0

def flatMu (F : FlatDAG) : Nat :=
  measureMu F.vars.length (flatAndCount F) (flatXorCount F)

def substRef (v : Nat) (b : Bool) : WireRef → WireRef
  | .const c => .const c
  | .var u => if u == v then .const b else .var u
  | .gate g => .gate g

def substGate (v : Nat) (b : Bool) (g : FlatGate) : FlatGate :=
  ⟨g.gid, g.op, substRef v b g.left, substRef v b g.right⟩

def substFlatVar (F : FlatDAG) (v : Nat) (b : Bool) : FlatDAG :=
  ⟨F.vars.filter (fun u => u != v), F.gates.map (substGate v b), substRef v b F.out⟩

/-- Convert `Fin (n + k)` wire index in `B2WireSeq` to `WireRef`. -/
def finToWireRef (n : Nat) (w : Nat) : WireRef :=
  if w < n then .var w else .gate (w - n)

def seqToFlatGates {n : Nat} : ∀ {s : Nat}, B2WireSeq n s → List FlatGate
  | 0, .nil _ => []
  | s + 1, .cons prev g =>
    seqToFlatGates prev ++
      [⟨s, g.op, finToWireRef n g.left.val, finToWireRef n g.right.val⟩]

def toFlatDAG {n s : Nat} (C : B2Circuit n s) : FlatDAG :=
  ⟨List.range n, seqToFlatGates C.seq, finToWireRef n C.out.val⟩

/-! ### Semantic Equivalence of `substFlatVar` & `b2WeightedLocalFlatRun` -/

theorem evalWireRef_subst (env : Nat → Bool) (gval : Nat → Bool) (v : Nat) (b : Bool) (r : WireRef) :
    evalWireRef env gval (substRef v b r) =
      evalWireRef (fun k => if k == v then b else env k) gval r := by
  cases r with
  | const c => rfl
  | var u =>
    dsimp [substRef, evalWireRef]
    cases hu : (u == v) <;> simp [evalWireRef]
  | gate g => rfl

theorem evalFlatGates_subst (env : Nat → Bool) (v : Nat) (b : Bool) :
    ∀ (gs : List FlatGate) (gval : Nat → Bool),
      evalFlatGates env (gs.map (substGate v b)) gval =
        evalFlatGates (fun k => if k == v then b else env k) gs gval
  | [], _ => rfl
  | g :: gs, gval => by
    dsimp [List.map, evalFlatGates, substGate]
    rw [evalWireRef_subst, evalWireRef_subst]
    exact evalFlatGates_subst env v b gs _

theorem evalFlat_subst (F : FlatDAG) (env : Nat → Bool) (v : Nat) (b : Bool) :
    evalFlat ⟨F.vars.filter (fun u => u != v), F.gates.map (substGate v b), substRef v b F.out⟩ env =
      evalFlat F (fun k => if k == v then b else env k) := by
  dsimp [evalFlat]
  rw [evalFlatGates_subst, evalWireRef_subst]

/-- Real recursive `CountResult` evaluator over `FlatDAG`: splits on `F.vars` with `substFlatVar`. -/
def b2WeightedLocalFlatAux : Nat → FlatDAG → CountResult
  | 0, F => ⟨flatSatCount F, 1⟩
  | fuel' + 1, F =>
    match F.vars with
    | [] => ⟨if evalFlat F (fun _ => false) then 1 else 0, 1⟩
    | v :: vs =>
      let F0 : FlatDAG := ⟨vs, F.gates.map (substGate v false), substRef v false F.out⟩
      let F1 : FlatDAG := ⟨vs, F.gates.map (substGate v true), substRef v true F.out⟩
      let r0 := b2WeightedLocalFlatAux fuel' F0
      let r1 := b2WeightedLocalFlatAux fuel' F1
      ⟨r0.count + r1.count, r0.leaves + r1.leaves⟩

theorem sumVars_congr (vars : List Nat) (env : Nat → Bool) (f g : (Nat → Bool) → Nat)
    (h : ∀ e, f e = g e) :
    sumVars vars env f = sumVars vars env g := by
  induction vars generalizing env with
  | nil => exact h env
  | cons v vs ih =>
    dsimp [sumVars]
    rw [ih, ih]

theorem sumVars_subst :
    ∀ (vs : List Nat) (v : Nat) (b : Bool) (env : Nat → Bool) (f : (Nat → Bool) → Nat),
      v ∉ vs →
      sumVars vs env (fun e => f (fun k => if k == v then b else e k)) =
        sumVars vs (fun k => if k == v then b else env k) f
  | [], _, _, _, _, _ => rfl
  | u :: us, v, b, env, f, hnot => by
    have huv : u ≠ v := fun h => hnot (h ▸ List.mem_cons_self)
    have hus : v ∉ us := fun h => hnot (List.mem_cons_of_mem _ h)
    dsimp [sumVars]
    have hcomm : ∀ (b' : Bool) (e : Nat → Bool),
        (fun k => if k == v then b else if k == u then b' else e k) =
          (fun k => if k == u then b' else if k == v then b else e k) := by
      intro b' e; funext k
      by_cases hkv : k == v <;> by_cases hku : k == u
      · have h1 : k = v := beq_iff_eq.mp hkv
        have h2 : k = u := beq_iff_eq.mp hku
        exact False.elim (huv (h2.symm.trans h1))
      · simp [hkv, hku]
      · simp [hkv, hku]
      · simp [hkv, hku]
    have ih0 := sumVars_subst us v b (fun k => if k == u then false else env k) f hus
    have ih1 := sumVars_subst us v b (fun k => if k == u then true else env k) f hus
    rw [hcomm false env] at ih0
    rw [hcomm true env] at ih1
    rw [← ih0, ← ih1]

theorem evalFlat_subst_cons (v : Nat) (vs : List Nat) (gs : List FlatGate) (out : WireRef)
    (env : Nat → Bool) (b : Bool) :
    evalFlat ⟨vs, gs.map (substGate v b), substRef v b out⟩ env =
      evalFlat ⟨v :: vs, gs, out⟩ (fun k => if k == v then b else env k) := by
  dsimp [evalFlat]
  rw [evalFlatGates_subst, evalWireRef_subst]

theorem b2WeightedLocalFlatAux_exact :
    ∀ (fuel : Nat) (F : FlatDAG),
      F.vars.length ≤ fuel →
      F.vars.Nodup →
      (b2WeightedLocalFlatAux fuel F).count =
        sumVars F.vars (fun _ => false) (fun env => if evalFlat F env then 1 else 0)
  | 0, F, hfuel, _ => by
    have h0 : F.vars = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [b2WeightedLocalFlatAux, flatSatCount, h0]
  | fuel' + 1, F, hfuel, hnd => by
    rcases F with ⟨vars, gs, out⟩
    cases vars with
    | nil => rfl
    | cons v vs =>
      simp only [b2WeightedLocalFlatAux, sumVars]
      have hv_not : v ∉ vs := (List.nodup_cons.mp hnd).1
      have hvs_nd : vs.Nodup := (List.nodup_cons.mp hnd).2
      have hlen : vs.length ≤ fuel' := by simp at hfuel; omega
      have ih0 := b2WeightedLocalFlatAux_exact fuel' ⟨vs, gs.map (substGate v false), substRef v false out⟩ hlen hvs_nd
      have ih1 := b2WeightedLocalFlatAux_exact fuel' ⟨vs, gs.map (substGate v true), substRef v true out⟩ hlen hvs_nd
      rw [ih0, ih1]
      have hc0 : sumVars vs (fun _ => false)
          (fun env => if evalFlat ⟨vs, gs.map (substGate v false), substRef v false out⟩ env then 1 else 0) =
          sumVars vs (fun k => if k == v then false else false)
          (fun env => if evalFlat ⟨v :: vs, gs, out⟩ env then 1 else 0) := by
        have heq : (fun env => if evalFlat ⟨vs, gs.map (substGate v false), substRef v false out⟩ env then 1 else 0) =
            (fun env => if evalFlat ⟨v :: vs, gs, out⟩ (fun k => if k == v then false else env k) then 1 else 0) := by
          funext env; rw [evalFlat_subst_cons]
        rw [heq]
        exact sumVars_subst vs v false (fun _ => false)
          (fun env => if evalFlat ⟨v :: vs, gs, out⟩ env then 1 else 0) hv_not
      have hc1 : sumVars vs (fun _ => false)
          (fun env => if evalFlat ⟨vs, gs.map (substGate v true), substRef v true out⟩ env then 1 else 0) =
          sumVars vs (fun k => if k == v then true else false)
          (fun env => if evalFlat ⟨v :: vs, gs, out⟩ env then 1 else 0) := by
        have heq : (fun env => if evalFlat ⟨vs, gs.map (substGate v true), substRef v true out⟩ env then 1 else 0) =
            (fun env => if evalFlat ⟨v :: vs, gs, out⟩ (fun k => if k == v then true else env k) then 1 else 0) := by
          funext env; rw [evalFlat_subst_cons]
        rw [heq]
        exact sumVars_subst vs v true (fun _ => false)
          (fun env => if evalFlat ⟨v :: vs, gs, out⟩ env then 1 else 0) hv_not
      rw [hc0, hc1]

def b2WeightedLocalFlatRun {n s : Nat} (C : B2Circuit n s) : CountResult :=
  let F := toFlatDAG C
  b2WeightedLocalFlatAux F.vars.length F

theorem evalFlatGates_append (env : Nat → Bool) (gs₁ gs₂ : List FlatGate) (gval : Nat → Bool) :
    evalFlatGates env (gs₁ ++ gs₂) gval = evalFlatGates env gs₂ (evalFlatGates env gs₁ gval) := by
  induction gs₁ generalizing gval with
  | nil => rfl
  | cons g gs ih => exact ih _

theorem evalFlatGates_seqToFlat {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s) (x : Fin n → Bool)
      (env : Nat → Bool) (gval : Nat → Bool),
      (∀ (i : Fin n), env i.val = x i) →
      ∀ (w : Fin (n + s)),
        evalWireRef env (evalFlatGates env (seqToFlatGates seq) gval) (finToWireRef n w.val) =
          evalWireSeq seq x w
  | 0, .nil _, x, env, gval, henv, w => by
    dsimp [seqToFlatGates, evalFlatGates, finToWireRef, evalWireRef]
    simp [w.isLt, evalWireSeq]
    exact henv w
  | s + 1, .cons prev g, x, env, gval, henv, w => by
    simp only [seqToFlatGates, evalFlatGates_append]
    dsimp [evalFlatGates]
    have ih := evalFlatGates_seqToFlat prev x env gval henv
    have h_not_s : ∀ (u : Fin (n + s)) (val : Bool),
        evalWireRef env (fun k => if k == s then val else evalFlatGates env (seqToFlatGates prev) gval k) (finToWireRef n u.val) =
          evalWireRef env (evalFlatGates env (seqToFlatGates prev) gval) (finToWireRef n u.val) := by
      intro u val
      dsimp [finToWireRef]
      by_cases hun : u.val < n
      · simp [hun, evalWireRef]
      · have hne : u.val - n ≠ s := by have := u.isLt; omega
        simp [hun, evalWireRef, beq_false_of_ne hne]
    by_cases hlt : w.val < n + s
    · simp only [evalWireSeq, hlt, ↓reduceDIte]
      rw [h_not_s ⟨w.val, hlt⟩ _]
      exact ih ⟨w.val, hlt⟩
    · simp only [evalWireSeq, hlt, ↓reduceDIte]
      have hws : w.val = n + s := by have := w.isLt; omega
      have hnot : ¬ (w.val < n) := by omega
      have h_ref_s : finToWireRef n w.val = .gate s := by
        dsimp [finToWireRef]
        rw [if_neg hnot, hws, Nat.add_sub_cancel_left]
      rw [h_ref_s]
      dsimp [evalWireRef]
      simp only [beq_self_eq_true, ↓reduceIte]
      congr 1
      · exact ih g.left
      · exact ih g.right

theorem sumVars_append :
    ∀ (vs₁ vs₂ : List Nat) (env : Nat → Bool) (f : (Nat → Bool) → Nat),
      sumVars (vs₁ ++ vs₂) env f =
        sumVars vs₁ env (fun e₁ => sumVars vs₂ e₁ f)
  | [], _, _, _ => rfl
  | v :: vs₁, vs₂, env, f => by
    dsimp [List.cons_append, sumVars]
    rw [sumVars_append vs₁ vs₂ _ f, sumVars_append vs₁ vs₂ _ f]

theorem sumBoolFn_congr : ∀ (n : Nat) (f g : (Fin n → Bool) → Nat),
    (∀ x, f x = g x) → sumBoolFn n f = sumBoolFn n g
  | 0, f, g, h => h _
  | n + 1, f, g, h => by
    dsimp [sumBoolFn]
    rw [sumBoolFn_congr n _ _ (fun x => h _), sumBoolFn_congr n _ _ (fun x => h _)]

theorem sumBoolFn_add : ∀ (n : Nat) (f g : (Fin n → Bool) → Nat),
    sumBoolFn n (fun x => f x + g x) = sumBoolFn n f + sumBoolFn n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    dsimp [sumBoolFn]
    rw [sumBoolFn_add n, sumBoolFn_add n]
    omega

theorem sumBoolFn_snoc_eq :
    ∀ (n : Nat) (f : (Fin (n + 1) → Bool) → Nat),
      sumBoolFn (n + 1) f =
        sumBoolFn n (fun x =>
          f (fun j => if h : j.val < n then x ⟨j.val, h⟩ else false) +
          f (fun j => if h : j.val < n then x ⟨j.val, h⟩ else true))
  | 0, f => by
    dsimp [sumBoolFn]
    congr 1 <;> congr 1 <;> funext j <;> (have hj0 : j = 0 := Fin.ext (by omega); subst hj0; rfl)
  | n + 1, f => by
    change sumBoolFn (n + 1) (fun x => f (boolCons false x)) +
        sumBoolFn (n + 1) (fun x => f (boolCons true x)) =
      sumBoolFn n (fun x =>
        (f fun j => if h : ↑j < n + 1 then (boolCons false x) ⟨↑j, h⟩ else false) +
        f fun j => if h : ↑j < n + 1 then (boolCons false x) ⟨↑j, h⟩ else true) +
      sumBoolFn n (fun x =>
        (f fun j => if h : ↑j < n + 1 then (boolCons true x) ⟨↑j, h⟩ else false) +
        f fun j => if h : ↑j < n + 1 then (boolCons true x) ⟨↑j, h⟩ else true)
    rw [sumBoolFn_snoc_eq n (fun x => f (boolCons false x))]
    rw [sumBoolFn_snoc_eq n (fun x => f (boolCons true x))]
    congr 1
    · apply sumBoolFn_congr; intro x
      have h0 : boolCons false (fun k => if h : k.val < n then x ⟨k.val, h⟩ else false) =
          (fun j : Fin (n + 2) => if h : j.val < n + 1 then (boolCons false x) ⟨j.val, h⟩ else false) := by
        funext j; refine Fin.cases rfl (fun k => ?_) j
        rw [boolCons_succ false _ k]
        by_cases hk : k.val < n
        · have hk1 : k.succ.val < n + 1 := by simp; omega
          simp only [hk, ↓reduceDIte, hk1]
          exact (boolCons_succ false x ⟨k.val, hk⟩).symm
        · have hk1 : ¬ (k.succ.val < n + 1) := by simp; omega
          simp [hk, hk1]
      have h1 : boolCons false (fun k => if h : k.val < n then x ⟨k.val, h⟩ else true) =
          (fun j : Fin (n + 2) => if h : j.val < n + 1 then (boolCons false x) ⟨j.val, h⟩ else true) := by
        funext j; refine Fin.cases rfl (fun k => ?_) j
        rw [boolCons_succ false _ k]
        by_cases hk : k.val < n
        · have hk1 : k.succ.val < n + 1 := by simp; omega
          simp only [hk, ↓reduceDIte, hk1]
          exact (boolCons_succ false x ⟨k.val, hk⟩).symm
        · have hk1 : ¬ (k.succ.val < n + 1) := by simp; omega
          simp [hk, hk1]
      rw [h0, h1]
    · apply sumBoolFn_congr; intro x
      have h2 : boolCons true (fun k => if h : k.val < n then x ⟨k.val, h⟩ else false) =
          (fun j : Fin (n + 2) => if h : j.val < n + 1 then (boolCons true x) ⟨j.val, h⟩ else false) := by
        funext j; refine Fin.cases rfl (fun k => ?_) j
        rw [boolCons_succ true _ k]
        by_cases hk : k.val < n
        · have hk1 : k.succ.val < n + 1 := by simp; omega
          simp only [hk, ↓reduceDIte, hk1]
          exact (boolCons_succ true x ⟨k.val, hk⟩).symm
        · have hk1 : ¬ (k.succ.val < n + 1) := by simp; omega
          simp [hk, hk1]
      have h3 : boolCons true (fun k => if h : k.val < n then x ⟨k.val, h⟩ else true) =
          (fun j : Fin (n + 2) => if h : j.val < n + 1 then (boolCons true x) ⟨j.val, h⟩ else true) := by
        funext j; refine Fin.cases rfl (fun k => ?_) j
        rw [boolCons_succ true _ k]
        by_cases hk : k.val < n
        · have hk1 : k.succ.val < n + 1 := by simp; omega
          simp only [hk, ↓reduceDIte, hk1]
          exact (boolCons_succ true x ⟨k.val, hk⟩).symm
        · have hk1 : ¬ (k.succ.val < n + 1) := by simp; omega
          simp [hk, hk1]
      rw [h2, h3]

theorem sumVars_range_eq_sumBoolFn :
    ∀ (n : Nat) (env : Nat → Bool) (f : (Nat → Bool) → Nat),
      sumVars (List.range n) env f =
        sumBoolFn n (fun x => f (fun k => if h : k < n then x ⟨k, h⟩ else env k))
  | 0, env, f => by
    dsimp [List.range, sumVars, sumBoolFn]
  | n + 1, env, f => by
    rw [List.range_succ, sumVars_append, sumVars_range_eq_sumBoolFn n env]
    rw [sumBoolFn_snoc_eq n]
    apply sumBoolFn_congr
    intro x
    dsimp [sumVars]
    have h0 : (fun k => if k == n then false else if h : k < n then x ⟨k, h⟩ else env k) =
        (fun k => if h : k < n + 1 then (if h' : k < n then x ⟨k, h'⟩ else false) else env k) := by
      funext k
      by_cases hk : k < n
      · have hne : k ≠ n := by omega
        have hk1 : k < n + 1 := by omega
        simp [beq_false_of_ne hne, hk, hk1]
      · by_cases hkn : k = n
        · subst hkn; simp
        · have hnot : ¬ (k < n + 1) := by omega
          simp [beq_false_of_ne hkn, hk, hnot]
    have h1 : (fun k => if k == n then true else if h : k < n then x ⟨k, h⟩ else env k) =
        (fun k => if h : k < n + 1 then (if h' : k < n then x ⟨k, h'⟩ else true) else env k) := by
      funext k
      by_cases hk : k < n
      · have hne : k ≠ n := by omega
        have hk1 : k < n + 1 := by omega
        simp [beq_false_of_ne hne, hk, hk1]
      · by_cases hkn : k = n
        · subst hkn; simp
        · have hnot : ¬ (k < n + 1) := by omega
          simp [beq_false_of_ne hkn, hk, hnot]
    rw [h0, h1]

theorem b2WeightedLocalFlatRun_exact {n s : Nat} (C : B2Circuit n s) :
    (b2WeightedLocalFlatRun C).count = satCount C := by
  dsimp [b2WeightedLocalFlatRun, toFlatDAG, satCount]
  rw [b2WeightedLocalFlatAux_exact (List.range n).length _ (Nat.le_refl _) List.nodup_range]
  rw [sumVars_range_eq_sumBoolFn]
  apply sumBoolFn_congr
  intro x
  have hev : evalFlat ⟨List.range n, seqToFlatGates C.seq, finToWireRef n C.out.val⟩
      (fun k => if h : k < n then x ⟨k, h⟩ else false) = C.eval x := by
    dsimp [evalFlat, B2Circuit.eval]
    apply evalFlatGates_seqToFlat C.seq x _ (fun _ => false)
    intro i; simp [i.isLt]
  simp [hev]

end B2Weighted
