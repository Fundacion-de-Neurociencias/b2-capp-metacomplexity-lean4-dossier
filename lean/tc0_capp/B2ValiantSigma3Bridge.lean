import tc0_capp.B2CircuitDAG
import tc0_capp.B2ValiantDepthReduction
import tc0_capp.B2ValiantSigma3Spec

namespace B2Sigma3

open CoResearcher.TC0CAPP.ValiantDepth

/-- Source wire of cut edge `(g, b)` in `C.seq`. -/
def srcWire {n s : Nat} (C : B2Circuit n s) (g : Fin s) (b : Bool) : Fin (n + s) :=
  let gate := gateAt C.seq g
  let w := if b then gate.right else gate.left
  ⟨w.val, by have := w.isLt; have := g.isLt; omega⟩

/-- Wrapper for `evalWithCut_local_cone` on `B2Circuit`. -/
theorem evalWireWithCut_local_cone {n s : Nat} (C : B2Circuit n s)
    (cut : Fin s × Bool → Bool) (oracle : Fin s × Bool → Bool)
    (v : Fin (n + s)) (x y : Fin n → Bool)
    (hagree : ∀ i : Fin n, (reachesWithCut C cut v).1 i = true → x i = y i) :
    evalWithCutSeq C.seq cut x oracle v = evalWithCutSeq C.seq cut y oracle v :=
  evalWithCut_local_cone C.seq cut v x y oracle oracle hagree (fun _ _ => rfl)

/-- Consistency of a cut-edge oracle `α` with `C` on input `x`. -/
def Consistent {n s : Nat} (C : B2Circuit n s) (cut : Fin s × Bool → Bool)
    (α : Fin s × Bool → Bool) (x : Fin n → Bool) : Prop :=
  ∀ (g : Fin s) (b : Bool), cut (g, b) = true →
    evalWithCut C cut x α (srcWire C g b) = α (g, b)

/-- True wire oracle for `C` on input `x`. -/
def trueWireOracle {n s : Nat} (C : B2Circuit n s) (x : Fin n → Bool) :
    Fin s × Bool → Bool :=
  fun (g, b) => evalWireSeq C.seq x (srcWire C g b)

theorem consistent_implies_evalWithCutSeq_eq_evalWireSeq :
    ∀ {n s : Nat} (seq : B2WireSeq n s) (cut : Fin s × Bool → Bool)
      (α : Fin s × Bool → Bool) (x : Fin n → Bool),
      (∀ (g : Fin s) (b : Bool), cut (g, b) = true →
        let w := if b then (gateAt seq g).right else (gateAt seq g).left
        evalWithCutSeq seq cut x α ⟨w.val, by have := w.isLt; have := g.isLt; omega⟩ = α (g, b)) →
      ∀ v : Fin (n + s), evalWithCutSeq seq cut x α v = evalWireSeq seq x v
  | _, 0, .nil _, _, _, _, _, _ => rfl
  | n, s + 1, .cons prev gate, cut, α, x, hcons, v => by
    have hprev : ∀ (g : Fin s) (b : Bool), shiftCut cut (g, b) = true →
        let w := if b then (gateAt prev g).right else (gateAt prev g).left
        evalWithCutSeq prev (shiftCut cut) x (shiftCut α) ⟨w.val, by have := w.isLt; have := g.isLt; omega⟩ =
          shiftCut α (g, b) := by
      intro g b hc
      have h1 := hcons ⟨g.val, by omega⟩ b hc
      have hw_lt : (if b then (gateAt prev g).right else (gateAt prev g).left).val < n + s := by
        cases b
        · exact Nat.lt_trans (gateAt prev g).left.isLt (by omega)
        · exact Nat.lt_trans (gateAt prev g).right.isLt (by omega)
      simp [gateAt, g.isLt, evalWithCutSeq, hw_lt] at h1
      exact h1
    have ih := consistent_implies_evalWithCutSeq_eq_evalWireSeq prev (shiftCut cut) (shiftCut α) x hprev
    by_cases hlt : v.val < n + s
    · simp [evalWithCutSeq, evalWireSeq, hlt]
      exact ih ⟨v.val, hlt⟩
    · simp [evalWithCutSeq, evalWireSeq, hlt]
      have hL : (if cut (⟨s, Nat.lt_succ_self s⟩, false) then α (⟨s, Nat.lt_succ_self s⟩, false)
          else evalWithCutSeq prev (shiftCut cut) x (shiftCut α) gate.left) =
          evalWireSeq prev x gate.left := by
        cases hc : cut (⟨s, Nat.lt_succ_self s⟩, false)
        · exact ih gate.left
        · have h1 := hcons ⟨s, Nat.lt_succ_self s⟩ false hc
          have hltL : gate.left.val < n + s := gate.left.isLt
          simp [gateAt, evalWithCutSeq, hltL] at h1
          rw [← h1]
          exact ih gate.left
      have hR : (if cut (⟨s, Nat.lt_succ_self s⟩, true) then α (⟨s, Nat.lt_succ_self s⟩, true)
          else evalWithCutSeq prev (shiftCut cut) x (shiftCut α) gate.right) =
          evalWireSeq prev x gate.right := by
        cases hc : cut (⟨s, Nat.lt_succ_self s⟩, true)
        · exact ih gate.right
        · have h1 := hcons ⟨s, Nat.lt_succ_self s⟩ true hc
          have hltR : gate.right.val < n + s := gate.right.isLt
          simp [gateAt, evalWithCutSeq, hltR] at h1
          rw [← h1]
          exact ih gate.right
      rw [hL, hR]

theorem trueOracle_eq_evalWireSeq :
    ∀ {n s : Nat} (seq : B2WireSeq n s) (x : Fin n → Bool) (g : Fin s) (b : Bool),
      trueOracle seq x (g, b) =
        evalWireSeq seq x ⟨(if b then (gateAt seq g).right else (gateAt seq g).left).val,
          by have := (gateAt seq g).left.isLt; have := (gateAt seq g).right.isLt; cases b <;> omega⟩
  | _, 0, .nil _, _, g, _ => Fin.elim0 g
  | n, s + 1, .cons prev gate, x, g, b => by
    by_cases h : g.val < s
    · have hw_lt : (if b then (gateAt prev ⟨g.val, h⟩).right else (gateAt prev ⟨g.val, h⟩).left).val < n + s := by
        cases b
        · exact Nat.lt_trans (gateAt prev ⟨g.val, h⟩).left.isLt (by omega)
        · exact Nat.lt_trans (gateAt prev ⟨g.val, h⟩).right.isLt (by omega)
      simp [trueOracle, gateAt, h, evalWireSeq, hw_lt]
      exact trueOracle_eq_evalWireSeq prev x ⟨g.val, h⟩ b
    · have hg : g.val = s := by have := g.isLt; omega
      cases b <;> simp [trueOracle, gateAt, h, evalWireSeq] <;>
        (have : (gate.left).val < n + s := gate.left.isLt;
         have : (gate.right).val < n + s := gate.right.isLt;
         simp_all)

theorem oracle_consistent_iff {n s : Nat} (C : B2Circuit n s) (cut : Fin s × Bool → Bool)
    (x : Fin n → Bool) :
    C.eval x = true ↔
      ∃ α : Fin s × Bool → Bool,
        evalWithCut C cut x α C.out = true ∧ Consistent C cut α x := by
  constructor
  · intro heval
    refine ⟨trueOracle C.seq x, ?_, ?_⟩
    · rw [evalWithCut_eq_eval C cut x C.out]
      exact heval
    · intro g b _
      rw [evalWithCut_eq_eval C cut x (srcWire C g b)]
      exact (trueOracle_eq_evalWireSeq C.seq x g b).symm
  · rintro ⟨α, heval, hcons⟩
    have h := consistent_implies_evalWithCutSeq_eq_evalWireSeq C.seq cut α x (fun g b hc => hcons g b hc) C.out
    dsimp [B2Circuit.eval]
    rw [← h]
    exact heval

/-! ### Exact Local-Function Compilation to `D`-CNF -/

def allBitLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    let rest := allBitLists k
    rest.map (false :: ·) ++ rest.map (true :: ·)

theorem allBitLists_length : ∀ k : Nat, (allBitLists k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    dsimp [allBitLists]
    rw [List.length_append, List.length_map, List.length_map, allBitLists_length k, Nat.pow_succ]
    omega

theorem mem_allBitLists_length : ∀ {k : Nat} {bits : List Bool},
    bits ∈ allBitLists k → bits.length = k
  | 0, bits, h => by
    simp [allBitLists] at h; subst h; rfl
  | k + 1, bits, h => by
    simp [allBitLists] at h
    rcases h with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · simp [mem_allBitLists_length hb]
    · simp [mem_allBitLists_length hb]

theorem map_mem_allBitLists_cut : ∀ {s : Nat} (vars : List (Fin s × Bool)) (x : Fin s × Bool → Bool),
    vars.map x ∈ allBitLists vars.length
  | _, [], _ => by simp [allBitLists]
  | _, v :: vs, x => by
    dsimp [allBitLists, List.map]
    cases x v
    · exact List.mem_append_left _ (List.mem_map_of_mem (map_mem_allBitLists_cut vs x))
    · exact List.mem_append_right _ (List.mem_map_of_mem (map_mem_allBitLists_cut vs x))

theorem map_mem_allBitLists : ∀ {n : Nat} (vars : List (Fin n)) (x : Fin n → Bool),
    vars.map x ∈ allBitLists vars.length
  | _, [], _ => by simp [allBitLists]
  | _, v :: vs, x => by
    dsimp [allBitLists, List.map]
    cases x v
    · exact List.mem_append_left _ (List.mem_map_of_mem (map_mem_allBitLists vs x))
    · exact List.mem_append_right _ (List.mem_map_of_mem (map_mem_allBitLists vs x))

def padAssign {n : Nat} : List (Fin n) → List Bool → (Fin n → Bool)
  | [], _, _ => false
  | _, [], _ => false
  | v :: vs, b :: bs, i => if i = v then b else padAssign vs bs i

theorem padAssign_map {n : Nat} : ∀ (vars : List (Fin n)) (x : Fin n → Bool) (i : Fin n),
    i ∈ vars → padAssign vars (vars.map x) i = x i
  | [], _, _, hi => by simp at hi
  | v :: vs, x, i, hi => by
    dsimp [padAssign, List.map]
    by_cases hiv : i = v
    · simp [hiv]
    · simp [hiv] at hi ⊢
      exact padAssign_map vs x i hi

def clauseOfBits {n : Nat} (vars : List (Fin n)) (bits : List Bool) : Clause n :=
  List.zipWith (fun v b => { var := v, neg := b }) vars bits

theorem clauseOfBits_length {n : Nat} : ∀ (vars : List (Fin n)) (bits : List Bool),
    bits.length = vars.length → (clauseOfBits vars bits).length = vars.length
  | [], [], _ => rfl
  | _ :: vs, _ :: bs, h => by
    dsimp [clauseOfBits, List.zipWith, List.length]
    simp at h
    exact congrArg (· + 1) (clauseOfBits_length vs bs h)

theorem clauseOfBits_eval_false_iff {n : Nat} :
    ∀ (vars : List (Fin n)) (bits : List Bool) (x : Fin n → Bool),
      bits.length = vars.length →
      ((clauseOfBits vars bits).eval x = false ↔ bits = vars.map x)
  | [], [], _, _ => by simp [clauseOfBits, Clause.eval]
  | v :: vs, b :: bs, x, h => by
    simp at h
    dsimp [clauseOfBits, List.zipWith, Clause.eval, List.any, Literal.eval]
    have ih := clauseOfBits_eval_false_iff vs bs x h
    have ih := clauseOfBits_eval_false_iff vs bs x h
    cases hb : b <;> cases hx : x v <;> simp_all [Clause.eval, Literal.eval]
    · exact ih
    · exact ih

def localFnToCNF {n : Nat} (vars : List (Fin n)) (h : (Fin n → Bool) → Bool) : CNF n :=
  ((allBitLists vars.length).filter (fun bits => !h (padAssign vars bits))).map (clauseOfBits vars)

theorem localFnToCNF_length {n : Nat} (vars : List (Fin n)) (h : (Fin n → Bool) → Bool) :
    (localFnToCNF vars h).length ≤ 2 ^ vars.length := by
  dsimp [localFnToCNF]
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (allBitLists_length vars.length))

theorem localFnToCNF_clause_length {n : Nat} (vars : List (Fin n)) (h : (Fin n → Bool) → Bool) :
    ∀ cl ∈ localFnToCNF vars h, cl.length ≤ vars.length := by
  intro cl hcl
  dsimp [localFnToCNF] at hcl
  rw [List.mem_map] at hcl
  rcases hcl with ⟨bits, hbits, rfl⟩
  rw [List.mem_filter] at hbits
  exact Nat.le_of_eq (clauseOfBits_length vars bits (mem_allBitLists_length hbits.1))

theorem localFnToCNF_eval {n : Nat} (vars : List (Fin n)) (h : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    (localFnToCNF vars h).eval x = h (padAssign vars (vars.map x)) := by
  dsimp [CNF.eval, localFnToCNF]
  cases hx : h (padAssign vars (vars.map x))
  · simp
    refine ⟨vars.map x, map_mem_allBitLists vars x, ?_⟩
    exact ⟨by simp [hx], (clauseOfBits_eval_false_iff vars (vars.map x) x (by simp)).mpr rfl⟩
  · simp
    intro bits hbits
    have hlen := mem_allBitLists_length hbits
    by_cases hcond : h (padAssign vars bits) = true
    · left; exact hcond
    · right
      have hne : bits ≠ vars.map x := by
        intro heq; subst heq; exact hcond hx
      cases hcl_eval : (clauseOfBits vars bits).eval x
      · exfalso; exact hne ((clauseOfBits_eval_false_iff vars bits x hlen).mp hcl_eval)
      · rfl

/-! ### Valiant's `Sigma_3` Theorem on `B2Circuit` -/

theorem length_flatMap_le {n s : Nat} (f : Fin s × Bool → List (Clause n)) (M : Nat) :
    ∀ (xs : List (Fin s × Bool)), (∀ a ∈ xs, (f a).length ≤ M) → (xs.flatMap f).length ≤ xs.length * M
  | [], _ => by simp
  | a :: as, h => by
    have ha : (f a).length ≤ M := h a (by simp)
    have has := length_flatMap_le f M as (fun b hb => h b (by simp [hb]))
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem length_filter_or_le {n : Nat} (p q : Fin n → Bool) :
    ∀ (xs : List (Fin n)), (xs.filter (fun a => p a || q a)).length ≤
      (xs.filter p).length + (xs.filter q).length
  | [] => Nat.le_refl 0
  | a :: as => by
    have ih := length_filter_or_le p q as
    dsimp [List.filter]
    cases p a <;> cases q a <;> simp <;> omega

theorem length_filter_eq_le_one : ∀ (n : Nat) (v : Fin n),
    ((List.finRange n).filter (fun i => i == v)).length ≤ 1 := by
  intro n v
  have h : ∀ (xs : List (Fin n)), xs.Nodup → (xs.filter (fun i => i == v)).length ≤ 1 := by
    intro xs hnd
    induction xs with
    | nil => simp
    | cons a as ih =>
      have hnd' := List.nodup_cons.mp hnd
      dsimp [List.filter]
      by_cases ha : (a == v) = true
      · simp [ha]
        have heq : a = v := by simpa using ha
        subst heq
        have hzero : (as.filter (fun i => i == a)).length = 0 := by
          have hnil : as.filter (fun i => i == a) = [] := by
            rw [List.filter_eq_nil_iff]
            intro b hb hba
            have hba' : b = a := by simpa using hba
            subst hba'
            exact hnd'.1 hb
          rw [hnil]; rfl
        have hlen_le : (as.filter (fun i => i == a)).length ≤ 0 := by omega
        simpa [ha] using Nat.succ_le_succ hlen_le
      · simp [ha]
        exact ih hnd'.2
  exact h (List.finRange n) (List.nodup_finRange n)

theorem filter_reachesInput_le_coneSizeSeq :
    ∀ {n s : Nat} (seq : B2WireSeq n s) (cut : Fin s × Bool → Bool) (v : Fin (n + s)),
      ((List.finRange n).filter (fun i => (reachesInputSeq seq cut v) i)).length ≤
        coneSizeSeq seq cut v
  | n, 0, .nil _, cut0, v => by
    dsimp [coneSizeSeq]
    have hcongr : (List.finRange n).filter (fun i => (reachesInputSeq (B2WireSeq.nil n) cut0 v) i) =
        (List.finRange n).filter (fun i => i == v) := by
      congr 1; funext i
      cases h1 : (reachesInputSeq (B2WireSeq.nil n) cut0 v) i <;> cases h2 : (i == v) <;>
        simp_all [reachesInputSeq, beq_iff_eq]
    rw [hcongr]
    exact length_filter_eq_le_one n v
  | n, s + 1, .cons prev g, cut, v => by
    by_cases hlt : v.val < n + s
    · simp only [reachesInputSeq, coneSizeSeq, hlt, ↓reduceDIte]
      exact filter_reachesInput_le_coneSizeSeq prev (shiftCut cut) ⟨v.val, hlt⟩
    · simp only [reachesInputSeq, coneSizeSeq, hlt, ↓reduceDIte]
      have ihL := filter_reachesInput_le_coneSizeSeq prev (shiftCut cut) g.left
      have ihR := filter_reachesInput_le_coneSizeSeq prev (shiftCut cut) g.right
      have h_or := length_filter_or_le
        (fun i => if cut (⟨s, Nat.lt_succ_self s⟩, false) then false else reachesInputSeq prev (shiftCut cut) g.left i)
        (fun i => if cut (⟨s, Nat.lt_succ_self s⟩, true) then false else reachesInputSeq prev (shiftCut cut) g.right i)
        (List.finRange n)
      have hL : ((List.finRange n).filter (fun i => if cut (⟨s, Nat.lt_succ_self s⟩, false) then false else reachesInputSeq prev (shiftCut cut) g.left i)).length ≤
          (if cut (⟨s, Nat.lt_succ_self s⟩, false) then 1 else coneSizeSeq prev (shiftCut cut) g.left) := by
        cases cut (⟨s, Nat.lt_succ_self s⟩, false)
        · simp; exact ihL
        · simp; have : (List.finRange n).filter (fun _ => false) = [] := by induction List.finRange n <;> simp_all
          rw [this]; simp
      have hR : ((List.finRange n).filter (fun i => if cut (⟨s, Nat.lt_succ_self s⟩, true) then false else reachesInputSeq prev (shiftCut cut) g.right i)).length ≤
          (if cut (⟨s, Nat.lt_succ_self s⟩, true) then 1 else coneSizeSeq prev (shiftCut cut) g.right) := by
        cases cut (⟨s, Nat.lt_succ_self s⟩, true)
        · simp; exact ihR
        · simp; have : (List.finRange n).filter (fun _ => false) = [] := by induction List.finRange n <;> simp_all
          rw [this]; simp
      omega

def cutEdgeListAux {s : Nat} (cut : Fin s × Bool → Bool) : (m : Nat) → m ≤ s → List (Fin s × Bool)
  | 0, _ => []
  | m + 1, hm =>
    let g : Fin s := ⟨m, hm⟩
    let l1 := if cut (g, false) then [(g, false)] else []
    let l2 := if cut (g, true) then [(g, true)] else []
    l1 ++ l2 ++ cutEdgeListAux cut m (by omega)

def cutEdgeList {s : Nat} (cut : Fin s × Bool → Bool) : List (Fin s × Bool) :=
  cutEdgeListAux cut s (Nat.le_refl s)

theorem cutEdgeListAux_length : ∀ {s : Nat} (cut : Fin s × Bool → Bool) (m : Nat) (hm : m ≤ s),
    (cutEdgeListAux cut m hm).length = cutSizeAux cut m hm
  | _, _, 0, _ => rfl
  | _, cut, m + 1, hm => by
    dsimp [cutEdgeListAux, cutSizeAux]
    rw [List.length_append, List.length_append, cutEdgeListAux_length cut m (by omega)]
    cases cut (⟨m, hm⟩, false) <;> cases cut (⟨m, hm⟩, true) <;> simp <;> omega

theorem cutEdgeList_length_eq {s : Nat} (cut : Fin s × Bool → Bool) :
    (cutEdgeList cut).length = cutSize cut :=
  cutEdgeListAux_length cut s (Nat.le_refl s)

theorem mem_cutEdgeListAux_iff : ∀ {s : Nat} (cut : Fin s × Bool → Bool) (m : Nat) (hm : m ≤ s)
    (g : Fin s) (b : Bool),
    (g, b) ∈ cutEdgeListAux cut m hm ↔ g.val < m ∧ cut (g, b) = true
  | _, _, 0, _, g, _ => by simp [cutEdgeListAux]
  | _, cut, m + 1, hm, g, b => by
    dsimp [cutEdgeListAux]
    rw [List.mem_append, List.mem_append, mem_cutEdgeListAux_iff cut m (by omega) g b]
    by_cases hgm : g.val < m
    · have hne : g ≠ ⟨m, hm⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
      cases cut (⟨m, hm⟩, false) <;> cases cut (⟨m, hm⟩, true) <;> simp [hne, hgm, (by omega : g.val < m + 1)]
    · by_cases hgeq : g.val = m
      · have heq : g = ⟨m, hm⟩ := Fin.ext hgeq
        rw [heq]
        cases b <;> cases hc0 : cut (⟨m, hm⟩, false) <;> cases hc1 : cut (⟨m, hm⟩, true) <;> simp [hgm, hc0, hc1]
      · have hne : g ≠ ⟨m, hm⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
        have hnot : ¬ (g.val < m + 1) := by omega
        cases cut (⟨m, hm⟩, false) <;> cases cut (⟨m, hm⟩, true) <;> simp [hne, hgm, hnot]

theorem mem_cutEdgeList_iff {s : Nat} (cut : Fin s × Bool → Bool) (g : Fin s) (b : Bool) :
    (g, b) ∈ cutEdgeList cut ↔ cut (g, b) = true := by
  rw [cutEdgeList, mem_cutEdgeListAux_iff]
  exact ⟨fun h => h.2, fun h => ⟨g.isLt, h⟩⟩

def oracleOfBits {s : Nat} : List (Fin s × Bool) → List Bool → (Fin s × Bool → Bool)
  | [], _, _ => false
  | _, [], _ => false
  | e :: es, b :: bs, q => if q = e then b else oracleOfBits es bs q

theorem oracleOfBits_map {s : Nat} :
    ∀ (edges : List (Fin s × Bool)) (α : Fin s × Bool → Bool) (e : Fin s × Bool),
      e ∈ edges → oracleOfBits edges (edges.map α) e = α e
  | [], _, _, he => by simp at he
  | e0 :: es, α, e, he => by
    dsimp [List.map, oracleOfBits]
    by_cases h : e = e0
    · subst h; simp
    · simp [h] at he ⊢
      exact oracleOfBits_map es α e he

def sigma3BranchCNF {n s : Nat} (C : B2Circuit n s) (cut : Fin s × Bool → Bool)
    (edges : List (Fin s × Bool)) (bits : List Bool) : CNF n :=
  let α := oracleOfBits edges bits
  let outVars := (List.finRange n).filter (fun i => (reachesWithCut C cut C.out).1 i)
  let outCNF := localFnToCNF outVars (fun x => evalWithCut C cut x α C.out)
  let checkCNFs := edges.map (fun e =>
    let w := srcWire C e.1 e.2
    let wVars := (List.finRange n).filter (fun i => (reachesWithCut C cut w).1 i)
    localFnToCNF wVars (fun x => evalWithCutSeq C.seq cut x α w == α e))
  outCNF ++ checkCNFs.flatten

theorem reachesEdgeSeq_implies_cut :
    ∀ {n s : Nat} (seq : B2WireSeq n s) (cut : Fin s × Bool → Bool)
      (v : Fin (n + s)) (e : Fin s × Bool),
      reachesEdgeSeq seq cut v e = true → cut e = true
  | _, 0, .nil _, _, _, (k, _), _ => Fin.elim0 k
  | n, s + 1, .cons prev g, cut, v, (k, b), he => by
    simp only [reachesEdgeSeq] at he
    by_cases hv : v.val < n + s
    · rw [dif_pos hv] at he
      by_cases hk : k.val < s
      · rw [dif_pos hk] at he
        have ih := reachesEdgeSeq_implies_cut prev (shiftCut cut) ⟨v.val, hv⟩ (⟨k.val, hk⟩, b) he
        simpa [shiftCut] using ih
      · rw [dif_neg hk] at he; simp at he
    · rw [dif_neg hv] at he
      by_cases hk : k.val < s
      · rw [dif_pos hk] at he
        rw [Bool.or_eq_true] at he
        rcases he with heL | heR
        · cases hc : cut (⟨s, Nat.lt_succ_self s⟩, false) <;> simp [hc] at heL
          have ih := reachesEdgeSeq_implies_cut prev (shiftCut cut) g.left (⟨k.val, hk⟩, b) heL
          simpa [shiftCut] using ih
        · cases hc : cut (⟨s, Nat.lt_succ_self s⟩, true) <;> simp [hc] at heR
          have ih := reachesEdgeSeq_implies_cut prev (shiftCut cut) g.right (⟨k.val, hk⟩, b) heR
          simpa [shiftCut] using ih
      · rw [dif_neg hk] at he
        have hkeq : k.val = s := by
          have hkis : k.val < s + 1 := k.isLt
          omega
        have hk_eq : k = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext hkeq
        subst hk_eq
        cases b <;> simp_all

def b2ToSigma3 {n s : Nat} (C : B2Circuit n s) (cut : Fin s × Bool → Bool) : Sigma3Circuit n :=
  let edges := cutEdgeList cut
  (allBitLists edges.length).map (sigma3BranchCNF C cut edges)

theorem b2_to_sigma3_of_cut {n s c D : Nat} (C : B2Circuit n s)
    (cut : Fin s × Bool → Bool)
    (hcut : cutSize cut = c)
    (hcone : ∀ v : Fin (n + s), coneSize C cut v ≤ D) :
    ∃ S : Sigma3Circuit n,
      (∀ x : Fin n → Bool, S.eval x = C.eval x) ∧
      Sigma3Bounded S (2 ^ c) ((c + 1) * 2 ^ D) D := by
  refine ⟨b2ToSigma3 C cut, ?_, ?_⟩
  · intro x
    let edges := cutEdgeList cut
    have hiff : (b2ToSigma3 C cut).eval x = true ↔ C.eval x = true := by
      rw [oracle_consistent_iff C cut x]
      dsimp [b2ToSigma3, Sigma3Circuit.eval]
      rw [List.any_eq_true]
      constructor
      · rintro ⟨f, hf, hfeval⟩
        rw [List.mem_map] at hf
        rcases hf with ⟨bits, _, rfl⟩
        let α := oracleOfBits edges bits
        refine ⟨α, ?_, ?_⟩
        · dsimp [sigma3BranchCNF, CNF.eval] at hfeval
          rw [List.all_append, Bool.and_eq_true] at hfeval
          have hout := hfeval.1
          rw [← CNF.eval, localFnToCNF_eval] at hout
          rw [← hout]
          apply evalWireWithCut_local_cone C cut α C.out x (padAssign _ (List.map x _))
          intro i hi
          exact (padAssign_map _ x i (List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩)).symm
        · intro g b hgb
          dsimp [sigma3BranchCNF, CNF.eval] at hfeval
          rw [List.all_append, Bool.and_eq_true] at hfeval
          have hfeval2 := List.all_eq_true.mp hfeval.2
          have he : (g, b) ∈ edges := (mem_cutEdgeList_iff cut g b).mpr hgb
          let w := srcWire C g b
          let wVars := (List.finRange n).filter (fun i => (reachesWithCut C cut w).1 i)
          have hcnf : (localFnToCNF wVars (fun y => evalWithCutSeq C.seq cut y α w == α (g, b))).eval x = true := by
            rw [CNF.eval, List.all_eq_true]
            intro cl hcl
            apply hfeval2 cl
            rw [List.mem_flatten]
            exact ⟨_, List.mem_map.mpr ⟨(g, b), he, rfl⟩, hcl⟩
          rw [localFnToCNF_eval] at hcnf
          have heq : evalWithCutSeq C.seq cut (padAssign wVars (wVars.map x)) α w = evalWithCutSeq C.seq cut x α w := by
            apply evalWireWithCut_local_cone C cut α w _ x
            intro i hi
            exact padAssign_map wVars x i (List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩)
          rw [heq] at hcnf
          exact beq_iff_eq.mp hcnf
      · rintro ⟨α, heval, hcons⟩
        let bits := edges.map α
        refine ⟨sigma3BranchCNF C cut edges bits, List.mem_map.mpr ⟨bits, map_mem_allBitLists_cut edges α, rfl⟩, ?_⟩
        dsimp [sigma3BranchCNF, CNF.eval]
        rw [List.all_append, Bool.and_eq_true]
        constructor
        · rw [← CNF.eval, localFnToCNF_eval]
          let outVars := (List.finRange n).filter (fun i => (reachesWithCut C cut C.out).1 i)
          have heq : evalWithCut C cut (padAssign outVars (outVars.map x)) (oracleOfBits edges bits) C.out =
              evalWithCut C cut x (oracleOfBits edges bits) C.out := by
            apply evalWireWithCut_local_cone C cut (oracleOfBits edges bits) C.out _ x
            intro i hi
            exact padAssign_map outVars x i (List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩)
          rw [heq]
          have hor : ∀ e ∈ edges, oracleOfBits edges bits e = α e := oracleOfBits_map edges α
          have heval' : evalWithCut C cut x (oracleOfBits edges bits) C.out = evalWithCut C cut x α C.out := by
            apply evalWithCut_local_cone C.seq cut C.out x x (oracleOfBits edges bits) α
            · intro _ _; rfl
            · intro e he; exact hor e ((mem_cutEdgeList_iff cut e.1 e.2).mpr (reachesEdgeSeq_implies_cut C.seq cut C.out e he))
          rw [heval']; exact heval
        · rw [List.all_eq_true]
          intro cl hcl
          rw [List.mem_flatten] at hcl
          rcases hcl with ⟨cnf, hcnf, hcl_in⟩
          rw [List.mem_map] at hcnf
          rcases hcnf with ⟨e, he, rfl⟩
          let w := srcWire C e.1 e.2
          let wVars := (List.finRange n).filter (fun i => (reachesWithCut C cut w).1 i)
          have hcnf_eval : (localFnToCNF wVars (fun y => evalWithCutSeq C.seq cut y (oracleOfBits edges bits) w == oracleOfBits edges bits e)).eval x = true := by
            rw [localFnToCNF_eval]
            have heq : evalWithCutSeq C.seq cut (padAssign wVars (wVars.map x)) (oracleOfBits edges bits) w =
                evalWithCutSeq C.seq cut x (oracleOfBits edges bits) w := by
              apply evalWireWithCut_local_cone C cut (oracleOfBits edges bits) w _ x
              intro i hi
              exact padAssign_map wVars x i (List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩)
            rw [heq, oracleOfBits_map edges α e he]
            have hor : evalWithCutSeq C.seq cut x (oracleOfBits edges bits) w = evalWithCutSeq C.seq cut x α w := by
              apply evalWithCut_local_cone C.seq cut w x x (oracleOfBits edges bits) α
              · intro _ _; rfl
              · intro e' he'; exact oracleOfBits_map edges α e' ((mem_cutEdgeList_iff cut e'.1 e'.2).mpr (reachesEdgeSeq_implies_cut C.seq cut w e' he'))
            have hce : evalWithCutSeq C.seq cut x α w = α e :=
              hcons e.1 e.2 ((mem_cutEdgeList_iff cut e.1 e.2).mp he)
            rw [hor, hce]
            simp
          rw [CNF.eval, List.all_eq_true] at hcnf_eval
          exact hcnf_eval cl hcl_in
    cases hs : (b2ToSigma3 C cut).eval x <;> cases hc : C.eval x
    · rfl
    · exfalso; have := hiff.mpr hc; simp [hs] at this
    · exfalso; have := hiff.mp hs; simp [hc] at this
    · rfl
  · refine ⟨?_, ?_, ?_⟩
    · dsimp [b2ToSigma3]
      rw [List.length_map, allBitLists_length, cutEdgeList_length_eq, hcut]
      exact Nat.le_refl _
    · intro f hf
      dsimp [b2ToSigma3] at hf
      rw [List.mem_map] at hf
      rcases hf with ⟨bits, _, rfl⟩
      dsimp [sigma3BranchCNF]
      rw [List.length_append]
      have hout_vars : ((List.finRange n).filter (fun i => (reachesWithCut C cut C.out).1 i)).length ≤ D :=
        Nat.le_trans (filter_reachesInput_le_coneSizeSeq C.seq cut C.out) (hcone C.out)
      let α := oracleOfBits (cutEdgeList cut) bits
      have hout : (localFnToCNF ((List.finRange n).filter (fun i => (reachesWithCut C cut C.out).1 i))
          (fun x => evalWithCut C cut x α C.out)).length ≤ 2 ^ D :=
        Nat.le_trans (localFnToCNF_length _ _) (Nat.pow_le_pow_right (by omega) hout_vars)
      have hchk := length_flatMap_le (fun e : Fin s × Bool =>
        localFnToCNF ((List.finRange n).filter (fun i => (reachesWithCut C cut (srcWire C e.1 e.2)).1 i))
          (fun x => evalWithCutSeq C.seq cut x α (srcWire C e.1 e.2) == α e)) (2 ^ D) (cutEdgeList cut)
        (fun e _ => Nat.le_trans (localFnToCNF_length _ _)
          (Nat.pow_le_pow_right (by omega) (Nat.le_trans (filter_reachesInput_le_coneSizeSeq C.seq cut (srcWire C e.1 e.2)) (hcone (srcWire C e.1 e.2)))))
      rw [cutEdgeList_length_eq, hcut] at hchk
      exact Nat.le_trans (Nat.add_le_add hout hchk) (by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]; exact Nat.le_refl _)
    · intro f hf cl hcl
      dsimp [b2ToSigma3] at hf
      rw [List.mem_map] at hf
      rcases hf with ⟨bits, _, rfl⟩
      dsimp [sigma3BranchCNF] at hcl
      rw [List.mem_append] at hcl
      rcases hcl with hcl | hcl
      · exact Nat.le_trans (localFnToCNF_clause_length _ _ cl hcl)
          (Nat.le_trans (filter_reachesInput_le_coneSizeSeq C.seq cut C.out) (hcone C.out))
      · rw [List.mem_flatten] at hcl
        rcases hcl with ⟨cnf, hcnf, hcl_in⟩
        rw [List.mem_map] at hcnf
        rcases hcnf with ⟨e, _, rfl⟩
        exact Nat.le_trans (localFnToCNF_clause_length _ _ cl hcl_in)
          (Nat.le_trans (filter_reachesInput_le_coneSizeSeq C.seq cut (srcWire C e.1 e.2)) (hcone (srcWire C e.1 e.2)))

theorem b2_to_sigma3_valiant {n s k r : Nat} (C : B2Circuit n s)
    (hk : 1 ≤ k) (hr : r ≤ k)
    (hdepth : ∀ v : Fin (n + s), depthNoCut C v < 2 ^ k) :
    ∃ (c : Nat) (S : Sigma3Circuit n),
      k * c ≤ r * (2 * s) ∧
      (∀ x : Fin n → Bool, S.eval x = C.eval x) ∧
      Sigma3Bounded S (2 ^ c) ((c + 1) * 2 ^ (2 ^ (2 ^ (k - r)))) (2 ^ (2 ^ (k - r))) := by
  obtain ⟨cut, hcut, _, hcone⟩ := valiant_depth_and_cone_reduction C hk hr hdepth
  obtain ⟨S, heval, hbound⟩ := b2_to_sigma3_of_cut C cut rfl hcone
  exact ⟨cutSize cut, S, hcut, heval, hbound⟩

end B2Sigma3
