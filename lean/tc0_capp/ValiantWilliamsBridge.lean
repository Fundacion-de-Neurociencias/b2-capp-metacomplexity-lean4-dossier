import tc0_capp.B2CircuitDAG
import tc0_capp.B2ValiantDepthReduction
import tc0_capp.B2LinearCAPPSpec
import tc0_capp.B2ValiantSigma3Bridge
import tc0_capp.ValiantWilliamsContractSpec

namespace ValiantWilliams

open CoResearcher.TC0CAPP.ValiantDepth
open B2CAPP
open B2Sigma3

theorem sumBoolFn_add : ∀ (n : Nat) (f g : (Fin n → Bool) → Nat),
    sumBoolFn n (fun x => f x + g x) = sumBoolFn n f + sumBoolFn n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    dsimp [sumBoolFn]
    rw [sumBoolFn_add n (fun x => f (boolCons false x)) (fun x => g (boolCons false x))]
    rw [sumBoolFn_add n (fun x => f (boolCons true x)) (fun x => g (boolCons true x))]
    omega

theorem sumOverCutEdges_sumBoolFn {s : Nat} :
    ∀ (es : List (Fin s × Bool)) (α : Fin s × Bool → Bool)
      (n : Nat) (g : (Fin s × Bool → Bool) → (Fin n → Bool) → Nat),
      sumOverCutEdges es α (fun α' => sumBoolFn n (g α')) =
        sumBoolFn n (fun x => sumOverCutEdges es α (fun α' => g α' x))
  | [], _, _, _ => rfl
  | e :: es, α, n, g => by
    dsimp [sumOverCutEdges]
    rw [sumOverCutEdges_sumBoolFn es (updateOracle α e false) n g]
    rw [sumOverCutEdges_sumBoolFn es (updateOracle α e true) n g]
    rw [← sumBoolFn_add n]

theorem sumOverCutEdges_bound {s : Nat} :
    ∀ (es : List (Fin s × Bool)) (α : Fin s × Bool → Bool)
      (cost : (Fin s × Bool → Bool) → Nat) (B : Nat),
      (∀ α', cost α' ≤ B) →
      sumOverCutEdges es α cost ≤ 2 ^ es.length * B
  | [], α, cost, B, hB => by
    dsimp [sumOverCutEdges]
    simpa using hB α
  | e :: es, α, cost, B, hB => by
    dsimp [sumOverCutEdges]
    have h0 := sumOverCutEdges_bound es (updateOracle α e false) cost B hB
    have h1 := sumOverCutEdges_bound es (updateOracle α e true) cost B hB
    calc
      sumOverCutEdges es (updateOracle α e false) cost +
          sumOverCutEdges es (updateOracle α e true) cost
        ≤ 2 ^ es.length * B + 2 ^ es.length * B := Nat.add_le_add h0 h1
      _ = 2 ^ (e :: es).length * B := by
        simp [Nat.pow_succ]; rw [Nat.mul_right_comm, ← Nat.two_mul, Nat.mul_comm]

theorem sumOverCutEdges_zero {s : Nat} :
    ∀ (es : List (Fin s × Bool)) (α : Fin s × Bool → Bool)
      (f : (Fin s × Bool → Bool) → Nat),
      (∀ α', f α' = 0) →
      sumOverCutEdges es α f = 0
  | [], α, f, hf => hf α
  | e :: es, α, f, hf => by
    dsimp [sumOverCutEdges]
    rw [sumOverCutEdges_zero es (updateOracle α e false) f hf]
    rw [sumOverCutEdges_zero es (updateOracle α e true) f hf]

theorem sumOverCutEdges_congr_mem {s : Nat} :
    ∀ (es : List (Fin s × Bool)) (α : Fin s × Bool → Bool)
      (f g : (Fin s × Bool → Bool) → Nat)
      (P : (Fin s × Bool → Bool) → Prop),
      P α →
      (∀ α' e b, e ∈ es → P α' → P (updateOracle α' e b)) →
      (∀ α', P α' → f α' = g α') →
      sumOverCutEdges es α f = sumOverCutEdges es α g
  | [], α, f, g, P, hP, _, hfg => hfg α hP
  | e :: es, α, f, g, P, hP, hupd, hfg => by
    dsimp [sumOverCutEdges]
    have hupd_tail : ∀ α' e' b', e' ∈ es → P α' → P (updateOracle α' e' b') :=
      fun α' e' b' he' hP' => hupd α' e' b' (List.mem_cons_of_mem _ he') hP'
    rw [sumOverCutEdges_congr_mem es (updateOracle α e false) f g P
      (hupd α e false List.mem_cons_self hP) hupd_tail hfg]
    rw [sumOverCutEdges_congr_mem es (updateOracle α e true) f g P
      (hupd α e true List.mem_cons_self hP) hupd_tail hfg]

theorem updateOracle_self {s : Nat} (α : Fin s × Bool → Bool) (e : Fin s × Bool) (b : Bool) :
    updateOracle α e b e = b := by
  simp [updateOracle]

theorem updateOracle_ne {s : Nat} (α : Fin s × Bool → Bool) {e e' : Fin s × Bool} (b : Bool)
    (hne : e' ≠ e) : updateOracle α e b e' = α e' := by
  simp [updateOracle, hne]

theorem evalWithCutSeq_agree_lt :
    ∀ {n s : Nat} (seq : B2WireSeq n s) (cut : Fin s × Bool → Bool)
      (x : Fin n → Bool) (α₁ α₂ : Fin s × Bool → Bool) (k : Nat),
      (∀ (g : Fin s) (b : Bool), cut (g, b) = true → g.val < k → α₁ (g, b) = α₂ (g, b)) →
      ∀ (w : Fin (n + s)), w.val < n + k →
        evalWithCutSeq seq cut x α₁ w = evalWithCutSeq seq cut x α₂ w
  | _, 0, .nil _, _, _, _, _, _, _, _, _ => rfl
  | n, s + 1, .cons prev gate, cut, x, α₁, α₂, k, hagree, w, hw => by
    by_cases hlt : w.val < n + s
    · simp only [evalWithCutSeq, hlt, ↓reduceDIte]
      apply evalWithCutSeq_agree_lt prev (shiftCut cut) x (shiftCut α₁) (shiftCut α₂) k
      · intro g b hc hg
        exact hagree ⟨g.val, by omega⟩ b hc hg
      · omega
    · simp only [evalWithCutSeq, hlt, ↓reduceDIte]
      have hsk : s < k := by have := w.isLt; omega
      have hL : (if cut (⟨s, Nat.lt_succ_self s⟩, false) then α₁ (⟨s, Nat.lt_succ_self s⟩, false)
          else evalWithCutSeq prev (shiftCut cut) x (shiftCut α₁) gate.left) =
          (if cut (⟨s, Nat.lt_succ_self s⟩, false) then α₂ (⟨s, Nat.lt_succ_self s⟩, false)
          else evalWithCutSeq prev (shiftCut cut) x (shiftCut α₂) gate.left) := by
        cases hc : cut (⟨s, Nat.lt_succ_self s⟩, false)
        · apply evalWithCutSeq_agree_lt prev (shiftCut cut) x (shiftCut α₁) (shiftCut α₂) k
          · intro g b hcg hg; exact hagree ⟨g.val, by omega⟩ b hcg hg
          · have := gate.left.isLt; omega
        · exact hagree ⟨s, Nat.lt_succ_self s⟩ false hc hsk
      have hR : (if cut (⟨s, Nat.lt_succ_self s⟩, true) then α₁ (⟨s, Nat.lt_succ_self s⟩, true)
          else evalWithCutSeq prev (shiftCut cut) x (shiftCut α₁) gate.right) =
          (if cut (⟨s, Nat.lt_succ_self s⟩, true) then α₂ (⟨s, Nat.lt_succ_self s⟩, true)
          else evalWithCutSeq prev (shiftCut cut) x (shiftCut α₂) gate.right) := by
        cases hc : cut (⟨s, Nat.lt_succ_self s⟩, true)
        · apply evalWithCutSeq_agree_lt prev (shiftCut cut) x (shiftCut α₁) (shiftCut α₂) k
          · intro g b hcg hg; exact hagree ⟨g.val, by omega⟩ b hcg hg
          · have := gate.right.isLt; omega
        · exact hagree ⟨s, Nat.lt_succ_self s⟩ true hc hsk
      rw [hL, hR]

def edgeKey {s : Nat} (e : Fin s × Bool) : Nat :=
  2 * e.1.val + (if e.2 then 1 else 0)

theorem edgeKey_inj {s : Nat} {a b : Fin s × Bool} (h : edgeKey a = edgeKey b) : a = b := by
  rcases a with ⟨⟨ga, hga⟩, ba⟩
  rcases b with ⟨⟨gb, hgb⟩, bb⟩
  simp only [edgeKey] at h
  cases ba <;> cases bb <;> simp at h
  · have : ga = gb := by omega
    subst this; rfl
  · omega
  · omega
  · have : ga = gb := by omega
    subst this; rfl

theorem pairwise_range (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, fun a ha b hb => ?_⟩
    rw [List.mem_range] at ha
    rw [List.mem_singleton] at hb
    omega

theorem allEdgesAsc_pairwise (s : Nat) :
    (allEdgesAsc s).Pairwise (fun a b => edgeKey a < edgeKey b) := by
  unfold allEdgesAsc
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro k _
    by_cases hk : k < s
    · simp [hk, edgeKey]
    · simp [hk]
  · refine List.Pairwise.imp_of_mem ?_ (pairwise_range s)
    intro k₁ k₂ hk₁ hk₂ hlt a ha b hb
    rw [List.mem_range] at hk₁ hk₂
    simp only [hk₁, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at ha
    simp only [hk₂, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [edgeKey] <;> omega

theorem activeCutEdges_pairwise {s : Nat} (cut : Fin s × Bool → Bool) :
    (activeCutEdges cut).Pairwise (fun a b => edgeKey a < edgeKey b) :=
  (allEdgesAsc_pairwise s).filter _

theorem mem_activeCutEdges {s : Nat} (cut : Fin s × Bool → Bool) (e : Fin s × Bool) :
    e ∈ activeCutEdges cut ↔ cut e = true := by
  unfold activeCutEdges allEdgesAsc
  rw [List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨_, hcut⟩; exact hcut
  · intro hcut
    refine ⟨⟨e.1.val, List.mem_range.mpr e.1.isLt, ?_⟩, hcut⟩
    simp only [e.1.isLt, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false]
    cases hb : e.2
    · left; ext <;> simp [hb]
    · right; ext <;> simp [hb]

theorem activeCutEdges_length_aux {s : Nat} (cut : Fin s × Bool → Bool) :
    ∀ (m : Nat) (hm : m ≤ s),
      (((List.range m).flatMap (fun k =>
        if h : k < s then [(⟨k, h⟩, false), (⟨k, h⟩, true)] else [])).filter cut).length =
        cutSizeAux cut m hm
  | 0, _ => by simp [cutSizeAux]
  | m + 1, hm => by
    rw [List.range_succ, List.flatMap_append, List.filter_append, List.length_append]
    have hm' : m < s := hm
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hm', ↓reduceDIte]
    rw [activeCutEdges_length_aux cut m (by omega)]
    dsimp [cutSizeAux]
    cases h0 : cut (⟨m, hm'⟩, false) <;> cases h1 : cut (⟨m, hm'⟩, true) <;>
      simp [List.filter_cons, h0, h1] <;> omega

theorem activeCutEdges_length {s : Nat} (cut : Fin s × Bool → Bool) :
    (activeCutEdges cut).length = cutSize cut :=
  activeCutEdges_length_aux cut s (Nat.le_refl s)

theorem evalWithCutSeq_trueOracle :
    ∀ {n s : Nat} (seq : B2WireSeq n s) (cut : Fin s × Bool → Bool)
      (x : Fin n → Bool) (v : Fin (n + s)),
      evalWithCutSeq seq cut x (trueOracle seq x) v = evalWireSeq seq x v
  | _, 0, .nil _, _, _, _ => rfl
  | n, s + 1, .cons prev gate, cut, x, v => by
    by_cases hlt : v.val < n + s
    · simp only [evalWithCutSeq, evalWireSeq, hlt, ↓reduceDIte]
      have hshift : shiftCut (trueOracle (.cons prev gate) x) = trueOracle prev x := by
        funext ⟨g, b⟩
        have hg : g.val < s := g.isLt
        have hw : (if b then (gateAt prev g).right else (gateAt prev g).left).val < n + s := by
          cases b
          · exact Nat.lt_trans (gateAt prev g).left.isLt (by omega)
          · exact Nat.lt_trans (gateAt prev g).right.isLt (by omega)
        simp [shiftCut, trueOracle, gateAt, hg, evalWireSeq, hw]
      rw [hshift]
      exact evalWithCutSeq_trueOracle prev (shiftCut cut) x ⟨v.val, hlt⟩
    · simp only [evalWithCutSeq, evalWireSeq, hlt, ↓reduceDIte]
      have hshift : shiftCut (trueOracle (.cons prev gate) x) = trueOracle prev x := by
        funext ⟨g, b⟩
        have hg : g.val < s := g.isLt
        have hw : (if b then (gateAt prev g).right else (gateAt prev g).left).val < n + s := by
          cases b
          · exact Nat.lt_trans (gateAt prev g).left.isLt (by omega)
          · exact Nat.lt_trans (gateAt prev g).right.isLt (by omega)
        simp [shiftCut, trueOracle, gateAt, hg, evalWireSeq, hw]
      have hL : (if cut (⟨s, Nat.lt_succ_self s⟩, false) then trueOracle (.cons prev gate) x (⟨s, Nat.lt_succ_self s⟩, false)
          else evalWithCutSeq prev (shiftCut cut) x (shiftCut (trueOracle (.cons prev gate) x)) gate.left) =
          evalWireSeq prev x gate.left := by
        cases hc : cut (⟨s, Nat.lt_succ_self s⟩, false)
        · rw [hshift]; exact evalWithCutSeq_trueOracle prev (shiftCut cut) x gate.left
        · have hw : gate.left.val < n + s := gate.left.isLt
          simp [trueOracle, gateAt, evalWireSeq, hw]
      have hR : (if cut (⟨s, Nat.lt_succ_self s⟩, true) then trueOracle (.cons prev gate) x (⟨s, Nat.lt_succ_self s⟩, true)
          else evalWithCutSeq prev (shiftCut cut) x (shiftCut (trueOracle (.cons prev gate) x)) gate.right) =
          evalWireSeq prev x gate.right := by
        cases hc : cut (⟨s, Nat.lt_succ_self s⟩, true)
        · rw [hshift]; exact evalWithCutSeq_trueOracle prev (shiftCut cut) x gate.right
        · have hw : gate.right.val < n + s := gate.right.isLt
          simp [trueOracle, gateAt, evalWireSeq, hw]
      rw [hL, hR]

theorem trueOracle_eq_trueWireOracle {n s : Nat} (C : B2Circuit n s) (x : Fin n → Bool)
    (g : Fin s) (b : Bool) :
    trueOracle C.seq x (g, b) = trueWireOracle C x (g, b) := by
  rw [trueOracle_eq_evalWireSeq C.seq x g b]
  rfl

theorem sumOverCutEdges_resEval_aux {n s : Nat} (C : B2Circuit n s)
    (cut : Fin s × Bool → Bool) (x : Fin n → Bool) :
    ∀ (es : List (Fin s × Bool)) (α : Fin s × Bool → Bool),
      es.Pairwise (fun a b => edgeKey a < edgeKey b) →
      (∀ e ∈ es, cut e = true) →
      (∀ e, cut e = true → e ∉ es → α e = trueWireOracle C x e) →
      sumOverCutEdges es α (fun α' =>
        if edgesConsistent C cut α' x es && evalWithCut C cut x α' C.out then 1 else 0) =
        if C.eval x then 1 else 0
  | [], α, _, _, hagree => by
    dsimp [sumOverCutEdges, edgesConsistent]
    have ha : ∀ (g : Fin s) (b : Bool), cut (g, b) = true → g.val < s →
        α (g, b) = trueOracle C.seq x (g, b) :=
      fun g b hc _ => by
        rw [trueOracle_eq_trueWireOracle C x g b]
        exact hagree (g, b) hc (by simp)
    have heval : evalWithCut C cut x α C.out = C.eval x := by
      unfold evalWithCut
      rw [evalWithCutSeq_agree_lt C.seq cut x α (trueOracle C.seq x) s ha C.out C.out.isLt]
      exact evalWithCutSeq_trueOracle C.seq cut x C.out
    simp [heval]
  | (g, b) :: es, α, hpw, hmem, hagree => by
    dsimp [sumOverCutEdges]
    have hpw_tail : es.Pairwise (fun a b => edgeKey a < edgeKey b) := hpw.tail
    have hmem_gb : cut (g, b) = true := hmem (g, b) List.mem_cons_self
    have hmem_tail : ∀ e ∈ es, cut e = true := fun e he => hmem e (List.mem_cons_of_mem _ he)
    have hnotmem_gb : (g, b) ∉ es := by
      intro hm
      have h := List.rel_of_pairwise_cons hpw hm
      omega
    have hlt_es : ∀ e' ∈ es, g.val ≤ e'.1.val := by
      rintro ⟨g', b'⟩ he'
      have h := List.rel_of_pairwise_cons hpw he'
      cases b <;> cases b' <;> simp [edgeKey] at h <;> dsimp <;> omega
    have hsrc_lt : (srcWire C g b).val < n + g.val := by
      dsimp [srcWire]
      cases b
      · exact (gateAt C.seq g).left.isLt
      · exact (gateAt C.seq g).right.isLt
    have heval_src : ∀ (α' : Fin s × Bool → Bool),
        (∀ (g' : Fin s) (b' : Bool), cut (g', b') = true → g'.val < g.val →
          α' (g', b') = trueWireOracle C x (g', b')) →
        evalWithCut C cut x α' (srcWire C g b) = trueWireOracle C x (g, b) := by
      intro α' hlt
      unfold evalWithCut
      have hlt' : ∀ (g' : Fin s) (b' : Bool), cut (g', b') = true → g'.val < g.val →
          α' (g', b') = trueOracle C.seq x (g', b') := by
        intro g' b' hc' hg'
        rw [trueOracle_eq_trueWireOracle C x g' b']
        exact hlt g' b' hc' hg'
      rw [evalWithCutSeq_agree_lt C.seq cut x α' (trueOracle C.seq x) g.val hlt' (srcWire C g b) hsrc_lt]
      rw [evalWithCutSeq_trueOracle C.seq cut x (srcWire C g b)]
      rfl
    have h_branch : ∀ (b0 : Bool),
        (∀ (g' : Fin s) (b' : Bool), cut (g', b') = true → g'.val < g.val →
          updateOracle α (g, b) b0 (g', b') = trueWireOracle C x (g', b')) := by
      intro b0 g' b' hc' hg'
      have hne : (g', b') ≠ (g, b) := by
        intro heq
        have := congrArg (fun p => p.1.val) heq
        dsimp at this
        omega
      rw [updateOracle_ne α b0 hne]
      apply hagree (g', b') hc'
      intro hm
      rcases List.mem_cons.mp hm with heq | hm_es
      · exact hne heq
      · have hle := hlt_es (g', b') hm_es
        dsimp at hle
        omega
    have h_const_lt : ∀ (b0 : Bool) (α' : Fin s × Bool → Bool),
        (∀ (g' : Fin s) (b' : Bool), cut (g', b') = true → g'.val < g.val →
          α' (g', b') = updateOracle α (g, b) b0 (g', b')) →
        α' (g, b) = b0 →
        edgesConsistent C cut α' x ((g, b) :: es) =
          ((b0 == trueWireOracle C x (g, b)) && edgesConsistent C cut α' x es) := by
      intro b0 α' hlt' hval
      have hlt_true : ∀ (g' : Fin s) (b' : Bool), cut (g', b') = true → g'.val < g.val →
          α' (g', b') = trueWireOracle C x (g', b') := by
        intro g' b' hc' hg'
        rw [hlt' g' b' hc' hg', h_branch b0 g' b' hc' hg']
      have hsrc := heval_src α' hlt_true
      dsimp [edgesConsistent]
      rw [hmem_gb, hsrc, hval]
      simp [Bool.beq_comm]
    let Inv (b0 : Bool) (α' : Fin s × Bool → Bool) : Prop :=
      (∀ (g' : Fin s) (b' : Bool), cut (g', b') = true → g'.val < g.val →
        α' (g', b') = updateOracle α (g, b) b0 (g', b')) ∧
      α' (g, b) = b0
    have hInv0 : ∀ b0, Inv b0 (updateOracle α (g, b) b0) := fun b0 =>
      ⟨fun _ _ _ _ => rfl, updateOracle_self α (g, b) b0⟩
    have hInvUpd : ∀ b0 α' e b', e ∈ es → Inv b0 α' → Inv b0 (updateOracle α' e b') := by
      intro b0 α' e b' he ⟨hlt', hgb'⟩
      have hge := hlt_es e he
      have hne : e ≠ (g, b) := fun h => by subst h; exact hnotmem_gb he
      refine ⟨?_, ?_⟩
      · intro g' b'' hc' hg'
        have hne' : (g', b'') ≠ e := fun h => by subst h; dsimp at hge; omega
        rw [updateOracle_ne α' b' hne']
        exact hlt' g' b'' hc' hg'
      · rw [updateOracle_ne α' b' hne.symm]
        exact hgb'
    have hstep_b : ∀ b0 : Bool,
        sumOverCutEdges es (updateOracle α (g, b) b0) (fun α' =>
          if edgesConsistent C cut α' x ((g, b) :: es) && evalWithCut C cut x α' C.out then 1 else 0) =
        if b0 == trueWireOracle C x (g, b) then (if C.eval x then 1 else 0) else 0 := by
      intro b0
      by_cases heq : b0 = trueWireOracle C x (g, b)
      · subst heq
        have hagree_es : ∀ e, cut e = true → e ∉ es →
            updateOracle α (g, b) (trueWireOracle C x (g, b)) e = trueWireOracle C x e := by
          intro e hc he
          by_cases hgb : e = (g, b)
          · subst hgb; exact updateOracle_self α (g, b) _
          · rw [updateOracle_ne α _ hgb]
            exact hagree e hc (fun hm => by rcases List.mem_cons.mp hm with h1 | h2; exact hgb h1; exact he h2)
        have hcongr : sumOverCutEdges es (updateOracle α (g, b) (trueWireOracle C x (g, b)))
            (fun α' => if edgesConsistent C cut α' x ((g, b) :: es) && evalWithCut C cut x α' C.out then 1 else 0) =
            sumOverCutEdges es (updateOracle α (g, b) (trueWireOracle C x (g, b)))
            (fun α' => if edgesConsistent C cut α' x es && evalWithCut C cut x α' C.out then 1 else 0) := by
          refine sumOverCutEdges_congr_mem es _ _ _ (Inv (trueWireOracle C x (g, b)))
            (hInv0 _) (hInvUpd _) ?_
          intro α' ⟨hlt', hgb'⟩
          have hc := h_const_lt (trueWireOracle C x (g, b)) α' hlt' hgb'
          simp [hc]
        rw [hcongr, sumOverCutEdges_resEval_aux C cut x es _ hpw_tail hmem_tail hagree_es]
        simp
      · have hcongr : sumOverCutEdges es (updateOracle α (g, b) b0)
            (fun α' => if edgesConsistent C cut α' x ((g, b) :: es) && evalWithCut C cut x α' C.out then 1 else 0) =
            sumOverCutEdges es (updateOracle α (g, b) b0) (fun _ => 0) := by
          refine sumOverCutEdges_congr_mem es _ _ _ (Inv b0) (hInv0 b0) (hInvUpd b0) ?_
          intro α' ⟨hlt', hgb'⟩
          have hc := h_const_lt b0 α' hlt' hgb'
          have hbeq : (b0 == trueWireOracle C x (g, b)) = false := by
            cases b0 <;> cases htw : trueWireOracle C x (g, b) <;> simp_all
          simp [hc, hbeq]
        rw [hcongr, sumOverCutEdges_zero es _ _ (fun _ => rfl)]
        have hbeq : (b0 == trueWireOracle C x (g, b)) = false := by
          cases b0 <;> cases htw : trueWireOracle C x (g, b) <;> simp_all
        simp [hbeq]
    rw [hstep_b false, hstep_b true]
    cases htw : trueWireOracle C x (g, b) <;> simp

/-- Convert `ValiantDepth.B2WireSeq` to `CoResearcher.TC0CAPP.B2WireSeq`. -/
def toDagWireSeq {n : Nat} : ∀ {s : Nat}, B2WireSeq n s → CoResearcher.TC0CAPP.B2WireSeq n s
  | _, .nil _ => .nil n
  | _, .cons prev g => .cons (toDagWireSeq prev) ⟨g.op, g.left, g.right⟩

/-- Convert `ValiantDepth.B2Circuit` to `CoResearcher.TC0CAPP.B2Circuit`. -/
def toDagCircuit {n s : Nat} (C : B2Circuit n s) : CoResearcher.TC0CAPP.B2Circuit n s :=
  ⟨toDagWireSeq C.seq, C.out⟩

theorem evalWireSeq_toDag {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s) (x : Fin n → Bool) (w : Fin (n + s)),
      CoResearcher.TC0CAPP.evalWireSeq (toDagWireSeq seq) x w = evalWireSeq seq x w
  | 0, .nil _, _, _ => rfl
  | s + 1, .cons prev g, x, w => by
    by_cases h : w.val < n + s
    · simp only [CoResearcher.TC0CAPP.evalWireSeq, evalWireSeq, toDagWireSeq, h, ↓reduceDIte]
      exact evalWireSeq_toDag prev x ⟨w.val, h⟩
    · simp only [CoResearcher.TC0CAPP.evalWireSeq, evalWireSeq, toDagWireSeq, h, ↓reduceDIte]
      rw [evalWireSeq_toDag prev x g.left, evalWireSeq_toDag prev x g.right]

theorem eval_toDagCircuit {n s : Nat} (C : B2Circuit n s) (x : Fin n → Bool) :
    (toDagCircuit C).eval x = C.eval x :=
  evalWireSeq_toDag C.seq x C.out

/-- Exact decomposition of `satCount (toDagCircuit C)` into the sum of `resSatCount` over all `2^(cutSize cut)` cut-oracle branches. -/
theorem satCount_eq_sum_resSatCount {n s : Nat} (C : B2Circuit n s)
    (cut : Fin s × Bool → Bool) :
    satCount (toDagCircuit C) =
      sumOverCutEdges (activeCutEdges cut) (fun _ => false) (fun α => resSatCount C cut α) := by
  unfold resSatCount resEval satCount
  rw [sumOverCutEdges_sumBoolFn]
  congr 1
  funext x
  rw [eval_toDagCircuit C x]
  exact (sumOverCutEdges_resEval_aux C cut x (activeCutEdges cut) (fun _ => false)
    (activeCutEdges_pairwise cut)
    (fun e he => (mem_activeCutEdges cut e).mp he)
    (fun e hc hnot => False.elim (hnot ((mem_activeCutEdges cut e).mpr hc)))).symm

/-- Valiant-Williams CAPP cost-transfer theorem: combines `valiant_depth_and_cone_reduction`
    with exact residual `#SAT` decomposition and `2^(cutSize cut) * B` total cost bound. -/
theorem valiant_capp_cost_transfer {n s k r : Nat} (C : B2Circuit n s)
    (hk : 1 ≤ k) (hrk : r ≤ k) (hdepth : ∀ v, depthNoCut C v < 2 ^ k) :
    ∃ cut : Fin s × Bool → Bool,
      k * cutSize cut ≤ r * (2 * s) ∧
      (∀ v, depthWithCut C cut v < 2 ^ (k - r)) ∧
      (∀ v, coneSize C cut v ≤ 2 ^ 2 ^ (k - r)) ∧
      satCount (toDagCircuit C) =
        sumOverCutEdges (activeCutEdges cut) (fun _ => false) (fun α => resSatCount C cut α) ∧
      (∀ (resCost : (Fin s × Bool → Bool) → Nat) (B : Nat),
        (∀ α, resCost α ≤ B) →
        sumOverCutEdges (activeCutEdges cut) (fun _ => false) resCost ≤ 2 ^ cutSize cut * B) := by
  rcases valiant_depth_and_cone_reduction C hk hrk hdepth with ⟨cut, hcut, hd, hc⟩
  refine ⟨cut, hcut, hd, hc, satCount_eq_sum_resSatCount C cut, ?_⟩
  intro resCost B hB
  rw [← activeCutEdges_length cut]
  exact sumOverCutEdges_bound (activeCutEdges cut) (fun _ => false) resCost B hB

end ValiantWilliams
