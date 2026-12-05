import tc0_capp.ValiantWilliamsBridge
import tc0_capp.WilliamsTransferSpec

namespace WilliamsTransfer

open CoResearcher.TC0CAPP.ValiantDepth
open B2CAPP
open ValiantWilliams

/-- Exact Valiant-Williams global `#SAT` / `CAPP` transfer:
    any `FastResidualCAPP` inhabitant with positive net margin yields `FastGlobalCAPP`. -/
theorem valiant_residual_to_global_capp
    (sFn kFn rFn BFn : Nat → Nat)
    (hk : ∀ n, 1 ≤ kFn n)
    (hrk : ∀ n, rFn n ≤ kFn n)
    (F : FastResidualCAPP sFn kFn rFn BFn) :
    FastGlobalCAPP sFn kFn := by
  intro n C hdepth
  rcases valiant_capp_cost_transfer C (hk n) (hrk n) hdepth with
    ⟨cut, hcut, hd, _, hsat, hcost⟩
  refine ⟨sumOverCutEdges (activeCutEdges cut) (fun _ => false) (fun α => F.solveResidual C cut α),
          sumOverCutEdges (activeCutEdges cut) (fun _ => false) (fun α => F.leavesResidual C cut α),
          ?_, ?_⟩
  · rw [hsat]
    refine sumOverCutEdges_congr_mem (activeCutEdges cut) (fun _ => false)
      (fun α => F.solveResidual C cut α) (fun α => resSatCount C cut α)
      (fun _ => True) trivial (fun _ _ _ _ _ => trivial) ?_
    intro α _
    exact F.sound C cut α hd
  · have hbound := hcost (fun α => F.leavesResidual C cut α) (BFn n) (fun α => F.leaf_bound C cut α hd)
    have hpos := F.net_margin_positive n (cutSize cut) hcut
    exact Nat.lt_of_le_of_lt hbound hpos

/-- Block 1 of `WilliamsExternalHypotheses` discharged unconditionally in pure `Init` Lean 4
    (zero `Mathlib`, zero `sorry`, zero external axioms). -/
theorem zak_nondeterministic_time_hierarchy : NondeterministicTimeHierarchy :=
  fun S t wBound => CoResearcher.TC0CAPP.zak_lazy_nondeterministic_separation S t wBound

/-- Contrapositive Williams circuit lower bound:
    `WilliamsExternalHypotheses ∧ FastResidualCAPP → CircuitLowerBound`.
    Unifies the full chain from `B2CircuitDAG` through `B2ValiantDepthReduction` and
    `ValiantWilliamsBridge` down to the single open frontier type `FastResidualCAPP`,
    discharging Block 1 (`NondeterministicTimeHierarchy`) internally via `Init`. -/
theorem williams_valiant_circuit_lower_bound
    (sFn kFn rFn BFn : Nat → Nat)
    (CircuitLowerBound : Prop)
    (hk : ∀ n, 1 ≤ kFn n)
    (hrk : ∀ n, rFn n ≤ kFn n)
    (H : WilliamsExternalHypotheses sFn kFn CircuitLowerBound)
    (F : FastResidualCAPP sFn kFn rFn BFn) :
    CircuitLowerBound :=
  H.easy_witness_bridge
    (valiant_residual_to_global_capp sFn kFn rFn BFn hk hrk F)
    zak_nondeterministic_time_hierarchy

end WilliamsTransfer
