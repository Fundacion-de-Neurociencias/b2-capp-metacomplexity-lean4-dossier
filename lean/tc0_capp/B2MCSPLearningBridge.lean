-- Pure Init
import tc0_capp.B2CircuitDAG
import tc0_capp.B2MCSPSpec
import tc0_capp.B2MCSPBridge
import tc0_capp.MagnificationContractSpec
import tc0_capp.MagnificationTransfer
import tc0_capp.WilliamsTransfer

/-!
# Self-Referential MCSP ↔ Learning ↔ CAPP ↔ Williams Bridge (Audit-Cycle)

Connects the three certified pure-`Init` pillars (`B2MCSPBridge`, `MagnificationTransfer`,
and `WilliamsTransfer`) without redefining any core type:

1. `small_b2_decider_has_short_kt` (`CONCRETE_DOMAIN_GROUNDED`, `cond = []`):
   Every concrete `B2Circuit (2 ^ n) s` deciding `GapMCSP[s_yes, s_no]` admits a time-bounded
   universal program `KtLe` of bit-length `circuitEncodingBound (2 ^ n) s + Nat.log2 (s + 1)`
   within `s + 1` steps — formalizing the exact code-inspection compression property that fails
   on `LocalOracleB2Circuit` (`local_oracle_gate_cardinality_blowup`).
2. `mcsp_decider_to_fast_global_capp` & `mcsp_decider_via_learning_to_lower_bound`
   (`CONDITIONAL_ON_HYPOTHESES`):
   Types the CIKK/Hirahara/Williams triangle `MCSP Decider → Learner → FastResidualCAPP →
   FastGlobalCAPP → CircuitLowerBound` directly onto `WilliamsTransfer.williams_valiant_circuit_lower_bound`.
-/

namespace CoResearcher.TC0CAPP.MCSPLearning

open CoResearcher.TC0CAPP
open CoResearcher.TC0CAPP.MCSP
open CoResearcher.TC0CAPP.Magnification
open WilliamsTransfer

/-- Concrete family of small `B_2` circuits deciding `GapMCSP[sYesFn n, sNoFn n]` with size `sDecFn n`. -/
structure SmallGapMCSPDeciderFamily (sYesFn sNoFn sDecFn : Nat → Nat) : Type where
  decider : ∀ n : Nat, B2Circuit (2 ^ n) (sDecFn n)
  decides : ∀ n : Nat, DecidesGapMCSP n (sYesFn n) (sNoFn n) (sDecFn n) (decider n)

/-- Unconditional code-inspection compression theorem (`CONCRETE_DOMAIN_GROUNDED`, `cond = []`):
    every concrete `B_2` circuit `D` deciding `GapMCSP[s_yes, s_no]` induces a short `KtLe`
    description of its own truth table via `B2MCSPBridge.inMCSP_implies_kt_le`.
    This non-local code-compression step is precisely what breaks under `LocalOracleB2Circuit`. -/
theorem small_b2_decider_has_short_kt
    {n s_yes s_no s_dec : Nat}
    (D : B2Circuit (2 ^ n) s_dec)
    (_hDec : DecidesGapMCSP n s_yes s_no s_dec D) :
    KtLe (s_dec + 1) (circuitEncodingBound (2 ^ n) s_dec + Nat.log2 (s_dec + 1)) (truthTable D) :=
  inMCSP_implies_kt_le (truthTable D) ⟨D, rfl⟩

/-- Uniform family version of `small_b2_decider_has_short_kt` (`cond = []`). -/
theorem small_b2_decider_family_has_short_kt
    {sYesFn sNoFn sDecFn : Nat → Nat}
    (F : SmallGapMCSPDeciderFamily sYesFn sNoFn sDecFn) (n : Nat) :
    KtLe (sDecFn n + 1)
      (circuitEncodingBound (2 ^ n) (sDecFn n) + Nat.log2 (sDecFn n + 1))
      (truthTable (F.decider n)) :=
  small_b2_decider_has_short_kt (F.decider n) (F.decides n)

/-- Abstract circuit-learning witness produced by CIKK-style MCSP-to-Learning inversion. -/
structure CircuitLearner (sFn : Nat → Nat) : Type where
  learn : ∀ {n : Nat}, (Fin (2 ^ n) → Bool) → B2Circuit n (sFn n)
  sound_on_small : ∀ {n : Nat} (tt : Fin (2 ^ n) → Bool),
    InMCSP n (sFn n) tt → truthTable (learn tt) = tt

/-- External CIKK (Carmosino-Impagliazzo-Kabanets-Kolokolova) hypothesis:
    a small `B_2` decider family for `GapMCSP` (with its certified short `Kt` code) yields
    a `CircuitLearner` for `B_2` circuits of size `sFn`. -/
structure MCSPLearnerExternalHypotheses
    (sYesFn sNoFn sDecFn sFn : Nat → Nat) : Type where
  cikk_inversion :
    (F : SmallGapMCSPDeciderFamily sYesFn sNoFn sDecFn) →
    (∀ n, KtLe (sDecFn n + 1)
      (circuitEncodingBound (2 ^ n) (sDecFn n) + Nat.log2 (sDecFn n + 1))
      (truthTable (F.decider n))) →
    CircuitLearner sFn

/-- External Learner-to-CAPP hypothesis:
    a `CircuitLearner` for `sFn` yields a `FastResidualCAPP` inhabitant for `WilliamsTransfer`. -/
structure LearnerToCAPPExternalHypotheses
    (sFn kFn rFn BFn : Nat → Nat) : Type where
  learner_to_residual_capp : CircuitLearner sFn → FastResidualCAPP sFn kFn rFn BFn

/-- Conditional bridge (`CONDITIONAL_ON_HYPOTHESES`):
    a small `B_2` `GapMCSP` decider family yields `FastGlobalCAPP sFn kFn` via code-inspection
    `Kt` compression, CIKK learning, and `WilliamsTransfer.valiant_residual_to_global_capp`. -/
theorem mcsp_decider_to_fast_global_capp
    (sYesFn sNoFn sDecFn sFn kFn rFn BFn : Nat → Nat)
    (hk : ∀ n, 1 ≤ kFn n)
    (hrk : ∀ n, rFn n ≤ kFn n)
    (Hcikk : MCSPLearnerExternalHypotheses sYesFn sNoFn sDecFn sFn)
    (Hcapp : LearnerToCAPPExternalHypotheses sFn kFn rFn BFn)
    (F : SmallGapMCSPDeciderFamily sYesFn sNoFn sDecFn) :
    FastGlobalCAPP sFn kFn :=
  valiant_residual_to_global_capp sFn kFn rFn BFn hk hrk
    (Hcapp.learner_to_residual_capp
      (Hcikk.cikk_inversion F (small_b2_decider_family_has_short_kt F)))

/-- Full self-referential triangle (`CONDITIONAL_ON_HYPOTHESES`):
    `SmallGapMCSPDeciderFamily → CircuitLearner → FastResidualCAPP → CircuitLowerBound`
    coupled directly to `WilliamsTransfer.williams_valiant_circuit_lower_bound`
    (which discharges `NondeterministicTimeHierarchy` internally in pure `Init`). -/
theorem mcsp_decider_via_learning_to_lower_bound
    (sYesFn sNoFn sDecFn sFn kFn rFn BFn : Nat → Nat)
    (CircuitLowerBound : Prop)
    (hk : ∀ n, 1 ≤ kFn n)
    (hrk : ∀ n, rFn n ≤ kFn n)
    (Hcikk : MCSPLearnerExternalHypotheses sYesFn sNoFn sDecFn sFn)
    (Hcapp : LearnerToCAPPExternalHypotheses sFn kFn rFn BFn)
    (Hw : WilliamsExternalHypotheses sFn kFn CircuitLowerBound)
    (F : SmallGapMCSPDeciderFamily sYesFn sNoFn sDecFn) :
    CircuitLowerBound :=
  williams_valiant_circuit_lower_bound sFn kFn rFn BFn CircuitLowerBound hk hrk Hw
    (Hcapp.learner_to_residual_capp
      (Hcikk.cikk_inversion F (small_b2_decider_family_has_short_kt F)))

end CoResearcher.TC0CAPP.MCSPLearning
