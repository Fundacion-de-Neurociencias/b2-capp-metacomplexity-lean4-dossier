import tc0_capp.B2CircuitDAG
import tc0_capp.B2ValiantDepthReduction
import tc0_capp.B2LinearCAPPSpec
import tc0_capp.B2ValiantSigma3Bridge

namespace ValiantWilliams

open CoResearcher.TC0CAPP.ValiantDepth
open B2CAPP
open B2Sigma3

/-- Update a cut-edge oracle at a single edge `e`. -/
def updateOracle {s : Nat} (α : Fin s × Bool → Bool) (e : Fin s × Bool) (b : Bool) :
    Fin s × Bool → Bool :=
  fun e' => if e' == e then b else α e'

/-- Sum a `Nat`-valued function over all `2^|es|` Boolean assignments to cut edges `es`. -/
def sumOverCutEdges {s : Nat} :
    List (Fin s × Bool) → (Fin s × Bool → Bool) → ((Fin s × Bool → Bool) → Nat) → Nat
  | [], α, f => f α
  | e :: es, α, f =>
      sumOverCutEdges es (updateOracle α e false) f +
      sumOverCutEdges es (updateOracle α e true) f

/-- Canonical ascending list of all candidate cut edges `(g, b)` for `g < s`. -/
def allEdgesAsc (s : Nat) : List (Fin s × Bool) :=
  (List.range s).flatMap fun k =>
    if h : k < s then [(⟨k, h⟩, false), (⟨k, h⟩, true)] else []

/-- Active cut edges `(g, b)` in ascending gate order where `cut (g, b) = true`. -/
def activeCutEdges {s : Nat} (cut : Fin s × Bool → Bool) : List (Fin s × Bool) :=
  (allEdgesAsc s).filter cut

/-- Computable consistency check of cut oracle `α` with `C` on input `x` over `es`. -/
def edgesConsistent {n s : Nat} (C : B2Circuit n s) (cut : Fin s × Bool → Bool)
    (α : Fin s × Bool → Bool) (x : Fin n → Bool) : List (Fin s × Bool) → Bool
  | [] => true
  | (g, b) :: es =>
      (!cut (g, b) || (evalWithCut C cut x α (srcWire C g b) == α (g, b))) &&
      edgesConsistent C cut α x es

/-- Residual evaluation of `C` under cut `cut` and oracle `α`: true iff `α` is cut-consistent and `evalWithCut` outputs `true`. -/
def resEval {n s : Nat} (C : B2Circuit n s) (cut : Fin s × Bool → Bool)
    (α : Fin s × Bool → Bool) (x : Fin n → Bool) : Bool :=
  edgesConsistent C cut α x (activeCutEdges cut) && evalWithCut C cut x α C.out

/-- Exact `#SAT` count of the residual cut-circuit under oracle `α`. -/
def resSatCount {n s : Nat} (C : B2Circuit n s) (cut : Fin s × Bool → Bool)
    (α : Fin s × Bool → Bool) : Nat :=
  sumBoolFn n (fun x => if resEval C cut α x then 1 else 0)

end ValiantWilliams
