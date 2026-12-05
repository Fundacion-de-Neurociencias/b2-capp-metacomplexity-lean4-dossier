import tc0_capp.B2CircuitDAG
import tc0_capp.B2ValiantDepthReduction

namespace B2Sigma3

/-- Boolean literal over `Fin n`. `neg = false` is `x_v`; `neg = true` is `!x_v`. -/
structure Literal (n : Nat) where
  var : Fin n
  neg : Bool

def Literal.eval {n : Nat} (l : Literal n) (x : Fin n → Bool) : Bool :=
  if l.neg then !(x l.var) else x l.var

/-- Bottom layer (OR of literals). The empty clause evaluates to `false`. -/
abbrev Clause (n : Nat) := List (Literal n)

def Clause.eval {n : Nat} (cl : Clause n) (x : Fin n → Bool) : Bool :=
  cl.any (fun l => l.eval x)

/-- Middle layer (AND of clauses = CNF). The empty CNF evaluates to `true`. -/
abbrev CNF (n : Nat) := List (Clause n)

def CNF.eval {n : Nat} (f : CNF n) (x : Fin n → Bool) : Bool :=
  f.all (fun cl => cl.eval x)

/-- Top layer (OR of CNFs = genuine Sigma_3 circuit). -/
abbrev Sigma3Circuit (n : Nat) := List (CNF n)

def Sigma3Circuit.eval {n : Nat} (S : Sigma3Circuit n) (x : Fin n → Bool) : Bool :=
  S.any (fun f => f.eval x)

/-- Explicit fan-in bounds for all three layers of a Sigma_3 circuit. -/
def Sigma3Bounded {n : Nat} (S : Sigma3Circuit n) (top mid bot : Nat) : Prop :=
  S.length ≤ top ∧
  (∀ f ∈ S, f.length ≤ mid) ∧
  (∀ f ∈ S, ∀ cl ∈ f, cl.length ≤ bot)

end B2Sigma3
