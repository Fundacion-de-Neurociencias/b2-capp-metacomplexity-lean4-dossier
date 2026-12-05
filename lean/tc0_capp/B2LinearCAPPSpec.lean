import tc0_capp.B2CircuitDAG

namespace B2CAPP
open CoResearcher.TC0CAPP

/-- Prepend a Boolean bit `b` to `x : Fin n → Bool` using `Init`'s `Fin.cases`. -/
def boolCons {n : Nat} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cases b x

@[simp] theorem boolCons_zero {n : Nat} (b : Bool) (x : Fin n → Bool) :
    boolCons b x 0 = b := rfl

@[simp] theorem boolCons_succ {n : Nat} (b : Bool) (x : Fin n → Bool) (i : Fin n) :
    boolCons b x i.succ = x i := rfl

/-- Exact sum of a `Nat`-valued function over `{0, 1}^n` in pure `Init`. -/
def sumBoolFn : (n : Nat) → ((Fin n → Bool) → Nat) → Nat
  | 0, h     => h (fun i => Fin.elim0 i)
  | n + 1, h =>
      sumBoolFn n (fun x => h (boolCons false x)) +
      sumBoolFn n (fun x => h (boolCons true x))

/-- Exact `#SAT` count of a `B2Circuit` over all `2^n` inputs. -/
def satCount {n s : Nat} (C : B2Circuit n s) : Nat :=
  sumBoolFn n (fun x => if C.eval x then 1 else 0)

structure CountResult where
  count  : Nat
  leaves : Nat

/-- Exact `CAPP` criterion (rational threshold `p/q` without floats): `Pr[C(x)=1] >= p/q`. -/
def acceptanceAtLeast {n s : Nat} (C : B2Circuit n s) (p q : Nat) : Prop :=
  p * (2 ^ n) ≤ q * satCount C

end B2CAPP
