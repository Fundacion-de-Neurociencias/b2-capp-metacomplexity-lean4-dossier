-- Pure Init
import tc0_capp.B2CircuitDAG

/-!
# Concrete B_2 MCSP, GapMCSP, and Time-Bounded Kolmogorov Complexity `Kt` Specification (Audit-Cycle)

Couples directly to the certified `B2Circuit n s` DAG semantics in `tc0_capp.B2CircuitDAG`
(zero `Mathlib`, zero duplication):
- `indexToInput`: exact binary bit-extraction `Fin (2 ^ n) → (Fin n → Bool)`.
- `truthTable`: exact `2^n`-bit truth table induced by `C : B2Circuit n s`.
- `InMCSP n s tt`: concrete membership predicate `∃ C : B2Circuit n s, truthTable C = tt`.
- `GapMCSPYes` / `GapMCSPNo` / `GapMCSPInstance`: promise gap problem for `B_2` circuit size.
- `B2Program` + `evalB2Program` + `KtLe`: concrete finite step-bounded universal evaluator and
  time-bounded Kolmogorov complexity predicate `KtLe t b tt`.
-/

namespace CoResearcher.TC0CAPP.MCSP

open CoResearcher.TC0CAPP

/-- Extract the `n`-bit Boolean assignment corresponding to truth-table index `idx : Fin (2 ^ n)`. -/
def indexToInput (n : Nat) (idx : Fin (2 ^ n)) : Fin n → Bool :=
  fun i => ((idx.val / (2 ^ i.val)) % 2) == 1

/-- Truth table `Fin (2 ^ n) → Bool` computed by a concrete `B_2` circuit `C : B2Circuit n s`. -/
def truthTable {n s : Nat} (C : B2Circuit n s) : Fin (2 ^ n) → Bool :=
  fun idx => C.eval (indexToInput n idx)

/-- Concrete MCSP membership over `B_2` DAG circuits: `tt` has a `B_2` circuit of size `s`. -/
def InMCSP (n s : Nat) (tt : Fin (2 ^ n) → Bool) : Prop :=
  ∃ C : B2Circuit n s, truthTable C = tt

/-- `YES` promise predicate for `GapMCSP[s_yes, s_no]`: `tt` admits a `B_2` circuit of size `s_yes`. -/
def GapMCSPYes (n s_yes : Nat) (tt : Fin (2 ^ n) → Bool) : Prop :=
  InMCSP n s_yes tt

/-- `NO` promise predicate for `GapMCSP[s_yes, s_no]`: no `B_2` circuit of size `s_no` computes `tt`. -/
def GapMCSPNo (n s_no : Nat) (tt : Fin (2 ^ n) → Bool) : Prop :=
  ¬ InMCSP n s_no tt

/-- Concrete promise instance of `GapMCSP[s_yes, s_no]` with strict size separation `s_yes < s_no`. -/
structure GapMCSPInstance (n s_yes s_no : Nat) where
  tt : Fin (2 ^ n) → Bool
  hGap : s_yes < s_no

/-- 4-bit opcode encoding of any binary Boolean operation `op : Bool → Bool → Bool` in `0..15`. -/
def opCode (op : Bool → Bool → Bool) : Nat :=
  (if op false false then 1 else 0) +
  (if op false true then 2 else 0) +
  (if op true false then 4 else 0) +
  (if op true true then 8 else 0)

/-- Universal 4-bit opcode decoder back to `Bool → Bool → Bool`. -/
def decodeOp (code : Nat) (a b : Bool) : Bool :=
  match a, b with
  | false, false => (code % 2) == 1
  | false, true  => ((code / 2) % 2) == 1
  | true,  false => ((code / 4) % 2) == 1
  | true,  true  => ((code / 8) % 2) == 1

/-- Serialized binary gate record in reverse topological order. -/
structure EncodedGate where
  code : Nat
  left : Nat
  right : Nat

/-- Finite self-contained program describing a `B_2` DAG for the universal step-bounded evaluator. -/
structure B2Program where
  gates : List EncodedGate
  outWire : Nat

/-- Bit-width required to address any wire in `0 .. n + s - 1`. -/
def wireWidth (n s : Nat) : Nat :=
  Nat.log2 (n + s) + 1

/-- Bit-length cost per encoded `B_2` gate (4-bit opcode + two wire indices). -/
def gateBitCost (n s : Nat) : Nat :=
  4 + 2 * wireWidth n s

/-- Total description bit-length of a `B2Program` over `n` primary inputs. -/
def progBitLength (n : Nat) (p : B2Program) : Nat :=
  p.gates.length * gateBitCost n p.gates.length + wireWidth n p.gates.length

/-- Canonical encoding bit-length bound for an `s`-gate `B_2` circuit over `n` inputs. -/
def circuitEncodingBound (n s : Nat) : Nat :=
  s * gateBitCost n s + wireWidth n s

/-- Deterministic step-bounded universal wire evaluator for `B2Program` over `n` primary inputs. -/
def evalWireList (n : Nat) : Nat → List EncodedGate → (Fin n → Bool) → Nat → Option Bool
  | _, [], x, w =>
    if h : w < n then some (x ⟨w, h⟩) else none
  | 0, _ :: _, _, _ => none
  | steps + 1, g :: prev, x, w =>
    let m := n + prev.length
    if w < m then
      evalWireList n steps prev x w
    else if w == m then
      match evalWireList n steps prev x g.left, evalWireList n steps prev x g.right with
      | some a, some b => some (decodeOp g.code a b)
      | _, _ => none
    else
      none

/-- Step-bounded universal evaluation of program `p` on truth-table coordinate `idx : Fin (2 ^ n)`. -/
def evalB2Program (steps : Nat) (p : B2Program) (n : Nat) (idx : Fin (2 ^ n)) : Option Bool :=
  evalWireList n steps p.gates (indexToInput n idx) p.outWire

/-- Concrete time-bounded Kolmogorov complexity predicate `Kt(tt) ≤ b` within step budget `t`:
    there exists a finite `B2Program` whose Levin cost `|p| + log2(t)` is at most `b` and
    which outputs every bit of `tt` within `t` evaluation steps. -/
def KtLe (t b : Nat) {n : Nat} (tt : Fin (2 ^ n) → Bool) : Prop :=
  ∃ p : B2Program,
    progBitLength n p + Nat.log2 t ≤ b ∧
    ∀ idx : Fin (2 ^ n), evalB2Program t p n idx = some (tt idx)

end CoResearcher.TC0CAPP.MCSP
