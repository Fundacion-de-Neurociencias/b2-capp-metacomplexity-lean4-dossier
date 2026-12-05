-- Pure Init
import tc0_capp.B2MCSPSpec

/-!
# Concrete MCSP-to-Kt Bridge over `B2Circuit` (Audit-Cycle)

Proves unconditionally in pure `Init` (zero `Mathlib`, zero `sorry`, zero custom axioms) that
every `B_2` circuit `C : B2Circuit n s` compiles into a concrete `B2Program` whose step-bounded
universal evaluation reproduces `truthTable C` exactly within `s + 1` steps, yielding:
- `inMCSP_implies_kt_le`: `InMCSP n s tt → KtLe (s + 1) (circuitEncodingBound n s + Nat.log2 (s + 1)) tt`.
-/

namespace CoResearcher.TC0CAPP.MCSP

open CoResearcher.TC0CAPP

/-- Exact round-trip correctness of the 4-bit binary Boolean opcode encoder/decoder. -/
theorem decodeOp_opCode (op : Bool → Bool → Bool) (a b : Bool) :
    decodeOp (opCode op) a b = op a b := by
  cases a <;> cases b <;>
    cases h00 : op false false <;>
    cases h01 : op false true <;>
    cases h10 : op true false <;>
    cases h11 : op true true <;>
    simp [opCode, decodeOp, h00, h01, h10, h11]

/-- Serialize a topological `B2WireSeq n s` into a reverse-topological `List EncodedGate`. -/
def encodeWireSeq {n : Nat} : ∀ {s : Nat}, B2WireSeq n s → List EncodedGate
  | 0, .nil _ => []
  | _ + 1, .cons prev g =>
    ⟨opCode g.op, g.left.val, g.right.val⟩ :: encodeWireSeq prev

/-- Exact length preservation of `encodeWireSeq`. -/
theorem encodeWireSeq_length {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s), (encodeWireSeq seq).length = s
  | 0, .nil _ => rfl
  | _ + 1, .cons prev _ => by
    simp [encodeWireSeq, encodeWireSeq_length prev]

/-- Compile a concrete `B2Circuit n s` into a `B2Program`. -/
def encodeB2Circuit {n s : Nat} (C : B2Circuit n s) : B2Program :=
  ⟨encodeWireSeq C.seq, C.out.val⟩

/-- Exact bit-length of an encoded `B_2` circuit equals `circuitEncodingBound n s`. -/
theorem progBitLength_encodeB2Circuit {n s : Nat} (C : B2Circuit n s) :
    progBitLength n (encodeB2Circuit C) = circuitEncodingBound n s := by
  simp [progBitLength, encodeB2Circuit, encodeWireSeq_length, circuitEncodingBound]

/-- Exact simulation of `evalWireSeq` by the step-bounded universal evaluator `evalWireList`
    for any step budget `steps ≥ s`. -/
theorem evalWireList_encodeWireSeq {n : Nat} :
    ∀ {s : Nat} (seq : B2WireSeq n s) (steps : Nat) (_hsteps : s ≤ steps)
      (x : Fin n → Bool) (w : Fin (n + s)),
      evalWireList n steps (encodeWireSeq seq) x w.val = some (evalWireSeq seq x w)
  | 0, .nil _, steps, _, x, w => by
    simp [encodeWireSeq, evalWireList, evalWireSeq, w.isLt]
  | s + 1, .cons prev g, 0, hsteps, _, _ => by
    omega
  | s + 1, .cons prev g, steps + 1, hsteps, x, w => by
    have hs : s ≤ steps := by omega
    have hlen : (encodeWireSeq prev).length = s := encodeWireSeq_length prev
    by_cases hw : w.val < n + s
    · simp only [encodeWireSeq, evalWireList, hlen, hw, ↓reduceIte, evalWireSeq, ↓reduceDIte]
      exact evalWireList_encodeWireSeq prev steps hs x ⟨w.val, hw⟩
    · have hweq : w.val = n + s := by omega
      have hbeq : (w.val == n + s) = true := beq_iff_eq.mpr hweq
      simp only [encodeWireSeq, evalWireList, hlen, hw, ↓reduceIte, hbeq, evalWireSeq, ↓reduceDIte]
      rw [evalWireList_encodeWireSeq prev steps hs x g.left]
      rw [evalWireList_encodeWireSeq prev steps hs x g.right]
      simp [decodeOp_opCode]

/-- Unconditional concrete MCSP-to-Kt bridge over `B2Circuit n s`:
    every truth table in `InMCSP n s` has time-bounded Kolmogorov complexity `KtLe` bounded by
    `circuitEncodingBound n s + Nat.log2 (s + 1)` within `s + 1` universal evaluation steps. -/
theorem inMCSP_implies_kt_le {n s : Nat} (tt : Fin (2 ^ n) → Bool)
    (h : InMCSP n s tt) :
    KtLe (s + 1) (circuitEncodingBound n s + Nat.log2 (s + 1)) tt := by
  rcases h with ⟨C, hC⟩
  refine ⟨encodeB2Circuit C, ?_, ?_⟩
  · rw [progBitLength_encodeB2Circuit C]
    exact Nat.le_refl _
  · intro idx
    have hsim := evalWireList_encodeWireSeq C.seq (s + 1) (Nat.le_succ s) (indexToInput n idx) C.out
    change evalWireList n (s + 1) (encodeWireSeq C.seq) (indexToInput n idx) C.out.val = some (tt idx)
    rw [hsim, ← hC]
    rfl

end CoResearcher.TC0CAPP.MCSP
