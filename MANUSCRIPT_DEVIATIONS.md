# Manuscript-to-Lean Traceability and Deviations

This document records the exact alignment between the companion preprint (`manuscript/main.tex` / `manuscript/main.pdf`) and the Lean 4 sources in `lean/tc0_capp/`.

## Semantic Deviations
- **None.** Every unconditional theorem, conditional transfer contract, and open-frontier boundary stated in `manuscript/main.tex` corresponds 1-to-1 with the Lean 4 modules listed in `REVIEW_GUIDE.md` and `reports/pbom_v1_1_0.json`.

## Minor Representation Conventions (Non-Semantic)
1. **Constant and negation gate accounting in `B2CircuitDAG`:** In the `n = 4` exact NPN-222 table (`reports/b2_exact_mcsp_n4_npn222_table.json`), input projections cost `0` gates (`4` functions), while constants (`0`, `1`) and negated inputs count as `1`-gate binary operations in `B_2` (`66` functions at `s = 1`), matching `B2Circuit n s` where every gate applies an arbitrary `op : Bool → Bool → Bool` to two prior wires. Sizes `s = 2..7` (`456, 2474, 10624, 24184, 25008, 2720`) match the classical $B_2$ exact synthesis spectrum for $n = 4$.
2. **Concrete CHOPRS locality witness (`n = 3`):** `choprs_concrete_n3_witness` instantiates a concrete `LocalOracleB2Circuit` with locality `q = 4 < 8 = N` and constant size `5 < 8` separating `GapMCSPYes 3 0` from `GapMCSPNo 3 1`. As stated in the manuscript, this certifies the definitional soundness of the locality obstruction contract in `Init`, not an asymptotic superlinear lower bound.
3. **Standalone `SpecSanity.lean`:** Added in this release alongside `REVIEW_GUIDE.md` to provide kernel-checked executable sanity checks linking manuscript notation to Lean definitions (`opCode_decodeOp_roundtrip`, `zero_gate_circuit_is_projection`, `gapMCSP_yes_no_disjoint`, `var0_in_mcsp_n3_zero`).
