# F041 actual signed Poisson return: conditional (24) → (25)

Baseline: `6a120399d01d20f770cdf5a7db479c0083ea481d`. Branch: `codex/line-b-m001-actual-s1-20261201`.

Scope: one manuscript-internal return step. The actual signed dyadic beta carrier,
coprime packet indices/fibres, and physical floor Poisson cutoff are retained.
The proof directly reuses the existing scalar comparison at theta=7/32 and
the actual occupied-block scale theorem. The analytic (24) bound for the
literal normalized nonzero block remains an explicit premise; the zero-mode
term is its separate allowance, not a newly proved bound for the actual zero mode.
No F041, F043, hUpper or terminal DAG closure is claimed. No existing declaration
or formula was changed.

New declaration:
`ImbalancedChen.Part3.M001.f041ActualBeta_signedPoissonBlock_return_of_eq24`.

## Verification
- Lean 4.33.0-rc1, pinned Mathlib and reused prior compiled dependencies.
- Isolated worker directory `/workspace/line-b-f041-actual-return-20261203-mAi4hi`.
- Strict recompilation of existing Part3SpectralReturn25: PASS (job ae49f1c434b74eb8b5fd2758826a3928; subsequent import initially failed).
- Actual module: `lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BM001ActualSquareE2W4SpectralReturn.olean ImbalancedChen/P3BM001ActualSquareE2W4SpectralReturn.lean`: PASS.
- `#print axioms`: [propext, Classical.choice, Quot.sound].
- Independent `leanchecker ImbalancedChen.P3BM001ActualSquareE2W4SpectralReturn`: PASS.
- Combined verification job `9cacceebae2244158b6de6ad14844a9a`, exit 0, 39.00578829299775 s, peak RSS 6598746112 bytes.
- Source SHA-256: `d512c2fc47ecb87144ef3b66fc125ff6f5851cd119386e88fb7fe1a71a601aa1`.
- Object SHA-256: `437796fd5a668bf4362cca1457e2c886814f210459deecd3961e1f9cd437c38b`.

The isolated compile reused pre-existing dependency objects; it is not a fresh
full transitive source rebuild. Initial import-resolution issues were repaired
with links to existing objects. Two elaboration errors (cast of natAbs and
additive inequality orientation) were corrected without changing the statement.
