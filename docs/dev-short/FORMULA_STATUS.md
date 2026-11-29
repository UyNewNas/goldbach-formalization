# 1106 F001–F108 incremental Lean status — dev-short

Version: `dev-short` rooted at `short@e139be5`; dev upstream pinned `477b2a3` (P6 compiled source at `878197d` matches). This is a **statement-oriented status matrix**, not 108 independently compiled kernel theorems.

- `FORMULA_PORT_STATUS_108.tsv` has **108 individually keyed rows**, flags which primary path is imported, and explicitly separates conditional proofs from real analytic obligations.
- P6: 81 upstream source modules, terminal compiles under assumptions; P3: 29 further modules with source-matched E1 `.olean` evidence; both are only portions of the full manuscript.
- F106 was **newly** proved in a standalone Lean 4.33.0-rc1 test: `short_1106_gap_075` and `short_1106_eventually_RealDb_075_of_count_bounds`, exit code 0. Only `[propext, Classical.choice, Quot.sound]` on both `#print axioms`.
- This fixes the missing 1106 (b=3/4) **scalar** gap; it does **not** claim the actual Chen and bad-count estimates are proved. The eventual result has explicit `hLower` and `hUpper` arguments.
- First full fresh build of root (P6) separately started from commit `044e628`; root with P3 and new F106 must pass its own build. Do not mark full root green before that.

## State breakdown (108 formulas)
- `PARTIAL-IMPORTED-SIEVE-CORE`: 20
- `COMPILED-FINITE-CHEN-CANDIDATE`: 18
- `PARTIAL-P5-NUMERIC`: 14
- `CONDITIONAL-P4-ALTERNATE`: 8
- `COMPILED-FINITE-UPSTREAM`: 7
- `CONDITIONAL-P5`: 7
- `NOT-IMPORTED-P2-CERT`: 6
- `EXACT-RATIONAL-DEFINITION-ONLY`: 5
- `COMPILED-P3-E1-PARTIAL`: 5
- `NOT-IMPORTED-P1-NUMERIC`: 4
- `LEAN-VERIFIED-SCALAR-ONLY`: 3
- `OPEN-ANALYTIC`: 2
- `COMPILED-CONDITIONAL`: 2
- `OPEN-P5-NUMERIC`: 2
- `COMPILED-CONDITIONAL-NUMERIC`: 2
- `UNPROVED-SIGNED-PP-TARGET`: 1
- `PARTIAL-ALT-LOG-BOUND`: 1
- `LEAN-VERIFIED-075-CONDITIONAL`: 1

## Fast next obligations
1. Eliminate the actual signed `UniformPrimeProductTarget` for matching (\rho_N), rank and positive margins (F038–F043).
2. Supply actual Full87/mesh/density (E_{up}+2u<K) (F011–F037, F103) and reuse the already imported P4 conditional count bridge.
3. Supply P5 actual 11-term means/10-supplier joint (U10+U11) and numerical ledger (F052–F102); verify the P2 17,572-row certificate kernel before importing.
4. Rebuild final root and audit theorem type; no analytic hypotheses allowed in a claimed final theorem.

## Newly proved scalar leaf — F036 / F102 / F103
`Short1106Scalars.lean` supplies two Lean-verified **pure arithmetic** strict margins. This does not supply the real certificate interpretation, P1/P2/P5 analytic supplier, or a physically realized `rho_N`. See [NUMERIC_SCALARS.md](NUMERIC_SCALARS.md).
