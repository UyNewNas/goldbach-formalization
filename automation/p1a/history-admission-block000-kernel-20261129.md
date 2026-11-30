# P1.4 original finite history admission: first original source block

Date: 2026-11-29. This is the exact original integer admission test on saved rows 0–2047, **not** proof of 143 block full archive or the Full87 action policy.

Original `P5OriginalHistoryGapCorner.lean` is source-only, imports still-uncompiled history transport and does not have a cached .olean. To keep the first finite certificate isolated, `P5OriginalHistoryGapCornerFiniteCore` contains verbatim the already-authored `gapMerge`, `rawKeyOrdered`, `producerGapPlane400`, `producerThirdGap400` source definitions and only imports the existing compiled FifthWireRow type.

`P1HistoricalFifthHistoryAdmissionBlock000` defines the same predicate `rawKeyOrdered raw ∧ 0 < producerThirdGap400 raw` and reuses the **original** block000 theorem declaration. The `by decide +kernel` proof checks each of the 2048 authentic typed rows (same data block SHA already externally authenticated). No `native_decide`, `sorry`, `admit` or new axiom.

P1 Private Compiler (Lean v4.33.0-rc1) compile, .olean output, `leanchecker` module replay and fresh type/axiom import all passed. Transitive axioms for block000: `[propext]`.

Exact source/object SHA256:
- Core source `933ae56625352a86285081f99d18f4976cc825d537de9d98a93cccdf0681493f`; core .olean `9d99cfa7fb6385a96218c75951e0bf75b3a20684d31a3b3556ede19a9d08a8bf`.
- Block000 source `1511e40a7b544a803fbd96848b5f9352479cda3a0b7dfacba289bac3a4e86091`; block000 .olean `bca5e22e331d3f50541b7c4628b2d6830e82ae1d734d5caf8f0dd2ce4aa27228`.

Independent diagnostic: scanning all 292633 original NPY rows with the same 11 arithmetic planes and gapMerge returned 0 order failures, 0 nonpositive gaps, min gap 16 and max 2720. This Python result has **zero Lean proof credit**; the 142 remaining original block certificates and their global index aggregation are still OPEN.

**Important:** the finite core matches source definitions by exact text extraction, but the original uncompiled P5OriginalHistoryGapCorner module has no compiled equality theorem with the extracted core. On integration prove/confirm compatibility explicitly. Dynamic Q3/Q4 parent, Full87, signed gain and P1.5 historical middle remain OPEN.
