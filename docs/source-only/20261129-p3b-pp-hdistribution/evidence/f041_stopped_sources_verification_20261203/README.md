# Verification of the stopped F041 sources

This batch publishes the seven already-staged modules. The original compact seed and Bruhat cutoff modules compile as staged. The original cutoff diagonal now reuses the archived definition verbatim and the previously verified height limit. The fixed-mark prime-moment and Euler sources establish summability for the original weight-two arithmetic series with unit twists.

The changes to the stopped sources are confined to restoring the existing diagonal definition, Lean coercion and reduction steps, strict linter corrections, and explicit types for the existing Euler-product proof. All existing theorem headers were compared with the stopped versions. The two diagonal theorem headers and the restored diagonal definition were also compared directly with the archive.

All seven modules passed compilation with warnings as errors and separate kernel replay using Lean 4.33.0-rc1 and Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. The audited roots use only propext, Classical.choice, and Quot.sound. The dependency graphs track statement and proof-value dependencies.

| Audit group | Compiled modules | Axiom roots | Reached project declarations |
| --- | ---: | ---: | ---: |
| gaussian compact seed | 3 | 7 | 161 |
| gaussian cutoff diagonal | 1 | 2 | 94 |
| fixed mark euler | 3 | 9 | 92 |

F041 remains open. This batch closes zero frozen manuscript formulas.
