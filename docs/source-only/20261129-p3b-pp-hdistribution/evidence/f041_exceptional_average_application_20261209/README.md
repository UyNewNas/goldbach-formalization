# F041 / S07 — original exceptional-average application

2026-12-09. Active S1 b=3/4; unchanged shared F041/F043 -> hUpper. The original published Theorem J full-level bound is an explicit hypothesis on the same E, lambda, RE family. No proof of the classical theorem body, no new axiom, no extra mathematical assumption, and no claim that the actual common spectral family is already instantiated.

## Source and actual consumer

- Production `ImbalancedChen/Part3ActualExceptionalAverageApplication.lean`: commit ce47c016162149a0978dab4900ddeb2ab0e5775e, blob 37452390545849804f5baef2681764ae76fe20ff, SHA256 d4d04c7f7137b25e189193759902273e51bd35c28b5a70d2d9e68e8bb1abd3fd.
- Acceptance-only `src/ExceptionalAverageApplicationCheck.lean`: commit 609ee88edd49396c933a65827aafc919088644e9, blob e33065e73aa77238260851e3b95e2234765f1406, SHA256 5e5f5ff14197be1be0cbe245d2f3b243fd4c40d8e88dd51d752074154c92cab8.
- Both fetched back and matched the compiled source text exactly.
- Original consumer `P3BM001ActualMediumClassicalSpectralReturn.lean` blob 3176576378d6e4c145794a96984889b78229c589 unchanged. Actual consumer is the original `ClassicalInputs.exceptionalAverage` field and `f041RestrictedMedium_of_classical_spectral_inputs`. Original S07 source Pascadi arXiv:2404.04239v3, Theorem J (3.34)-(3.35), as registered. Existing S05 application and classical interval membership reused.
- `exceptionalAverage_of_full_classical` proves exact integral-level interval membership, identifies J with the classical frequency interval, rewrites the dependent sigma sum as a sum over filtered levels, then uses nonnegativity to restrict the full-level energy. Identical threshold, weights, coefficients, phase, and constant; no extra factor. The acceptance check replaces the old applied S07 premise with the full-level published bound, fills the unchanged field, and invokes the original F041 consumer, preserving all other hypotheses.

## Actual validation

Slava's Compile Env, Lean 4.33.0-rc1, workspace /workspace/b-f041-exceptional-average-20261209-r1, inherited accepted S05 LEAN_PATH. No full rebuild. The first attempt had a missing object path; subsequent attempts fixed type inference, strict lint and explicit sum_attach instantiation. Final production strict check task aaba2586f85e4b9198fc543cedb0c8dc exit 0, 6.1399 s. The two-target strict check task 5fb7c6e7fe72470e902ecb85b6bc6339 exit 0, production 6.2244 s and consumer 6.6798 s (both -DElab.async=false -DwarningAsError=true). Production object SHA256 ea7a54c61de8a4a415ec2b3ff334a0460ed9e326c74b514a2b74b3e1ed62a148; consumer object SHA256 0e2c78394adc326664df989d47bfc618e0316c861c580a0202c61981b1fbb3a0.

Independent serial leanchecker task 1be3d05874794a2b8c60d073ec6528c9 exit 0: production 16.92 s, consumer 13.32 s, each exit 0. Both #print axioms lists: propext, Classical.choice, Quot.sound only. No complete new type/value DAG census performed; direct source consumer and independent checks are the current evidence.

Local incremental archive `f041-exceptional-average-20261209.zip` (183485 bytes; 13 entries including four real new .olean/.ilean files, exact sources, strict records, kernel logs, audit, path, checksums); SHA256 644532463980de26735213a9a5f911c4cf6ec5468cc6aaca29c13c69956b9974. Archive task 79b486f3058c4fbfb491bb9c26216ffc succeeded; zip integrity passed. Restore task 5170501e3ee243be96845b1e8cba078e succeeded: all six file hashes match, fresh extracted directory imports and both axiom checks passed, reusing parent cached dependencies. Not a standalone full dependency archive. GitHub Release upload not performed; preserve local archive and parent caches.

## Terminal delta

- Goal: original S07 actual finite-level application; before: applied exceptionalAverage explicitly assumed; after: full classical Theorem J bound remains explicit, finite-level application supplied by compiled and independently replayed declaration. This is a manuscript application ancestor, not closure of the actual spectral input.
- New compiled necessary application ancestor: 1; private consumer check: 1; new certified finite numerical coverage: 0.
- New closed original F formulas: 0; new S1 terminal closures: 0. Actual same-family M/E spectrum and classical input applicability, original trace, other outstanding inputs, F041/F043/hUpper remain OPEN. No stage-II scope change.
- Next necessary action: bind registered full-level Theorem J to the same real exceptional data (and retain original S06 application). Do not repeat finite level restriction or reprove external theorem body. Formal conditional proof remains conditional.
