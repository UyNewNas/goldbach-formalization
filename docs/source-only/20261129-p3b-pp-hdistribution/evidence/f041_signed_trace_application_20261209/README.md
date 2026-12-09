# F041 / S01 — original signed trace localization and canonical holomorphic application

2026-12-09. Active S1 b=3/4; unchanged F041/F043 -> hUpper. The original classical signed Kuznetsov identity remains an explicit input on the same actual spectral family. This is a necessary manuscript application and not a proof of the external identity or construction of its Maass eigenbasis.

## Source and real consumer

- Production `ImbalancedChen/Part3ActualSignedTraceApplication.lean`: commit 0fd776a488ffa4a5ec37f0776421730932fe3136; blob 953f9899a81712a0dd158b8dddaba4c8bb719dc0; SHA256 03081ce19122601e64eb2970ed121f7d88718d5b9e494a34286d7d113decfb7e.
- Acceptance-only `src/SignedTraceApplicationCheck.lean`: commit b05f9fc934aae2c7c46ed0a7e19fc19033ae18fc; blob 2daf6bb5079758d942f4a1c80c4c65699c3a642a; SHA256 11bd41274a2f9badb1c7eea590b5895e3a5b772884e55be22274fe7f13e53734.
- Both sources fetched from GitHub and matched compiled text exactly. Original F041 root blob 3176576378d6e4c145794a96984889b78229c589 unchanged.
- `exceptionalSum_level_eq` rewrites the filtered dependent Sigma sum to the exact complex sum at z, when z belongs to levels. This is equality, not a nonnegative energy estimate, and retains conjugation, signed frequency and exceptional transform. `traceEq_of_local_classical` uses this equality and previously accepted `holomorphic_trace_sum` (Part3ActualHolomorphicTrace.lean blob e9eb2b0eb85b13a96ed699062cae1bb79300ee77) to replace the explicit full canonical H sum with its positive holSpectrum or zero negative-mark term. All Maass and native continuous terms unchanged. The source remains original Drappeau Lemma 4.5 (4.13)-(4.19); the local classical trace is not asserted proved.
- Acceptance-only consumer invokes `sourceTrace_of_classical_bounds` (Part3ActualSquareE2W4TraceConvergence.lean blob ec64fcc88fabcd6b87afb7bbc964206c1ed6afa0) with this application, retains S05/S06/S07 applied declarations and uses `f041RestrictedMedium_of_classical_spectral_inputs` unchanged. Before, the supplied hTraceEq quantified over all finite levels and used the consumer's H sum and exceptionalSum. After, the supplied equality only quantifies over z and original marks, uses the canonical holSpectrum and local E z. All remaining spectral and arithmetic premises explicit.

## Actual verification

Slava's Compile Env, Lean 4.33.0-rc1, /workspace/b-f041-signed-trace-application-20261209-r1; accepted S06/S07/S05 parent cache. No dependency rebuild. First build failed on dependent coercion rewrite, lint, and H rewrite; second fixed these without changing theorem statements. Strict production task d0ba488d006141f8a95bfeee3345c5a9 exit 0, 4.6780 s. Strict original consumer task e2ae80548c30450f8b08c40e9b153b95 compile record exit 0, 6.3395 s. Both used /opt/lean/bin/lean -DElab.async=false -DwarningAsError=true -o/-i. Production object SHA256 4bd57aeb59df280365164230592bc30f95e9e561879b7ae49bc5dbb357406f9f; consumer 53bcba786495e5c76b5ba8dc68927b50357c601dbac2cc581bc75bfcdc55b641.

Independent serial leanchecker task 878de67f8bc74ef6b6dfc207196567da succeeded: production 15.04 s, consumer 14.94 s, both exit 0. All three #print axioms results contain exactly propext, Classical.choice, Quot.sound. No complete new transitive DAG census.

Local incremental archive f041-signed-trace-application-20261209.zip (162612 bytes, 14 entries, four real .olean/.ilean files, sources, checksums, path and receipts); SHA256 fcd4e0aaa8794edd4857ff5d185d64e358932179addf0d9dbf5b22191f96de4b. Task ebcac78ac56b4a22b8c0299cbcca6c23 zip integrity passed. Fresh extracted restore task 504a7f4ece594d0ca8fa352a388023b1 succeeded: six hashes verified, both modules imported with inherited parent caches, three axiom checks passed. Not a standalone full dependency archive. No GitHub Release asset upload action was available; preserve local archive and parent cache.

## Terminal delta

- Active root S1 F041/F043 -> hUpper. Necessary S01 application before: full applied trace equality; after: local original classical trace equality, with finite exceptional level localization and canonical H conversion paid. S05-S07 applications preserved.
- Newly verified necessary S01 application chain: 1 (two production declarations), private consumer check: 1. New finite numerical coverage: 0. New original F formula closures: 0. New S1 terminal closures: 0.
- Same actual M/E automorphic basis and normalized coefficients, local classical geometric-spectral identity and applicability of original classical bounds, other remaining inputs remain open. No new assumptions introduced in original production contract; no changes to F statements, ledger or S2. Do not repeat this localization or count it as proof of the external trace.
- Next indispensable action: bind original local trace and original spectral bounds to same actual Maass/E family, not further defensive wrappers.
