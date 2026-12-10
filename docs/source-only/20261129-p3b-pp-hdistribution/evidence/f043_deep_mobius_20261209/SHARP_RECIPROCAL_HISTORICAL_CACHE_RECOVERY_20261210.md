# F043 — restore the original sharp Fourier and Mellin objects; single prefix verification

Baseline 912fbc6ca2c9436da759c41ad54e32b95b05011f, S1 hUpper b=3/4, original F041/F043/S2 unchanged. Actual target ImbalancedChen.Part3.norm_reciprocal_Ioc_le, source SharpReciprocalPrefixCandidate.lean blob 368b72e37e3ac2019d65555307d8b080f63de0d9. Original complete Kloosterman and Ramanujan gcd bounds, sharp DFT and divisor-weight harmonic estimate unchanged. Consumer is the actual common-denominator reciprocal second moment; exact zero term preserved.

The narrow cache probe 2a28e697a3384a86b8b9bf1a352b09cc exited 0 but found neither original sharp module in its selected roots. Broader read-only probe c8d0f4a6aff9465499cadc4a4d6e7975 found multiple historical copies (December 4, including p1-joint-return, brun-eligible and brun-remainder, onebrun). Exit 141 is due to the find|head pipeline under pipefail, not proof failure; results are partial, not a complete inventory. This removes the object-location blocker. Select the coherent restored p1-joint-return lib and prioritize it over prior mixed overlays. No source extraction, no rebuild of existing modules, no new mathematical input. Previous import-only attempt at b-f043-deep-mobius took 180.52s and timed out; new run uses a different historical library and one direct strict attempt rather than doing a duplicate import-only run. Both candidate source blob and selected direct dependency path checked. Historical source file locator under selected archive returned no matching .lean; exact source-to-object correspondence for original historical suppliers remains to be verified from prior manifests/receipts. Object hashes are not themselves acceptance.

Task 740054c6707b4711b3b1fe5ffe9c9569: {"task_id":"740054c6707b4711b3b1fe5ffe9c9569","state":"running","cwd":"/workspace","timeout_seconds":395,"cpus":2,"memory_mib":10000,"created":1796886197.2695954,"started":1796886226.2205887,"ended":null,"exit_code":null,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-prefix-restored-20261210.Ovl9q7
SOURCE_BLOB 368b72e37e3ac2019d65555307d8b080f63de0d9
117b3b1abd919017d19feb3071d6c7ec1924aba48f978e3228e7fc6da83b7d5f  /workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-p1-joint-return-20261204-w4wQu6/lib/ImbalancedChen/P3BSharpTwoLongCompletion.olean
3b058fa19726f943c855ca56881a6b66694bff7a29b7fbd5c7342293a9edceca  /workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-p1-joint-return-20261204-w4wQu6/lib/ImbalancedChen/P3BSharpTwoLongMellin.olean
9db07ca2dbf23c81dacdc6cd9de8952453ef3ec85d9f7bbf6ca2ebf9bc17d786  /workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-p1-joint-return-20261204-w4wQu6/lib/ImbalancedChen/Part3CommonIntervalFourier.olean
8949296f9c07817342b588e151dea76452d11989a3d3df58be137ba17ecd0fba  /workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-p1-joint-return-20261204-w4wQu6/lib/ImbalancedChen/Part3TwoLongSmooth.olean
ac3e78f3a3eed2fb89e5357e5663b8366be38911a1eed06c8dc51a79fea00fa0  /workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-p1-joint-return-20261204-w4wQu6/lib/ImbalancedChen/Part3CompletedReciprocalWeil.olean
HISTORICAL_SOURCE_LOCATOR
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-p1-joint-return-20261204-w4wQu6/lib/ImbalancedChen/P3BSharpTwoLongCompletion.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/batteries/.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.olean
PHASE_STRICT

```
Strict command: timeout 180s lean -DElab.async=false -DwarningAsError=true -o SharpReciprocalPrefixCandidate.olean -i SharpReciprocalPrefixCandidate.ilean SharpReciprocalPrefixCandidate.lean. If strict succeeds, existing task runs independent leanchecker (120s) and reimport/axiom audit (60s); otherwise stop at first diagnostic. No PASS without output. If it times out before a proof diagnostic, do not retry identical full import; compare verified source provenance and physical I/O cost first.

Previous variation accepted and archived at 912fbc6c/52a229e; no repeated credit. Local Python rerun of the previous isolated PaperLib candidate's regression using its exact documented loops this turn produced 68 13824 188112, exit 0; sanity only, no new numerical coverage, not added as a mathematical supplier. No external proof added.

Terminal delta: F043 S1 | literal sharp prefix | actual modulus second moment | before missing compatible historical object location and strict prefix acceptance | reuse five original located historical objects plus previous accepted Abel variation and signed zero budget | after object-location resolved, exact target source and direct dependency verified, strict task status as above | new certified finite coverage 0 | no new frozen or S1 formula closure | next examine real strict/kernel receipt and verify archived supplier provenance before accepting, then literal weighted sum and second moment. No A/C/G19 changes or scope expansion. Supporting reference files unavailable in preceding rounds; main, reuse and audit skill texts consulted.
