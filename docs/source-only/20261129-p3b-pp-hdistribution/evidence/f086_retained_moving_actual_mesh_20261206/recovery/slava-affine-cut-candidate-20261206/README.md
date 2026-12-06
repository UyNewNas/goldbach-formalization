# Isolated affine import reduction candidate

Baseline c5303c78909c542edf05e7de6fc5dc8ff62bd823, original S1 b=3/4 F043/F086 same-witness W mesh chain. **NOT PRODUCTION INTEGRATED.** No new mathematical statements, no changed constants, signs, coefficient, masks or domain. The original complete P2 owner remains unbuilt and its production source is untouched. No earlier blocked FirstExit source transfer was repeated.

## Exact minimal source move

Original P2OriginalFourthCapProducerInterface source SHA256 cb5ed8d9c1095d2fc460ed4426ab430db9543944508c58409d9a2906db723ade, lines 40–95, 2520 bytes: Point, QEndpoint, Affine, its original eval/neg/sub/lower/upper definitions and four original endpoint lemmas. This identical namespace block is moved into candidate P2OriginalFourthCapAffine, preserving names and all types. The candidate original owner imports the new module and has exactly that block removed; all remaining source is byte-for-byte preserved. It has NOT been compiled. The candidate BoxCertificates changes only the import and three unnecessary sequence-focus tactics. The extracted proof of Affine.eval_neg has one equivalent tactic-sequence compatibility fix. Exact original vs candidate sources are independently compared to the current remote baseline. These are source moves, not alternative mathematical premises or theorem copies intended to coexist. Do not load the new module together with the unmodified original owner. Atomic migration and affected owner/consumer builds remain required before any production acceptance.

Before: BoxCertificates required a nine-missing-object import cut including the full fourth-cap producer and historical first-exit geometry. Isolated candidate: two new build modules (the extracted block and BoxCertificates) suffice for this consumer. This removes an unnecessary import dependency for the W path; it does NOT establish the original full P2 producer or delete its obligations elsewhere.

## Candidate verification

Nine modules compiled, audited and separately replayed in a separate candidate object namespace. The two modified-source candidate modules and two endpoint adapters used warningAsError=true; the five untouched historical consumer sources use their normal warning mode, followed by strict axiom audit and independent kernel replay.

| Module | Compile s | Audit s | Kernel s |
| --- | ---: | ---: | ---: |
| P2OriginalFourthCapAffine | 1.768 | 2.019 | 2.821 |
| SixteenBoxCertificates | 5.227 | 4.279 | 4.127 |
| SixteenArithmeticEligibility | 3.975 | 3.875 | 4.175 |
| W16FixedCellNative | 7.184 | 3.774 | 4.628 |
| FifteenFixedCellNative | 5.642 | 3.875 | 4.385 |
| BufferedOrdinaryClamp | 4.125 | 3.925 | 4.377 |
| SixteenNearCapBoxProfiles | 7.533 | 3.773 | 4.526 |
| P3BRetainedMovingMeshOrder | 1.669 | 2.069 | 2.871 |
| P3BActualRetainedMovingEndpointOrder | 3.825 | 4.327 | 4.276 |

All three named actual-root type/value audits passed: wholeBoxEligibleTest_sound 8662 references, fixed_family_upper 34244 references, actual_retained_moving_W_mesh_inputs 17158 references. No unresolved references; raw axioms exactly propext, Classical.choice, Quot.sound. The original complete P2 owner and historical FirstExit reindex modules are absent from this environment. All original P2 namespace references reachable from each root are owned by the extracted affine module. The actual endpoint root still references the same original coordinates_strictAnti, rational_parameters and retained_moving_W_common_mesh_inputs in proof values. The source SHA256 of the actual endpoint adapter remains be11dbfe56cc2cf861c4dface0c52e972cb01348f6d5e770f6984212bfbdad49, and its distinct reference count agrees with the historical audit. The exact original fixed-family signed main + AP - centre structure and 64-delta near-cap margin remain unchanged.

Archive /workspace/line-b-w627-20261206/b-w627-affine-cut-candidate-20261206.zip; 1757866 bytes; SHA256 93616011844a9cbbb595c2c93fd39a8577e782313371cf5fd5938b34c0d35805; manifest SHA256 cf2b5a9f3b0a4d30684f5b7386796fee69ff178ba938d92d73c9e553b8951bf2. 92 file hashes and 9 objects verified. Isolated extraction/import passed in 3.474s with pinned shared objects. Archive is incremental and retained on the worker; GitHub Release binary upload is not fulfilled.

Production W627 count remains 26/627; these nine candidate objects are not added to it. No original frozen formula, S1 terminal or numeric coverage gain, no S2 work. Original same-e,d retained W bridge remains SOURCE_ONLY_UNCOMPILED; F043/F086/hUpper remain OPEN. The next action is verify atomic owner migration/affected consumers, then reuse the candidate fixed-cell, near-cap and actual endpoint objects for the original retained W grouping. No expansion of proof scope.
