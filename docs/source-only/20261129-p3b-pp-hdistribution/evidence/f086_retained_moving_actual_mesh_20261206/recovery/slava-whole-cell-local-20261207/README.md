# S1 original whole-cell PP and computed retained moving grouping — 2026-12-07

Scope: existing F043/F086 B cut, S1 b=3/4. B baseline 5948ab4d30612ce3c896fa583e159b5895204e3d. User independently fetched the 11 exact existing source files into the shared WSL workspace. Read-only check of user-supplied files (task 8176e3805fb345278dc33f5e9c74d08a, exit 0) verified every Git blob against B at that commit and every SHA256 against the historical grouping cut, with no missing external direct imports. Local git worktree metadata was not accessible from isolated worker, so actual source blob fingerprints were compared against connector GitHub metadata. No new mathematical declaration, changed hypothesis or changed source. No P2 call, no A/C/G19/S2 proof or worktree edits. Earlier tool source-transfer blocker no longer prevents local compilation of the user-provided files.

## Actual validation

Task 460ac7cf62a144af9511d6692f6be928 exit 0, Lean 4.33.0-rc1, pinned existing Mathlib. All earlier checkpoint object hashes matched before reuse. Compile: lean -j1 --root=<round>/src -o <round>/lib/ImbalancedChen/<module>.olean -i <round>/lib/ImbalancedChen/<module>.ilean <source>. Owned-declaration audit: lean -j1 -DwarningAsError=true. Independent replay: leanchecker --verbose ImbalancedChen.<module>. All per-module gates exit 0.

| Module | Compile seconds | Axiom audit seconds | Kernel seconds | Owned declarations |
|---|---:|---:|---:|---:|
| P3BMarkedWholeBoxTensor | 5.92 | 4.34 | 4.60 | 25 |
| P3BAll16WholeCellGeometry | 7.28 | 4.14 | 4.99 | 128 |
| P3BAll16WholeCellPP | 8.98 | 4.16 | 4.87 | 20 |
| P3BAll16ComputedGroups | 4.67 | 4.08 | 4.66 | 65 |
| P3BAll16ComputedGammaBounds | 5.07 | 4.00 | 4.68 | 14 |
| P3BAll16ComputedActiveEndpoints | 4.03 | 4.12 | 4.67 | 7 |
| P3BAll16ComputedDyadicFactors | 4.28 | 4.29 | 4.68 | 18 |
| P3BAll16ComputedWEndpoints | 14.67 | 4.56 | 5.01 | 58 |
| P3BAll16ComputedWNumeric | 20.61 | 4.01 | 4.75 | 52 |
| P3BAll16ComputedSelectedEndpoints | 18.66 | 4.29 | 4.82 | 16 |
| P3BRetainedMovingEndpointGroups | 7.72 | 4.22 | 4.91 | 7 |

410 owned declarations audited. Exact source hashes all historical matches. 11/11 independently replayed. Objects rebuilt against local restored dependencies; do not identify them with historical P2 binary hashes.

## Actual proof-value and type reference audit and cache

Task 4f1450bca6ca45cdb1f65a74b1696378 exit 0. Four roots independently traversed. All unresolved arrays empty. Foundational axioms only propext, Classical.choice, Quot.sound. Distinguish actual declaration dependencies from mere imports. For example the dyadic factor theorem uses gamma control; the computed signed PP tensor uses the partition and whole-cell signed modulus tensor. The retained moving W group theorem uses the original W groups partition; it does not itself use the PP tensor. The all16 numeric threshold is an existing geometric/numeric supplier, not a proof of the analytic estimate.

```text
Full P2 owner imported: false; historical FirstExit reindex imported: false
ROOT ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_signed_PP_tensor; refs 34806; type refs 6536; value refs 34523; unresolved []
AXIOMS [propext, Classical.choice, Quot.sound]
REFERENCE ImbalancedChen.P5Z.All16MarkedCommonFineSource.whole_cell_signed_PP_tensor; type false; value true
REFERENCE ImbalancedChen.P5Z.All16MarkedCommonFineSource.whole_cell_signed_modulus_tensor; type false; value true
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.labelGroups_partition; type false; value true
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_gamma_control; type false; value false
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_dyadic_factors; type false; value false
REFERENCE ImbalancedChen.P5Z.ActualComputedWLocalScale.exists_computed_W_medium_numeric_threshold; type false; value false
REFERENCE ImbalancedChen.P5Z.ActualHBDyadicProductWindow.actual_block_six_slot_window; type false; value false
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.W_groups_partition; type false; value true
ROOT ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_dyadic_factors; refs 33527; type refs 6303; value refs 33246; unresolved []
AXIOMS [propext, Classical.choice, Quot.sound]
REFERENCE ImbalancedChen.P5Z.All16MarkedCommonFineSource.whole_cell_signed_PP_tensor; type false; value false
REFERENCE ImbalancedChen.P5Z.All16MarkedCommonFineSource.whole_cell_signed_modulus_tensor; type false; value false
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.labelGroups_partition; type false; value true
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_gamma_control; type false; value true
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_dyadic_factors; type false; value false
REFERENCE ImbalancedChen.P5Z.ActualComputedWLocalScale.exists_computed_W_medium_numeric_threshold; type false; value false
REFERENCE ImbalancedChen.P5Z.ActualHBDyadicProductWindow.actual_block_six_slot_window; type false; value false
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.W_groups_partition; type false; value true
ROOT ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.exists_computed_all16_medium_numeric_threshold; refs 33345; type refs 6323; value refs 33067; unresolved []
AXIOMS [propext, Classical.choice, Quot.sound]
REFERENCE ImbalancedChen.P5Z.All16MarkedCommonFineSource.whole_cell_signed_PP_tensor; type false; value false
REFERENCE ImbalancedChen.P5Z.All16MarkedCommonFineSource.whole_cell_signed_modulus_tensor; type false; value false
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.labelGroups_partition; type false; value false
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_gamma_control; type false; value false
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_dyadic_factors; type false; value false
REFERENCE ImbalancedChen.P5Z.ActualComputedWLocalScale.exists_computed_W_medium_numeric_threshold; type false; value false
REFERENCE ImbalancedChen.P5Z.ActualHBDyadicProductWindow.actual_block_six_slot_window; type false; value false
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.W_groups_partition; type false; value false
ROOT ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.retained_moving_W_beta_groups; refs 17530; type refs 3561; value refs 17398; unresolved []
AXIOMS [propext, Classical.choice, Quot.sound]
REFERENCE ImbalancedChen.P5Z.All16MarkedCommonFineSource.whole_cell_signed_PP_tensor; type false; value false
REFERENCE ImbalancedChen.P5Z.All16MarkedCommonFineSource.whole_cell_signed_modulus_tensor; type false; value false
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.labelGroups_partition; type false; value false
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_gamma_control; type false; value false
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_dyadic_factors; type false; value false
REFERENCE ImbalancedChen.P5Z.ActualComputedWLocalScale.exists_computed_W_medium_numeric_threshold; type false; value false
REFERENCE ImbalancedChen.P5Z.ActualHBDyadicProductWindow.actual_block_six_slot_window; type false; value false
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.W_groups_partition; type false; value true
ARCHIVE /workspace/line-b-w627-20261206/b-w627-whole-cell-local-20261207.zip 3781203 559d93c109f726a7dd943017f7269a2800c2869d8d298e76c6b8cf1cc1b4c26d
RESTORE_HASH_PASS 79
MODULE ImbalancedChen.P3BMarkedWholeBoxTensor 6db281bc0e51825925b9229d5e96d169e87002cc 22f0fa29d63ea9473a6f3170333d1f0c5d60ddfe10bd7938e1b968d6d490b5bc 190101efe4288c4746e7aae9005449e396305f807ced35be290305c3f1d754de 3060e9961b7fb8872d37eb45a382ffc798892bb1cfffb5017d3ca20295a1e4c2
MODULE ImbalancedChen.P3BAll16WholeCellGeometry 945d9faeed9d04cf279e98894a28aa55662cbc42 9e1c10e4a9027ae0940c3561758e47a56cb4aafa5840084143f424e3403ab90b 95764e53750f5c381c86ec0ce1b0137c18be6d1683ff46203ae7825552e1e70e 8be3bae98b88e66f47dafb07dc076e905ba331efc6c1b4f39bb832f522d2e55e
MODULE ImbalancedChen.P3BAll16WholeCellPP 0bbc2db450346ca372db89e10f370a1eace9cfbc 65eaa49f3aad74789d5d9bce6f341db777c9ffb75efb70c7370c7a6041bc9b7c 00f5d2198de421da1ae23c21825d0d40f6ecd16d888d094ea2a741648f44d287 a7aebda947a4337748701f580433b0460405f07acf73d3ceb509c2af12ff1c36
MODULE ImbalancedChen.P3BAll16ComputedGroups cc9388937e5acbb1e64d7ba85d23ac064159ba33 2eab394512df7a26742e37401b8960edf112b485bca019878362ba0b5f1ae088 e3cbcfb0f1d03127b593d911255f4e991f37f88d140dc00d6f97824a58fffdc8 859acfda7f11745b28c9fdf20e84ac6abe1e6fa3683f2cfa43bd191cd6bb9a27
MODULE ImbalancedChen.P3BAll16ComputedGammaBounds bcece1139c94767e5f918e74821cd68e69cc7fe6 025eacd3bdf907cd6a3530a961b526e43bb8edc2ed8f8db57a56aeafbc281219 5b497352a6be709f79ae8f664543c0aab4e55b5050ddc3c04986c6b208195bee 79ad88aa87b11b4c948555d378cc64facd5f57d7a626108c8cbeb16efc0fb728
MODULE ImbalancedChen.P3BAll16ComputedActiveEndpoints f535471637f4f67e9796da03dc78d69b32a055ce 31e12af576629a3b2c2313c9fc9f7598712b85f89b5736c3c46836623072e1b8 bbbb22a9a4c9f9f14efec16bc4b0fcfe1f15741813f639f65e622a726ff77b76 a736e38cb9a9983e93355d3a13f7fbf2623a3e8b7c3d9adc9da2d8c25553cba9
MODULE ImbalancedChen.P3BAll16ComputedDyadicFactors 1d2d816de0d42df1d6fb69050f5377d8224679e0 8db3221da20003f1fe9085b577a8782122a53261356f0eddbdbc34a1b89de3f8 f70ac6ca5c07c04794d2693d535962713d3a9613b2ccb276da16ecf3d47922fe 938d5f0ea5405f74b46615ec7231affd02534a1f862ee14f0e1803fa8364b152
MODULE ImbalancedChen.P3BAll16ComputedWEndpoints cb66bd80389d57e901d978ca51ffe38311eae3e2 7677e5b8c670f80bc91f1c2981f8e87a3686355bbf75b2fff2f7da5773506eaa acfce209e10adc6a21d63968be32b158723327a4b2589f16d5acc0d4d7968a57 db5782c7bf5550195c22696c8b468dd9bc71dda4f8b33c168e530907733862bf
MODULE ImbalancedChen.P3BAll16ComputedWNumeric 3ac18b2da06834a915cb67717e1b0ceaf715415f 5aeec98d4a977436b251a8caebced8769c1f9ba82727800a20daa2dd401250b5 bb14877303eb9331b4ff4cbfee9178d4184e77203afab826ddda89d24704e1c2 00a18f57481563b77361c8c6e465e6b19c95adb91192407f42e10a0d561537e0
MODULE ImbalancedChen.P3BAll16ComputedSelectedEndpoints 7228bd542499675379e773e502f4ea3d39f202ce d58d9f8fcd31155103e481c2fa1e109c6e1cc3812015f9c4c89c5890803ca541 eb216183c99968b6a627173e54fda5c82b8084dca41280aa60865bcb0079b049 90bd895a03ec25d4f596b68e28668b6a7d456f68ff7d7fd556983f8ec5bbbfd4
MODULE ImbalancedChen.P3BRetainedMovingEndpointGroups 64bfd311e95d1b1b8a64d2552124328eb7492f61 f133f72cf6d38db14ca0be2f35dbf57259dcd1d0479bc37b05ce43ca9f7e111e f7c4d12b8e79e58ec8b9a2842bb7800771b1f5e973dc4b9f256757f30a7ecc7e dbc3ca119e9d7edfb88ee6e00ed497fb324cfc199444ba529a906292f91f9860
RESTORE_IMPORT_AND_DAG_PASS
fbfaf47bc159d8fcd06c52c9f54025e3579ca561c2bc0ad760ab655de5af9b19  /workspace/line-b-w627-20261206/whole-cell-local-20261207/log/AuditWholeCellRoots.log
fbfaf47bc159d8fcd06c52c9f54025e3579ca561c2bc0ad760ab655de5af9b19  /workspace/line-b-w627-20261206/restore-whole-cell-local-20261207/restore-check.log
531623a5aba70c9b298e652bee30f1fcbe80291a0b309be61ce0c242d0189cb6  /workspace/line-b-w627-20261206/restore-whole-cell-local-20261207/checkpoint-manifest.json

```

Actual incremental objects and logs retained in /workspace/line-b-w627-20261206/b-w627-whole-cell-local-20261207.zip, restore-whole-cell-local-20261207. Requires previous matching joint centre archive SHA256 57fa4f73b4bd36955d108516177b472e043143bce4ea46ad376a0b7f51243401, preceding restored base and pinned Mathlib. Not standalone production W627. Release binary upload gate remains unmet; archive is in user's WSL, not a GitHub Release.

## Terminal delta

11 formerly absent local modules now verified; exact same-cell signed tensor, computed dyadic support/unit/coprime conditions, numerical threshold and retained W endpoint group theorem accepted locally. This is reuse/recovery, not 410 new theorems. Frozen F closures 0; S1 terminal closures 0; new numerical coverage 0. Next actual consumer is actual_retained_moving_W_fixed_mesh_groups (existing same-witness candidate, not yet accepted) with actual_retained_moving_W_mesh_inputs and the same literal e,d/fine endpoints; inspect remaining fine-endpoint dependency cut before compiling. Retained mask constancy/separation and crossing-wall error, all-rank uniform mesh, F041 explicit classical spectral input instantiation and complete signed PP remain open. No claim of production install or hUpper. Prior P2 is retired from routine execution. Skill reference attachment unavailable; frozen lock used.
