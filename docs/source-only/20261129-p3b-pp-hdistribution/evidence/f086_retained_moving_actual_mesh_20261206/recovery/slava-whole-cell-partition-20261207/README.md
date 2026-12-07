# S1 exact whole-cell partition and active remainder geometry — 2026-12-07

Scope: existing F043/F086 B cut, b=3/4, baseline b31594482cb3e6f58926d1235b3595b971ca663f. Reuse existing P3BAll16WholeCellPartition on the restored WholeCell chain; no new mathematical declaration, hypothesis, source change, production install, A/C/G19/S2 modification or P2 call. User is separately recovering the old P2 objects. No historical 405-object rebuild started.

## Actual remaining cut

The current missing-import traversal for P3BActualRetainedMovingFineEndpoints (task 3ff55b2aba094f1eb9954989c57b1543, exit 0) found 405 absent modules in the recorded historical cut, not 405 mathematical gaps. Local read-only candidate inventory (task c75f0d822b3c4ba78dadb5c6b10f4fef, exit 0) found filename matches for 38 of these modules; matches are not yet compatible verified objects and were not merged. The fine-endpoint module requires P3BActualRetainedMovingFactorSupport, which imports P3BActualRetainedMovingPresievedLong, in turn requiring the existing historical feedback-count/upper chain. Do not rebuild that chain before evaluating the user's recovered caches.

Independent necessary supplier: P3BAll16WholeCellPartition, used by existing P3BActualMarkedBoundaryHarmonic and the actual P1 singleton signed PP family. Both direct imports have been recovered and verified. Source is the exact B overlay at baseline, blob 5e3906a17f83df6ed1387f4c48106f03e60fef3c, SHA256 19657bd7de72e5c5272e20d74d646a50a47f32838ee00bd760bb8672d97728bf. No proof edits.

## Actual validation

Task 52d1fe6eb40a4f61a8d693fe365aa5f2 exit 0; Lean 4.33.0-rc1. Focused lean -j1 --root=<round>/src -o <round>/lib/ImbalancedChen/P3BAll16WholeCellPartition.olean -i <round>/lib/ImbalancedChen/P3BAll16WholeCellPartition.ilean <source>: 7.37 s. Strict owned declaration audit (lean -j1 -DwarningAsError=true): 4.14 s, 17 declarations. Independent leanchecker --verbose: 5.00 s, exit 0. Root axioms only propext, Classical.choice, Quot.sound.

- certified_wholeCells_partition_signed_error: exact finite complex signed sum on the original jointSupport and jointPresievedSigma; partitions by disjoint certified cells plus Rest, with unchanged keep filter.
- active_whole_cell_remainder_near_faces: every active coefficient not covered by the rank-bounded certified cells has its actual t,e,ps witness and original boundary geometry. No analytic boundary error bound claimed.
- Both actual declaration closures checked separately. The remainder proof uses actual_joint_arithmetic_support and jointSigma_eq_row; the partition root does not use the whole-cell PP tensor as a proof-value dependency. These are complementary inputs to subsequent actual signed PP summation, not proof of F043.

## Audit and actual incremental cache

Task 914be8f3199b445ab27747536916bb24 exit 0.

```text
Full P2 owner imported: false; historical FirstExit reindex imported: false
ROOT ImbalancedChen.P5Z.All16MarkedCommonFineSource.certified_wholeCells_partition_signed_error; refs 34593; type refs 6468; value refs 34311; unresolved []
AXIOMS [propext, Classical.choice, Quot.sound]
REFERENCE ImbalancedChen.P5Z.All16MarkedCommonFineSource.whole_cell_signed_PP_tensor; type false; value false
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_signed_PP_tensor; type false; value false
REFERENCE ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support; type false; value false
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_dyadic_factors; type false; value false
REFERENCE ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSigma_eq_row; type false; value false
ROOT ImbalancedChen.P5Z.All16MarkedCommonFineSource.active_whole_cell_remainder_near_faces; refs 34858; type refs 6520; value refs 34574; unresolved []
AXIOMS [propext, Classical.choice, Quot.sound]
REFERENCE ImbalancedChen.P5Z.All16MarkedCommonFineSource.whole_cell_signed_PP_tensor; type false; value false
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_signed_PP_tensor; type false; value false
REFERENCE ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support; type false; value true
REFERENCE ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_dyadic_factors; type false; value false
REFERENCE ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSigma_eq_row; type false; value true
ARCHIVE /workspace/line-b-w627-20261206/b-w627-whole-cell-partition-20261207.zip 405033 db888ba6624fc191e45714fac354ae2137bffa79e098ab7f0e4b42d1e95ec18a
RESTORE_HASH_PASS 9
MODULE {"module": "ImbalancedChen.P3BAll16WholeCellPartition", "source_commit": "b31594482cb3e6f58926d1235b3595b971ca663f", "git_blob": "5e3906a17f83df6ed1387f4c48106f03e60fef3c", "source_sha256": "19657bd7de72e5c5272e20d74d646a50a47f32838ee00bd760bb8672d97728bf", "raw_source_sha256": "19657bd7de72e5c5272e20d74d646a50a47f32838ee00bd760bb8672d97728bf", "objects": {"olean": "4d59dbe8f153a030dcb4d69cb7b28737c96a868c993ee487cc6e6a490c943e58", "ilean": "91528df8f5f2767b0226530399a4bf87ae86171b45e3e53b1f8ddce98b8148f2"}, "direct_imports": {"ImbalancedChen.P3BAll16ComputedSelectedEndpoints": "eb216183c99968b6a627173e54fda5c82b8084dca41280aa60865bcb0079b049", "ImbalancedChen.P5OriginalJointPresievedArithmeticSupport": "c10c3dea37d54c57a434c9e01a2312df3d8041b272a53f55f798060661ebcc6d"}}
RESTORE_IMPORT_AND_DAG_PASS
ffd40a6d36a775087d99450afe240f5ec4034f302d5554fa3a7ba29217fc0808  /workspace/line-b-w627-20261206/whole-cell-partition-20261207/log/AuditPartitionRoots.log
ffd40a6d36a775087d99450afe240f5ec4034f302d5554fa3a7ba29217fc0808  /workspace/line-b-w627-20261206/restore-whole-cell-partition-20261207/restore-check.log
aee69ff65eaaede16cffa72d31fae7caa158b2fe1160d52cbabece13ccc4d36e  /workspace/line-b-w627-20261206/restore-whole-cell-partition-20261207/checkpoint-manifest.json

```

Archive requires exact preceding whole-cell archive SHA256 559d93c109f726a7dd943017f7269a2800c2869d8d298e76c6b8cf1cc1b4c26d plus restored base and pinned Mathlib. Nine file hashes and isolated import/declaration replay verified. GitHub Release binary upload still unavailable through current connector; this is a WSL-local incremental archive, not a remote backup.

## Terminal delta

Local whole-cell partition/boundary geometry supplier now accepted, exact same-coefficient signed partition and real remainder domain preserved. Next existing consumer P3BActualMarkedBoundaryHarmonic also requires P3BActualJointSingleton, P1AdoptedE0E1ActualSupport, full relevant rough auxiliary SW declarations and totient budget. Inspect/reuse existing objects rather than substituting the previously recovered focused rough-slot-only overlay for the full SW module. Mathematical boundary log saving, actual classical input applicability, retained moving same-witness fine mesh groups, signed PP and hUpper remain open. Newly closed frozen F formulas 0; S1 terminal closures 0; newly certified numerical coverage 0. No scope expansion.
