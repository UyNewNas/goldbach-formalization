# S1 original joint presieve arithmetic support and centre payment — 2026-12-07

Scope: existing F043/F086 joint source upper consumer, b=3/4. B baseline f79f8ed8e3a67bf6b64247583dc94a3f478b3be2. No change to mathematical declarations or hypotheses, frozen formulas, production proof sources, A/C/G19 or S2. No retry or bypass of the previous platform-blocked MarkedWholeBoxTensor transfer.

## Actual source cut and reuse

The preexisting P3BActualP1JointUpperPaid consumer imports P5OriginalJointPresievedCentrePayment, which in turn needs P5OriginalJointPresievedArithmeticSupport, PowerErrorBudget and ChenInitialCorrectionBudget. The last two objects were already present (SHA256 957a033202f3e54bcfebf3417e91dd447e3022bce53d941d407ca0a43f82c6a8, d024895c359db0502209ba24773b7790c2c191cdc7b7e0b378373e49bfb99f03). Reused 21 prior checkpoint modules by object hash. Arithmetic support donor source at 16a367181195e5d27e4523c67d3cb7675c055286, raw blob 73f92e381724382a7258f196d992a844c25891c2, raw SHA256 0ad8c971aed54935adc6683feafd1109a8947b10c9d1a3e4be398532c16739b9, corrected only lexical spacing 0<m.2 to 0 < m.2; initial task ae721ac868ee422a9906a1e81110bd12 failed due to Matroid notation tokenization. CentrePayment exact B overlay blob 1cf801a0c024ed762832a70005b8ec765b6c01f4, no modifications.

## Verified existing supplier statements

Task 3c2fbc63ebca4959a87a1580103a5cd0 exit 0; Lean 4.33.0-rc1 and pinned base Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. Focused lean -j1 --root=<round>/src -o <round>/lib/ImbalancedChen/<module>.olean -i <round>/lib/ImbalancedChen/<module>.ilean <source>; strict owned declaration audit lean -j1 -DwarningAsError=true; independent leanchecker --verbose. All per-module successful gates exit 0.

| Module | Compile s | Audit s | Kernel s | Owned declarations |
|---|---:|---:|---:|---:|
| P5OriginalJointPresievedArithmeticSupport | 5.20 | 4.42 | 4.89 | 3 |
| P5OriginalJointPresievedCentrePayment | 4.67 | 4.38 | 4.85 | 8 |

11 owned declarations audited; only propext, Classical.choice, Quot.sound. actual_joint_arithmetic_support uses the actual nonzero jointPresievedSigma under the existing positive common-beta parameter hypotheses; establishes positive, squarefree, coprime-to-target q, unit amplitude and q < N^(153/256). abs_jointCentre_le_power_log uses this support and actual divisor count to bound the centre by N^(153/256)*log N/log 2. eventually_jointCentre_paid absorbs this into any positive reserve * singularNormalization N uniformly, and eventually_original_joint_upper_centre_paid keeps exactly the original fallback, same density and signed AP. No AP estimate supplied by this proof.

## Actual declaration closure

Task 20cd6842c2324d18aaeb3477192405fb exit 0. Root actual_joint_arithmetic_support: 34580 visited, 6460 type refs, 34298 value refs, unresolved []. Root eventually_original_joint_upper_centre_paid: 44198 visited, 7774 type refs, 43839 value refs, unresolved []. Sets overlap. Both approved foundations only; full P2 owner and historical FirstExit reindex not imported. Actual value ancestors of latter include actual_joint_arithmetic_support, abs_jointCentre_le_power_log, eventually_jointCentre_paid, original_joint_source_upper, parameters_on_joint_row and eventually_powerLog_le_singularNormalization. exists_original_joint_common_beta_model itself is not a value dependency. This is actual integration of the existing centre supplier on the restored local cut, not new global mathematical progress or production W627 acceptance.

## Cache and restore evidence

ARCHIVE /workspace/line-b-w627-20261206/b-w627-joint-centre-20261207.zip 247322 57fa4f73b4bd36955d108516177b472e043143bce4ea46ad376a0b7f51243401
RESTORE_HASH_PASS 19
MODULE ImbalancedChen.P5OriginalJointPresievedArithmeticSupport 16a367181195e5d27e4523c67d3cb7675c055286 73f92e381724382a7258f196d992a844c25891c2 d55ba944627bdc92be7d3ba6cf01e1c853bc7ff84790a40680976f1afcd0a733 c10c3dea37d54c57a434c9e01a2312df3d8041b272a53f55f798060661ebcc6d fd0bfb0e6acf7abf03173d53e86e5a16f08ff4c79cfd421991e27564f1446e81
MODULE ImbalancedChen.P5OriginalJointPresievedCentrePayment f79f8ed8e3a67bf6b64247583dc94a3f478b3be2 1cf801a0c024ed762832a70005b8ec765b6c01f4 2251b2d42faae042fdac5a5654674ee387ba8b4e65e153d4c1413c06d157cff2 931599731bfccc3586f9abee6e12a1400256aeb58a6a3b78a3ea97975714f803 0ec17e1942867b8bc6c2c3e5b45d0f4cfca1eddfe007cd45e99e72144df3b553
RESTORE_IMPORT_AND_DAG_PASS
d71309736e031572f17657cc0bbc338616985defdf44c0402b5c2ccea4e70f15  /workspace/line-b-w627-20261206/joint-centre-20261207/log/AuditJointCentreRoots.log
d71309736e031572f17657cc0bbc338616985defdf44c0402b5c2ccea4e70f15  /workspace/line-b-w627-20261206/restore-joint-centre-20261207/restore-check.log
8abe9c52376bfa91fa4ca3840e36ca69df93d18e69da27e802e6ccd5e3fb5fa7  /workspace/line-b-w627-20261206/restore-joint-centre-20261207/checkpoint-manifest.json
--- a/ImbalancedChen/P5OriginalJointPresievedArithmeticSupport.lean
+++ b/ImbalancedChen/P5OriginalJointPresievedArithmeticSupport.lean
@@ -71,7 +71,7 @@
   have hposP : 0<fullPrefix m.1 := by
     rw [fullPrefix_eq_multiplier]
     exact joint_multiplier_pos hsource
-  have hposR : 0<m.2 := Nat.pos_of_ne_zero hsfR.ne_zero
+  have hposR : 0 < m.2 := Nat.pos_of_ne_zero hsfR.ne_zero
   refine ⟨Nat.mul_pos hposP hposR,(Nat.squarefree_mul hcop).mpr ⟨hsfP,hsfR⟩,
     Nat.coprime_mul_iff_left.mpr ⟨hcopP,hcopR⟩,jointSigma_abs_le_one hN heta E hw _,?_⟩
   obtain ⟨e,heS,d,hd,her,heB,hdc⟩ := actualSmallRoughRho_ne_zero_factors


Actual incremental archive retained in Slava workspace; requires matching previous hb archive SHA256 f3ec7073e6e076c151230d700ddf0ac8b77fae67a6a0b7bea4b133e559681fd6 and preceding base, pinned Mathlib. 19 manifested files verified; isolated restore reproduced identical DAG audit. Release binary upload unavailable; this commit is evidence, not a remote binary backup.

## Terminal delta and remaining boundaries

Existing F043/F086 joint count -> original_joint_upper_centre_paid -> eventually_actual_p1_original_joint_upper_paid. Before: arithmetic support and centre payment absent from local recovered cut. After: both verified with actual centre reserve and same physical coefficient; signed AP, WholeCellGeometry/PP, grouping and final analytic applicability remain open. F044 already SOURCE_CLOSED at fixed source configuration per b14_f044_source_closure_20261202; preserve that credit without repeating its Full87 compile. Full87 fallback witness and gate buffer incompatibility in f043_fallback_cover_audit_20261204 still matter for actual old full coefficient; do not silently substitute the joint presieved 153/256 bound. Prior F041 terminal conditional on ClassicalInputs remains verified in historical evidence, not recovered locally; P2 system_info still returns 429. No new F formulas closed, no new numerical coverage, no new mathematical declarations. No new proof branch. Skill reference attachment unavailable; actual frozen lock and existing source used.
