# S1 actual joint BV payment and exact coprime/smoothing suppliers — 2026-12-07

Scope: existing F041/F043 signed AP path, b=3/4. B baseline 07330e90232ae875a34df7464e47773086d39c93. Reuse only existing source, no new mathematical theorem, hypothesis, formula, numerical coverage, production installation, or A/C/G19/S2 modification. No P2 call or 405-module historical dependency rebuild while the user recovers P2 caches. Prior 35 checkpoint module objects hash-matched.

## Exact supplier recovery

Task e1d04af0f7df4730b90b42f07c0445b0 exit 0. Lean 4.33.0-rc1, existing pinned Mathlib. Source blobs checked against the B commit. No source edits.

| Module | Compile s | Axiom audit s | Kernel s | Owned declarations |
|---|---:|---:|---:|---:|
| P3BActualJointBelowHalf | 4.55 | 4.29 | 4.77 | 2 |
| P3ExactCoprimePrimeBV | 2.35 | 2.56 | 3.76 | 3 |
| P5zElevenErrorTransport | 4.12 | 2.05 | 3.21 | 17 |
| P4BSmoothGateUpperStep | 1.72 | 1.80 | 3.14 | 18 |

All compilation and independent leanchecker gates exit 0; 40 owned declarations audited with only propext, Classical.choice, Quot.sound. Two preexisting unused/unreachable tactic warnings in ElevenErrorTransport. No lint cleanup. Compile command lean -j1 --root=<round>/src -o <round>/lib/ImbalancedChen/<module>.olean -i <round>/lib/ImbalancedChen/<module>.ilean <source>. Strict named/owned declaration axiom audits and independent leanchecker --verbose. P3BActualJointBelowHalf is the B source-only overlay, others are unchanged production sources.

## Actual consumers and boundaries

- eventually_original_joint_upper_centre_and_belowHalf_paid: actual joint support/coefficients; reuse centre payment and the original BV prime AP pool theorem at its genuine cutoff. The remaining signed sum over q > panModulusCutoff N L is explicitly preserved. One positive reserve absorbs the centre and low moduli. No claim that the high moduli are paid.
- exists_signed_classical_payment: for a finite subfamily of the genuine BV range, coprime residues and signed coefficients bounded by one, the exact finite-primitive discrepancy has arbitrary fixed log saving. It is not the triple-modulus F041/F043 estimate.
- p5z_eventually_logCube_le_singularNormalization and smoothGateUpperStep_bounds: existing normalization and smoothing suppliers used by P3BActualJointSingleton. No extra estimates or changed definitions.
- Actual root traversal verifies below-half root consumes centre payment, arithmetic support and the original BV pool; exact-coprime root consumes abs_exact_prime_discrepancy_le. Import edges alone are not proof dependencies.

## Actual dependency and recovery evidence

Task 66bfbe8e9d7d4a1e8a077eb5c280c7c9 exit 0.

```text
Full P2 owner imported: false; historical FirstExit reindex imported: false
ROOT ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_original_joint_upper_centre_and_belowHalf_paid; refs 75988; type refs 13097; value refs 75332; unresolved []
AXIOMS [propext, Classical.choice, Quot.sound]
REFERENCE ImbalancedChen.P5Z.OriginalJointPresievedCentrePayment.eventually_original_joint_upper_centre_paid; type false; value true
REFERENCE ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support; type false; value true
REFERENCE ImbalancedChen.part3_chenQuotientPrimeAPError_pool_log_saving; type false; value true
REFERENCE ImbalancedChen.P3ExactCoprimePrimeBV.abs_exact_prime_discrepancy_le; type false; value false
REFERENCE ImbalancedChen.P3ExactCoprimePrimeBV.exact_prime_discrepancy_eq; type false; value false
ROOT ImbalancedChen.P3ExactCoprimePrimeBV.exists_signed_classical_payment; refs 74942; type refs 12856; value refs 74288; unresolved []
AXIOMS [propext, Classical.choice, Quot.sound]
REFERENCE ImbalancedChen.P5Z.OriginalJointPresievedCentrePayment.eventually_original_joint_upper_centre_paid; type false; value false
REFERENCE ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support; type false; value false
REFERENCE ImbalancedChen.part3_chenQuotientPrimeAPError_pool_log_saving; type false; value false
REFERENCE ImbalancedChen.P3ExactCoprimePrimeBV.abs_exact_prime_discrepancy_le; type false; value true
REFERENCE ImbalancedChen.P3ExactCoprimePrimeBV.exact_prime_discrepancy_eq; type false; value false
ROOT ImbalancedChen.p5z_eventually_logCube_le_singularNormalization; refs 42026; type refs 7419; value refs 41670; unresolved []
AXIOMS [propext, Classical.choice, Quot.sound]
REFERENCE ImbalancedChen.P5Z.OriginalJointPresievedCentrePayment.eventually_original_joint_upper_centre_paid; type false; value false
REFERENCE ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support; type false; value false
REFERENCE ImbalancedChen.part3_chenQuotientPrimeAPError_pool_log_saving; type false; value false
REFERENCE ImbalancedChen.P3ExactCoprimePrimeBV.abs_exact_prime_discrepancy_le; type false; value false
REFERENCE ImbalancedChen.P3ExactCoprimePrimeBV.exact_prime_discrepancy_eq; type false; value false
ROOT ImbalancedChen.P4B.smoothGateUpperStep_bounds; refs 13022; type refs 2762; value refs 12896; unresolved []
AXIOMS [propext, Classical.choice, Quot.sound]
REFERENCE ImbalancedChen.P5Z.OriginalJointPresievedCentrePayment.eventually_original_joint_upper_centre_paid; type false; value false
REFERENCE ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support; type false; value false
REFERENCE ImbalancedChen.part3_chenQuotientPrimeAPError_pool_log_saving; type false; value false
REFERENCE ImbalancedChen.P3ExactCoprimePrimeBV.abs_exact_prime_discrepancy_le; type false; value false
REFERENCE ImbalancedChen.P3ExactCoprimePrimeBV.exact_prime_discrepancy_eq; type false; value false
ARCHIVE /workspace/line-b-w627-20261206/b-w627-joint-singleton-bv-20261207.zip 463676 a3b1b44a39bbdf4aaea4034fcc718fb99139985199683abd68b9bf23a11a16c9
RESTORE_HASH_PASS 30
MODULE ImbalancedChen.P3BActualJointBelowHalf 31be44d1ff1a159ac38b2306beba44e1bc61b71a 80aab23053dc7f402d5c0e50d1f2a03a849641b7a6ad408671d87fcaa91cfbb6 c89cdec4c4001c249fd26ae509ad311224cdea4fdedb5155c3d0d1a517a44086 ef7c9296e0a6495081334fe8a8eeec8d219f3834d35f1d98088ac8bd0f1e316e
MODULE ImbalancedChen.P3ExactCoprimePrimeBV 670f7dc031ddcde11433ed469b119c94aa82a9e2 5459dda83ce3092a280b6cf2d86b6b4182f0082a64041646d11d17ccf94eee67 d955a0bf175e0c8ac4206269c30effaec235c2f7dfe494f89938bbe95b9d28b4 5b2e7ebf6fef12f14031874a9898d5f139556a1c8b741851f8c8cb8b8309e481
MODULE ImbalancedChen.P5zElevenErrorTransport 5d098c947b266dac2d2d0d26df11970d98f464df e7aeb142a84d153e9521527419660edfd5b8f294e18af452ef127240e5b03be2 1f577ad62053e672bf5961ac054a729f9ae94aaef6fcc6c76c7a19e9c9745aca 068cd7213345d068f81d1617bf1201331dac51cb6e009727e0f617bffcf7d9b9
MODULE ImbalancedChen.P4BSmoothGateUpperStep 975207ba10a479f6e3c3ac2659922608e30f4d4b 7f51e436ec635bf89fbcf69f02e8c35f8b1a46df1183322f04c61dc69ea43764 c55f340219e01672a9777379a86f1d453956fa9aa3f5d5daf90ddb8caf74ef15 f92a785ed8803ae7fc7b907d66aefbd262fd4c55175f3c29f7cb2446f67cc2fd
RESTORE_IMPORT_AND_DAG_PASS
faa89e956ed88f2d6bde69aa28b64cc3f9e4c7a6dc169c811afd50da043df6ae  /workspace/line-b-w627-20261206/joint-singleton-bv-20261207/log/AuditJointSingletonBV.log
faa89e956ed88f2d6bde69aa28b64cc3f9e4c7a6dc169c811afd50da043df6ae  /workspace/line-b-w627-20261206/restore-joint-singleton-bv-20261207/restore-check.log
9b7d0d03b986291fec2afe6feab0aad06df783e83b310c57e53374fd07704882  /workspace/line-b-w627-20261206/restore-joint-singleton-bv-20261207/checkpoint-manifest.json

```

Incremental actual binary archive, requires previous whole-cell partition archive SHA256 db888ba6624fc191e45714fac354ae2137bffa79e098ab7f0e4b42d1e95ec18a and its restored base. 30 manifested files, restored import and declaration graph identical. WSL local archive, not standalone production or GitHub Release upload. Preserve previous archives.

## Remaining cut

P3BActualJointSingleton still requires P3BPrimeProductSmallTrim and Part3RoughAuxiliarySWNormalization; the former's proper-power chart dependencies and the latter's full SW interface require actual compatible suppliers rather than the focused rough-slot-only overlay. MarkedBoundaryHarmonic additionally needs the original P1AdoptedE0E1ActualSupport and mask geometry. FineEndpoints historical 405-object cut not rebuilt; await user-supplied compatible objects. F041 classical input applicability, F043 full high-modulus signed PP and hUpper remain OPEN. New frozen F closures 0, S1 terminal closures 0, new numerical coverage 0. Reuse-first attachment unavailable; frozen source lock and actual consumer used.
