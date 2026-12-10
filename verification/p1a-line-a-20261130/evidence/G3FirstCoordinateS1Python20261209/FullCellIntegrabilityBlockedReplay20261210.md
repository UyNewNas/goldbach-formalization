# G3 S1 actual full-cell integrability replay — blocked attempts, 2026-12-10

Status: OPEN / NOT_ACCEPTED. Neither attempt passed. No F/S1 root closure or new numerical coverage. Base 8d28ac7a98c2673e0060ef0c657cd424dd6c7a93. No original mathematical source mutation; no G19/C mutation. No new mathematical assumption. Previous actual zero-cutoff Cauchy replay remains the last accepted local proof.

## Exact scope and reproduction
Prior accepted ZeroCutoff.lean (see ActualZeroCutoffCauchyReplay20261210.md), SHA256 d31d653be3d38e8a23fe3b2fbbbd17669cec93aa924f77e37c1b3d3521147f8d. Prepend import Mathlib.MeasureTheory.Integral.IntegralEqImproper, append unchanged namespace prefix of P1OriginalFifthUntruncatedIntegral.lean (blob b7a588f4380f3b45fb9fab05a64e943bbcc397d6) from namespace through tendsto_selectedIntegral_fullSelectedIntegral, close namespace/section and print axioms of truncatedCell_aecover, kernel_nonneg_on_fullCell, cellIntegral_nonneg, integrableOn_kernel_fullCell, tendsto_cellIntegral_fullCellIntegral, tendsto_selectedIntegral_fullSelectedIntegral_sequence, tendsto_selectedIntegral_fullSelectedIntegral. Initial result SHA256 5e51ab59c66af93a3fce5526777d89720d64697cbc91ecfddc8bc81ebe047e09, 251016 bytes, path /workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean. Lean with read-only C/G19 and existing Mathlib roots, 2 CPUs 4096 MiB 180s. First failed on four absent declarations (five error occurrences); sorryAx in failed output is not accepted.

## Repair
Insert before full-integral namespace, using existing exact source bodies under original namespaces. Already present and matched: activeRegion, inactiveRegion, jointRegion_active_iff, p1PrimeTupleMinusProfile_eq_lowerFactor, p1PrimeOwnCubeGatedProfile_eq_profile, truncatedCell_subset_closedBox.
Added original declarations only:
- P1OriginalCoarseFifthJointGeometry b8fe0c8dc9b6a65e1241e445eb7a866dde61a9c4: jointRegion_inactive_iff.
- P1OriginalHistoricalFifthOwnCubeAffineGates e5cd3d4c89f96f9aab0ffa71b860be05ab451cb1: measurableSet_firstLabelRegion, measurableSet_activeRegion, measurableSet_inactiveRegion, jointRegion_eq_active_union_inactive, measurableSet_jointRegion.
- P1HistoricalFifthJointIntegralSign b29231f55a54dbb9864a3721043ef5686f032594: p1PrimeTupleMinusProfile_mono, p1PrimeOwnCubeGatedProfile_mono.
- P1OriginalCoarseFifthCellIntegral 00ccbe1c6746950c7acf12030e15b8e497e48cad: truncatedCell_measurable, continuousOn_cellKernel, integrableOn_cellKernel.
All groups wrapped in namespace ImbalancedChen / noncomputable section / open MeasureTheory Filter Topology Set MathlibNt.SieveTheory / open scoped Classical BigOperators, then respective original subnamespace; P1OriginalFifthIntegral also opens P1OriginalCoarseFifthContinuation. Append before original full-integral namespace. Repaired file /workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean, 257198 bytes, SHA256 08bad16986b9b2d4a3bf34d28f22e5c93a68dae42a9ef8c448151f37f2351947. Second attempt timed out while replaying old prefix, exit 137, 55 already-known axiom reports, no new target result. No evidence that all missing imports are resolved.

## Actual outputs

Task 43431b26e9f14cedb529f0547f3b96ae, failed, exit 1, elapsed 133.551 seconds.
```text
REPLAY=/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean
5e51ab59c66af93a3fce5526777d89720d64697cbc91ecfddc8bc81ebe047e09  /workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean
251016 /workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:322:4: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:361:6: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:385:10: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:385:10: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:545:8: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:545:8: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:531:4: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exp_inverse_div_le_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_actualEuler_normalized_logCoordinate_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_normalizedTailPair_quadratic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_actualMinus_normalized_quadratic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.eventually_log_four_lt_movingCutoff_mul_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.eventually_middle_physical_parameters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_eventually_actualMinus_middle_quadratic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.exists_actualSmallEulerProduct_le_singularSeries_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.actualSmallRosserMinusDensity_ratio_le_selected_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.actualMinus_sub_eq_deficit_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.lowerDeficit_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.abs_actualMinus_sub_le_deficits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.actualMinus_sub_le_old_deficit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.exists_actualMinus_pair_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.tailEnvelope_le_uniform_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.movingCutoff_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.eventually_moving_scale_budgets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.exists_actualT_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualTail.root_covers_actual_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualTail.actual_suzuki_cutoff_all_primes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualTail.actual_suzukiVProduct_eq_euler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualTail.exists_actual_goldbachT_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.lowerDeficit_eq_actualT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.exists_actualMinus_deficit_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:686:62: warning: This simp argument is unused:
  and_assoc

Hint: Omit it from the simp argument list.
  [apply] simp [FirstExitValidSelection, policy_even, thirdHistory]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:773:26: warning: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead
'ImbalancedChen.P1OriginalFifthUniformSmallRemainder.exists_eventually_cellDifference_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1ActualTuple.parent_two_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1OriginalCoarseFifth.original_parent_valid_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1OriginalCoarseFifth.rawLevel_on_fifth_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1OriginalCoarseFifth.mem_candidates_iff_log_on_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalCoarseContinuation.h34Check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.old5_ge_original_third_of_h34Check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1OriginalSmallCoordinate.fifth_numerator_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1OriginalSmallCoordinate.actual_quotient_gt_rpow_of_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.actualPrimeTupleOwnCube_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:1235:61: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:1235:61: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:1451:48: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:1451:60: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:1458:67: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'ImbalancedChen.P1OriginalFifthMiddleShellBinMoment.owner_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellBinMoment.shellBin_subset_prime_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellBinMoment.penultimate_mass_le_linear_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellBinMoment.exists_uniform_original_shell_quadratic_bin_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathlibNt.SieveTheory.MertensTheorem.exists_goldbach_inverse_interval_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.roughPrime_eulerProduct_le_inverseProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.actualPrimeBoxMass_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.P1OriginalFourthMovingPrimeIntervalBound.exists_uniform_reciprocal_interval_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFourthMovingPrimeIntervalBound.actualPrimeReciprocalMass_le_moving_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFourthMovingPrimeIntervalBound.weighted_last_prime_interval_le_terms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:1618:32: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.shellMoment_eq_occupied_bin_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.occupied_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.occupied_lower_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private._stdin.0.ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.reciprocal_square_sum_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.finite_index_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.exists_uniform_original_middle_shell_moment_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:1714:6: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:1714:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
'ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit.moving_index_error_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit.eventually_moving_shell_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit.scalarShellBudget_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit.eventually_scalarShellBudget_le_five_a' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit.exists_original_moving_middle_shell_quadratic_Oa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:1920:10: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:1920:10: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.harmonicFactor_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.exp_neg_movingBudget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.eventually_normalizedMovingMajorant_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.normalizedMovingMajorant_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthPositiveStratumMass.stratumSelectedMass_le_card_mul_primeBoxMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.terminalPrimeMass_le_moving_harmonic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalCoarseFifthContinuation.inherited_fourth_on_selected_fifth_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalCoarseFifthContinuation.effectiveExponent5Q_on_selected_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.sourceBudget_of_log_cutoff_and_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.original_selected_legal_uniform_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:2537:5: warning: Variable name `J5` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _J5

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.exists_originalDifference_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthWeightedSourceReduction.smallRemainder_eq_weighted_actual_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthEnvelopeTerminalReduction.weightedEnvelopeSum_eq_terminalEnvelopeSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:2963:5: warning: Variable name `homega` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _homega

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:2963:26: warning: Variable name `ha` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _ha

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:2964:5: warning: Variable name `hT` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hT

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:2964:18: warning: Variable name `haT` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _haT

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:2967:5: warning: Variable name `h45` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h45

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:2968:5: warning: Variable name `h34` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h34

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:2971:17: warning: Variable name `hN` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hN

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:2971:30: warning: Variable name `hEven` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hEven

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:2972:5: warning: Variable name `hcap` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hcap

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:2973:5: warning: Variable name `hbudget` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hbudget

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:2974:5: warning: Variable name `hlog` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hlog

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.sourceEnvelope_le_uniform_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.terminalEnvelopeSum_le_moving_exp_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.exists_original_smallRemainder_moving_exp_harmonic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.original_smallRemainder_movingCutoff_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.original_smallRemainder_movingCutoff_tendsto_zero_of_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:3294:25: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'ImbalancedChen.P1OriginalFifthMiddleShellRemainderSplit.smallRemainder_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellRemainderSplit.normalized_signedShell_le_sum_quadraticMoments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUniformSmallRemainder.exists_eventually_smallRemainder_abs_le_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:3446:2: warning: Try this: 
  letI̵

The goal is a proposition, so `let` is preferred over `letI`.
The difference between `let` and `letI` is that `letI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
'ImbalancedChen.P1OriginalFifthUniformSmallRemainder.exists_smallRemainder_limsup_le_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUniformSmallRemainder.smallRemainder_limsup_cutoff_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUniformSmallRemainder.tendsto_smallRemainder_limsup_cutoff_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalHistoricalFifthOwnCubeAffineGates.truncated_candidates_filter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.positive_candidates_weighted_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:3654:58: warning: This simp argument is unused:
  and_assoc

Hint: Omit it from the simp argument list.
  [apply] simp [jointRegion, currentExponent, activeRegion, hr]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'ImbalancedChen.P1OriginalHistoricalFifthOwnCubeAffineGates.candidateCell_eq_if' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:3778:5: warning: Variable name `J5` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _J5

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'ImbalancedChen.P1OriginalFifthLimit.sourceRegion_eq_if' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.positiveCellCorrection_eq_box_residual_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.tendsto_test_cube_IcoBox_affineGates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.tendsto_test_original_sourceRegion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.exists_actualSmallRosserMinusDensity_quotient_compact_normalized_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.exists_actualPrimeTupleOwnCubeMinus_uniform_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.tendsto_actualPrimeBoxOwnCubeMinus_error' depends on axioms: [propext, Classical.choice, Quot.sound]
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:4054:2: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'ImbalancedChen.P1OriginalFifthIntegral.continuousOn_gatedProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthIntegral.cellIntegral_eq_gated_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.tendsto_original_box_ownCubeMinus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.tendsto_positiveCellCorrection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalCoarseFifthResidual.actualSaving_eq_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalCoarseFifthResidual.cellCorrection_eq_positiveTruncation_add_smallRemainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.tendsto_positiveCorrection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.actualSaving_eq_positive_add_smallRemainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthLimit.tendsto_actualSaving_sub_smallRemainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:4551:2: warning: Try this: 
  letI̵

The goal is a proposition, so `let` is preferred over `letI`.
The difference between `let` and `letI` is that `letI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
'ImbalancedChen.P1OriginalFifthZeroCutoffLimit.exists_cutoff_difference_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthZeroCutoffLimit.cauchy_selectedIntegral_at_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthZeroCutoffLimit.exists_selectedIntegral_zero_cutoff_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:4674:29: warning: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:4681:5: error(lean.unknownIdentifier): Unknown identifier `HistoricalThirdCoarse.P1OriginalCoarseFifth.measurableSet_jointRegion`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:4714:21: error(lean.unknownIdentifier): Unknown identifier `truncatedCell_measurable`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:4730:36: error(lean.unknownIdentifier): Unknown identifier `p1PrimeOwnCubeGatedProfile_mono`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:4740:28: error(lean.unknownIdentifier): Unknown identifier `truncatedCell_measurable`
/workspace/g3-actual-full-integrability-20261210.wo72XF/FullIntegral.lean:4767:10: error(lean.unknownIdentifier): Unknown identifier `integrableOn_cellKernel`
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.truncatedCell_aecover' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.kernel_nonneg_on_fullCell' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.cellIntegral_nonneg' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.integrableOn_kernel_fullCell' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.tendsto_cellIntegral_fullCellIntegral' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.tendsto_selectedIntegral_fullSelectedIntegral_sequence' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.tendsto_selectedIntegral_fullSelectedIntegral' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]

```

Task 571b12e9e69e48ca8163d242c1f102ac, timed_out, exit 137, elapsed 180.451 seconds.
```text
REUSE activeRegion exact body True
REUSE inactiveRegion exact body True
REUSE jointRegion_active_iff exact body True
ADD ORIGINAL jointRegion_inactive_iff b8fe0c8dc9b6a65e1241e445eb7a866dde61a9c4
ADD ORIGINAL measurableSet_firstLabelRegion e5cd3d4c89f96f9aab0ffa71b860be05ab451cb1
ADD ORIGINAL measurableSet_activeRegion e5cd3d4c89f96f9aab0ffa71b860be05ab451cb1
ADD ORIGINAL measurableSet_inactiveRegion e5cd3d4c89f96f9aab0ffa71b860be05ab451cb1
ADD ORIGINAL jointRegion_eq_active_union_inactive e5cd3d4c89f96f9aab0ffa71b860be05ab451cb1
ADD ORIGINAL measurableSet_jointRegion e5cd3d4c89f96f9aab0ffa71b860be05ab451cb1
REUSE p1PrimeTupleMinusProfile_eq_lowerFactor exact body True
ADD ORIGINAL p1PrimeTupleMinusProfile_mono b29231f55a54dbb9864a3721043ef5686f032594
REUSE p1PrimeOwnCubeGatedProfile_eq_profile exact body True
ADD ORIGINAL p1PrimeOwnCubeGatedProfile_mono b29231f55a54dbb9864a3721043ef5686f032594
ADD ORIGINAL truncatedCell_measurable 00ccbe1c6746950c7acf12030e15b8e497e48cad
REUSE truncatedCell_subset_closedBox exact body True
ADD ORIGINAL continuousOn_cellKernel 00ccbe1c6746950c7acf12030e15b8e497e48cad
ADD ORIGINAL integrableOn_cellKernel 00ccbe1c6746950c7acf12030e15b8e497e48cad
REPLAY=/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean
08bad16986b9b2d4a3bf34d28f22e5c93a68dae42a9ef8c448151f37f2351947  /workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean
257198 /workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:322:4: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:361:6: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:385:10: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:385:10: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:545:8: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:545:8: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:531:4: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exp_inverse_div_le_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_actualEuler_normalized_logCoordinate_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_normalizedTailPair_quadratic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_actualMinus_normalized_quadratic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.eventually_log_four_lt_movingCutoff_mul_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.eventually_middle_physical_parameters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_eventually_actualMinus_middle_quadratic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.exists_actualSmallEulerProduct_le_singularSeries_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.actualSmallRosserMinusDensity_ratio_le_selected_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.actualMinus_sub_eq_deficit_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.lowerDeficit_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.abs_actualMinus_sub_le_deficits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.actualMinus_sub_le_old_deficit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.exists_actualMinus_pair_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.tailEnvelope_le_uniform_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.movingCutoff_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.eventually_moving_scale_budgets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.exists_actualT_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualTail.root_covers_actual_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualTail.actual_suzuki_cutoff_all_primes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualTail.actual_suzukiVProduct_eq_euler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualTail.exists_actual_goldbachT_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.lowerDeficit_eq_actualT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.exists_actualMinus_deficit_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:686:62: warning: This simp argument is unused:
  and_assoc

Hint: Omit it from the simp argument list.
  [apply] simp [FirstExitValidSelection, policy_even, thirdHistory]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:773:26: warning: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead
'ImbalancedChen.P1OriginalFifthUniformSmallRemainder.exists_eventually_cellDifference_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1ActualTuple.parent_two_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1OriginalCoarseFifth.original_parent_valid_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1OriginalCoarseFifth.rawLevel_on_fifth_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1OriginalCoarseFifth.mem_candidates_iff_log_on_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalCoarseContinuation.h34Check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.old5_ge_original_third_of_h34Check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1OriginalSmallCoordinate.fifth_numerator_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.HistoricalThirdCoarse.P1OriginalSmallCoordinate.actual_quotient_gt_rpow_of_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.actualPrimeTupleOwnCube_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:1235:61: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:1235:61: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:1451:48: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:1451:60: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:1458:67: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'ImbalancedChen.P1OriginalFifthMiddleShellBinMoment.owner_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellBinMoment.shellBin_subset_prime_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellBinMoment.penultimate_mass_le_linear_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellBinMoment.exists_uniform_original_shell_quadratic_bin_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathlibNt.SieveTheory.MertensTheorem.exists_goldbach_inverse_interval_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.roughPrime_eulerProduct_le_inverseProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.actualPrimeBoxMass_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.P1OriginalFourthMovingPrimeIntervalBound.exists_uniform_reciprocal_interval_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFourthMovingPrimeIntervalBound.actualPrimeReciprocalMass_le_moving_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFourthMovingPrimeIntervalBound.weighted_last_prime_interval_le_terms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:1618:32: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.shellMoment_eq_occupied_bin_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.occupied_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.occupied_lower_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private._stdin.0.ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.reciprocal_square_sum_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.finite_index_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellFiniteBudget.exists_uniform_original_middle_shell_moment_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:1714:6: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:1714:6: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
'ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit.moving_index_error_tendsto_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit.eventually_moving_shell_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit.scalarShellBudget_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit.eventually_scalarShellBudget_le_five_a' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMiddleShellMovingLimit.exists_original_moving_middle_shell_quadratic_Oa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:1920:10: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-actual-full-integrability-repair-20261210.3Ab938/FullIntegral.lean:1920:10: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.harmonicFactor_bounds' 
```

## Next cost gate
Stop repeating the entire accumulated 239294-byte accepted prefix on each small dependency check. Reuse exact prior replay and compile to a reusable temporary .olean once, if no compatible archived object exists; check source hash, Lean version, imports and real exit/axiom receipts. Independently check small original geometry/measurability and kernel sign/compact suppliers, then import verified prefix and re-elaborate target only; no surrogate mean or assumed integrability. Check whether measurableSet_primeAffineGateRegion is actually imported or must be restored from original source. Actual consumer P1ActualVariableFifthUntruncatedDomination.lean blob 2010d63a0e7b271cf58523de390887df62f7b549 integrableOn_coarseMajorant calls integrableOn_kernel_fullCell with coarse_h34/coarse_h45 and rewrites coarse_old5_eq_seed/coarseCap5_cast. This is the necessary root of this local chain; same-coarse mean equalities beyond it are not required merely for domination. Full corrected variable-old integral remains OPEN. No claim of module acceptance or transitive kernel verification.
