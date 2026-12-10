# G3 S1 moving-parameter and actual middle-shell replay — 2026-12-10

Status: ISOLATED_ACTUAL_PROVIDER_REPLAY_PASS. Not full module or G3 acceptance. Full imported-object source provenance and independent leanchecker verification remain open.

Base 927eed76a16493697185ebc873d2b944bc77ccdc. Source blobs: moving scale f6f22298235d195f0213650759092bb7f65a5e62; pointwise 9a3d8fa76d1762fb0d0013a84e56bcd7c43962bf. Previous exact source from ActualMinusNormalizedReplay20261210.md, SHA256 7f27e5cded589b5e74f2883069cf06acd40e0673adb13a5ff3f1442debadd1fb checked before reuse. Add original scalar moving-scale declarations immediately before the pointwise namespace; restore its original open P1OriginalFifthMovingScaleLimit; insert the original pointwise suffix before the noncomputable section end. No original statement/proof changes, no new mathematical hypotheses. The resulting replay SHA256 509e6aa8ea175c4f85061330a5e4b0ceda5ea9caab98ac53c862daa6c81c11dc. Exact incremental source and placement below.

Task 31ae45fc06ab4159b131ed5b03b7044d, exit 0, elapsed 14.792s, 2 CPUs, 4096 MiB request, timeout 90s. Command lean /workspace/g3-moving-parameters-replay-20261210.SuFCBi/MovingReplay.lean with existing /workspace/g19-runtime/lib and Mathlib package object roots, read-only. No bulk build; no G19 changes.

## Insert before pointwise namespace
```lean
namespace ImbalancedChen.P1OriginalFifthMovingScaleLimit
noncomputable section
open Filter Topology
def movingBudget (N : ℕ) : ℝ := 8 * Real.log (Real.log (N : ℝ))

def movingCutoff (omega : ℝ) (N : ℕ) : ℝ :=
  omega / (16 * Real.log (Real.log (N : ℝ)))

abbrev evenTargets : Filter ℕ :=
  atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}

private theorem tendsto_log_nat :
    Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_loglog_nat :
    Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

/-- The moving cutoff genuinely decreases to zero for every fixed omega. -/
theorem movingCutoff_tendsto_zero (omega : ℝ) :
    Tendsto (movingCutoff omega) atTop (𝓝 0) := by
  exact (tendsto_loglog_nat.const_mul_atTop
    (by norm_num : (0 : ℝ) < 16)).const_div_atTop omega

/-- All source-budget inequalities are established from logarithmic growth.
They are uniform in the enumeration cap and do not mention prime tuples. -/
theorem eventually_moving_scale_budgets (omega : ℝ) (homega : 0 < omega) :
    ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ 0 < movingCutoff omega N ∧ movingCutoff omega N ≤ omega / 6 ∧
      2 ≤ movingBudget N ∧ movingCutoff omega N * movingBudget N ≤ omega / 2 ∧
      (movingBudget N) ^ 13 ≤ (omega / 2) * Real.log (N : ℝ) ∧
      Real.exp 1 ≤ (omega / 2) * Real.log (N : ℝ) := by
  have hp : Tendsto (fun x : ℝ => (8 * Real.log x) ^ 13 / x)
      atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => (Real.log x) ^ 13 / x)
        atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 13 one_ne_zero
    convert h.const_mul ((8 : ℝ) ^ 13) using 1 <;> try simp only [mul_zero]
    funext x
    ring
  have hpower := (hp.comp tendsto_log_nat).eventually
    (gt_mem_nhds (half_pos homega))
  have hlog := (tendsto_log_nat.const_mul_atTop (half_pos homega)).eventually
    (eventually_ge_atTop (Real.exp 1))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hpower, hlog,
    tendsto_loglog_nat.eventually (eventually_ge_atTop 1)] with N hN hpN hlN hllN
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hll : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hprod : movingCutoff omega N * movingBudget N = omega / 2 := by
    unfold movingCutoff movingBudget
    field_simp [hll.ne']
    <;> ring
  refine ⟨hN, div_pos homega (by positivity), ?_, ?_, hprod.le, ?_, hlN⟩
  · unfold movingCutoff
    apply (div_le_iff₀ (by positivity : 0 < 16 * Real.log (Real.log (N : ℝ)))).mpr
    have hm := mul_le_mul_of_nonneg_left hllN homega.le
    nlinarith
  · unfold movingBudget
    linarith
  · exact ((div_lt_iff₀ hlogN).mp hpN).le


end
end ImbalancedChen.P1OriginalFifthMovingScaleLimit
```

## Insert before pointwise section end (restore original open P1OriginalFifthMovingScaleLimit)
```lean
/-- The terminal prime 3, and every y<4, is eventually outside the middle
shell. This follows from its actual logarithmic lower cutoff. -/
theorem eventually_log_four_lt_movingCutoff_mul_log
    (omega : ℝ) (homega : 0 < omega) :
    ∀ᶠ N : ℕ in atTop,
      Real.log 4 < movingCutoff omega N * Real.log (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) /
      Real.log (N : ℝ)) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa only [pow_one, one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hh.comp hlog
  have hfour : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hsmall := hratio.eventually (gt_mem_nhds
    (div_pos homega (mul_pos (by norm_num : (0 : ℝ) < 16) hfour)))
  filter_upwards [hsmall, eventually_moving_scale_budgets omega homega]
    with N hs hb
  obtain ⟨hN, _ha0, _ha, hT, _haT, _hbudget, _hsourceLog⟩ := hb
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hll : 0 < Real.log (Real.log (N : ℝ)) := by
    unfold movingBudget at hT
    linarith
  have hm := (div_lt_div_iff₀ hlogN (by positivity : 0 < 16 * Real.log (4 : ℝ))).mp hs
  rw [movingCutoff, div_mul_eq_mul_div]
  apply (lt_div_iff₀ (by positivity : 0 < 16 * Real.log (Real.log (N : ℝ)))).mpr
  nlinarith only [hm]

/-- Both actual residual source budgets, both strict physical square gates,
and y>=4 are consequences of the middle shell and the common physical
lower level. Thresholds depend only on omega, not on a,y or either R. -/
theorem eventually_middle_physical_parameters (omega : ℝ) (homega : 0 < omega) :
    ∀ᶠ N : ℕ in atTop, 1 < N ∧ ∀ y Rold Rnew a : ℝ,
      0 < y → a ≤ omega / 6 →
      movingCutoff omega N ≤ logCoordinate N y → logCoordinate N y < a →
      (N : ℝ) ^ (omega / 2) ≤ Rold → (N : ℝ) ^ (omega / 2) ≤ Rnew →
      4 ≤ y ∧ sourceBudget y Rold (tupleBudget omega N y) ∧
        sourceBudget y Rnew (tupleBudget omega N y) ∧ y ^ 2 < Rold ∧ y ^ 2 < Rnew := by
  filter_upwards [eventually_moving_scale_budgets omega homega,
    eventually_log_four_lt_movingCutoff_mul_log omega homega] with N hb hf
  obtain ⟨hN, ha0, _ha, hL, _haL, hLbudget, hSourceLog⟩ := hb
  have hN' : 1 < N := by omega
  refine ⟨hN', ?_⟩
  intro y Rold Rnew a hy ha hmiddle hsmall hold hnew
  have hn : (1 : ℝ) < N := by exact_mod_cast hN'
  have hn0 : (0 : ℝ) < N := by linarith
  have hlogN := Real.log_pos hn
  have hx : 0 < logCoordinate N y := ha0.trans_le hmiddle
  have hlogy : Real.log (4 : ℝ) < Real.log y :=
    hf.trans_le ((le_div_iff₀ hlogN).mp hmiddle)
  have hy4 : 4 ≤ y := by
    have hh := Real.exp_lt_exp.mpr hlogy
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.exp_log hy] at hh
    exact hh.le
  have hlogy0 : 0 < Real.log y := Real.log_pos (by linarith)
  have hT : 2 < tupleBudget omega N y := by
    unfold tupleBudget
    apply (lt_div_iff₀ (by positivity : 0 < 2 * logCoordinate N y)).mpr
    linarith
  have hll : 0 < Real.log (Real.log (N : ℝ)) := by
    unfold movingBudget at hL
    linarith
  have hprod : movingCutoff omega N * movingBudget N = omega / 2 := by
    unfold movingCutoff movingBudget
    field_simp [hll.ne']
    <;> ring
  have hTL : tupleBudget omega N y ≤ movingBudget N := by
    have hm := mul_le_mul_of_nonneg_right hmiddle (show 0 ≤ movingBudget N by linarith)
    rw [hprod] at hm
    unfold tupleBudget
    apply (div_le_iff₀ (by positivity : 0 < 2 * logCoordinate N y)).mpr
    nlinarith only [hm]
  have hTbudget : (tupleBudget omega N y) ^ 13 ≤ (omega / 2) * Real.log (N : ℝ) :=
    (pow_le_pow_left₀ (by linarith : 0 ≤ tupleBudget omega N y) hTL 13).trans hLbudget
  have hpower : y ^ tupleBudget omega N y = (N : ℝ) ^ (omega / 2) := by
    rw [Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hn0]
    congr 1
    unfold tupleBudget logCoordinate
    field_simp [hlogN.ne', hlogy0.ne']
    <;> ring
  have hlogR : ∀ R : ℝ, (N : ℝ) ^ (omega / 2) ≤ R →
      (omega / 2) * Real.log (N : ℝ) ≤ Real.log (Nat.ceil R : ℝ) := by
    intro R hR
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hn0 (omega / 2))
      (hR.trans (Nat.le_ceil R))
    simpa only [Real.log_rpow hn0] using hh
  have hbo : sourceBudget y Rold (tupleBudget omega N y) :=
    ⟨hT.le, hpower.le.trans hold, hTbudget.trans (hlogR Rold hold),
      hSourceLog.trans (hlogR Rold hold)⟩
  have hbn : sourceBudget y Rnew (tupleBudget omega N y) :=
    ⟨hT.le, hpower.le.trans hnew, hTbudget.trans (hlogR Rnew hnew),
      hSourceLog.trans (hlogR Rnew hnew)⟩
  have hsquare : y ^ 2 < (N : ℝ) ^ (omega / 2) := by
    rw [← hpower]
    simpa only [Real.rpow_two] using
      Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < y) hT
  exact ⟨hy4, hbo, hbn, hsquare.trans_le hold, hsquare.trans_le hnew⟩

/-- Direct middle-shell actual-source API: only the physical lower-level
gap remains for the original corrected carrier to supply. Legal budgets,
the exceptional small terminal primes, and both strict gates are handled. -/
theorem exists_eventually_actualMinus_middle_quadratic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ omega : ℝ, 0 < omega →
      ∀ᶠ N : ℕ in atTop, ∀ cap : ℕ, Even N → ∀ y Rold Rnew a : ℝ,
      0 < y → y ≤ (cap : ℝ) → a ≤ omega / 6 →
      movingCutoff omega N ≤ logCoordinate N y → logCoordinate N y < a →
      (N : ℝ) ^ (omega / 2) ≤ Rold → (N : ℝ) ^ (omega / 2) ≤ Rnew →
      |(actualSmallRosserMinusDensity N cap y Rnew -
          actualSmallRosserMinusDensity N cap y Rold) * Real.log (N : ℝ) / singularSeries N| ≤
        (C / omega ^ 3) * (logCoordinate N y) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_actualMinus_normalized_quadratic_bound
  refine ⟨C, hC, ?_⟩
  intro omega homega
  filter_upwards [eventually_middle_physical_parameters omega homega] with N hparameters
  intro cap hEven y Rold Rnew a hy hcap ha hmiddle hsmall hold hnew
  obtain ⟨hy4, ho, hn, _hgo, _hgn⟩ := hparameters.2
    y Rold Rnew a hy ha hmiddle hsmall hold hnew
  exact hbound omega homega N cap hparameters.1 hEven y Rold Rnew hy4 hcap ho hn

```

## Append audit commands
```lean
#print axioms ImbalancedChen.P1OriginalFifthMovingScaleLimit.eventually_moving_scale_budgets
#print axioms ImbalancedChen.P1FifthMiddleNormalizedPointwise.eventually_log_four_lt_movingCutoff_mul_log
#print axioms ImbalancedChen.P1FifthMiddleNormalizedPointwise.eventually_middle_physical_parameters
#print axioms ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_eventually_actualMinus_middle_quadratic_bound
```

## Actual output
```text
7f27e5cded589b5e74f2883069cf06acd40e0673adb13a5ff3f1442debadd1fb  /workspace/g3-actual-minus-replay-20261210.zYF3bg/ActualMinusReplay.lean
REPLAY=/workspace/g3-moving-parameters-replay-20261210.SuFCBi/MovingReplay.lean
509e6aa8ea175c4f85061330a5e4b0ceda5ea9caab98ac53c862daa6c81c11dc  /workspace/g3-moving-parameters-replay-20261210.SuFCBi/MovingReplay.lean
/workspace/g3-moving-parameters-replay-20261210.SuFCBi/MovingReplay.lean:326:4: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-moving-parameters-replay-20261210.SuFCBi/MovingReplay.lean:373:6: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
/workspace/g3-moving-parameters-replay-20261210.SuFCBi/MovingReplay.lean:397:10: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-moving-parameters-replay-20261210.SuFCBi/MovingReplay.lean:397:10: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-moving-parameters-replay-20261210.SuFCBi/MovingReplay.lean:565:8: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/workspace/g3-moving-parameters-replay-20261210.SuFCBi/MovingReplay.lean:565:8: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/workspace/g3-moving-parameters-replay-20261210.SuFCBi/MovingReplay.lean:551:4: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'ImbalancedChen.P1OriginalSmallCutoffActualTail.exists_actual_goldbachT_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.lowerDeficit_eq_actualT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalSmallCutoffActualLowerTail.exists_actualMinus_pair_exp_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_actualMinus_normalized_quadratic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingScaleLimit.eventually_moving_scale_budgets' depends on axioms: [propext,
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
```

## Terminal delta
Two additional local chain nodes (moving physical parameter legality and actual middle-shell pointwise bound) and two required scalar suppliers re-elaborated with only propext, Classical.choice, Quot.sound. Prior results not counted twice. The actual middle-shell theorem still requires physical lower residual level N^(omega/2) for both levels; no claim these hypotheses have been discharged for the original tuple carrier. Next: verify the original carrier instantiation / exact exists_eventually_cellDifference_quadratic and its actual suppliers, then the selected-integral convergence chain. No new F or S1 root closure; no numerical coverage. No expansion of scope.
