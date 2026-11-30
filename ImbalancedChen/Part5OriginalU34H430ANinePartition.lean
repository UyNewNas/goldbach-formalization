import ImbalancedChen.Part5OriginalU34H430ANineCells
import Mathlib.Tactic

/-! The nine original U3-A active table cells telescope exactly to the
single real interval from 83/500 to the v-envelope switch mu=25/128.
All endpoint singletons have null volume measure. No count estimate. -/

namespace ImbalancedChen.Part5UpperTables.OriginalU34
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a)

private theorem integrableOn_mainA_table_gain :
    IntegrableOn (branchTableGain mainResidual) (Ico a (59 / 250 : ℝ)) := by
  have h : IntegrableOn
      (fun t => U4H248Coefficient t - U4H430Coefficient t)
      (Ico a (59 / 250 : ℝ)) :=
    integrableOn_U4H248Coefficient.sub integrableOn_U4H430Coefficient
  have heq : (fun t => U4H248Coefficient t - U4H430Coefficient t) =
      branchTableGain mainResidual := by
    funext t
    exact (branchTableGain_eq_difference mainResidual t).symm
  rw [← heq]
  exact h

private theorem intervalIntegrable_mainA_table_gain (l u : ℝ)
    (hl : a ≤ l) (hu : u ≤ (59 / 250 : ℝ)) (hlu : l ≤ u) :
    IntervalIntegrable (branchTableGain mainResidual) volume l u := by
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le hlu).2
  apply integrableOn_mainA_table_gain.mono_set
  intro t ht
  exact ⟨hl.trans ht.1, ht.2.trans_le hu⟩

theorem U3_A_nine_integrals_eq_merged :
    U3_A_nine_positive_atom_gains =
    (∫ t in (83/500 : ℝ)..(25/128 : ℝ),
      branchTableGain mainResidual t) := by
  unfold U3_A_nine_positive_atom_gains
  rw [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mainA_table_gain (83/500 : ℝ) (21167/125000 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))
    (intervalIntegrable_mainA_table_gain (21167/125000 : ℝ) (2698/15625 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))]
  rw [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mainA_table_gain (83/500 : ℝ) (2698/15625 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))
    (intervalIntegrable_mainA_table_gain (2698/15625 : ℝ) (22001/125000 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))]
  rw [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mainA_table_gain (83/500 : ℝ) (22001/125000 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))
    (intervalIntegrable_mainA_table_gain (22001/125000 : ℝ) (22418/125000 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))]
  rw [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mainA_table_gain (83/500 : ℝ) (22418/125000 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))
    (intervalIntegrable_mainA_table_gain (22418/125000 : ℝ) (22835/125000 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))]
  rw [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mainA_table_gain (83/500 : ℝ) (22835/125000 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))
    (intervalIntegrable_mainA_table_gain (22835/125000 : ℝ) (23252/125000 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))]
  rw [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mainA_table_gain (83/500 : ℝ) (23252/125000 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))
    (intervalIntegrable_mainA_table_gain (23252/125000 : ℝ) (23669/125000 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))]
  rw [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mainA_table_gain (83/500 : ℝ) (23669/125000 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))
    (intervalIntegrable_mainA_table_gain (23669/125000 : ℝ) (24086/125000 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))]
  rw [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mainA_table_gain (83/500 : ℝ) (24086/125000 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))
    (intervalIntegrable_mainA_table_gain (24086/125000 : ℝ) (25/128 : ℝ) (by norm_num [a]) (by norm_num) (by norm_num))]


theorem U3_A_inactive_prefix_gain_eq_zero :
    (∫ t in a..(83/500 : ℝ), branchTableGain mainResidual t) = 0 := by
  have hle : a ≤ (83/500 : ℝ) := by norm_num [a]
  calc
    _ = ∫ t in Ioo a (83/500 : ℝ), branchTableGain mainResidual t := by
      rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    _ = ∫ t in Ioo a (83/500 : ℝ), (0:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have hmu : t ≤ VariableEnvelope.mu := by
        dsimp [VariableEnvelope.mu]
        linarith only [ht.2]
      have hr : mainResidual t = (1-t)/2 := by
        unfold mainResidual
        rw [VariableEnvelope.v_eq_A hmu]
        dsimp [VariableEnvelope.A]
        ring
      have hQ : (5:ℝ) < mainResidual t / a := by
        rw [hr]
        apply (lt_div_iff₀ (by norm_num [a] : (0:ℝ)<a)).mpr
        dsimp [a]
        nlinarith only [ht.2]
      have hmax : (5:ℝ) < max 2 (mainResidual t / a) :=
        lt_of_lt_of_le hQ (le_max_right _ _)
      have hz (nums : Fin 200 → ℤ) :
          upperRoot nums (mainResidual t/a) = 0 := by
        unfold upperRoot
        apply upperFloor_outside nums
        intro hh
        exact (not_le_of_gt hmax) hh.2
      simp only [branchTableGain, hz, sub_self, zero_mul]
    _ = 0 := by simp

theorem U3_A_entire_interval_gain_gt :
    (9/1000000000 : ℝ) <
      (∫ t in a..(25/128 : ℝ), branchTableGain mainResidual t) := by
  have hsplit :
    (∫ t in a..(83/500 : ℝ), branchTableGain mainResidual t) +
      (∫ t in (83/500 : ℝ)..(25/128 : ℝ), branchTableGain mainResidual t) =
    (∫ t in a..(25/128 : ℝ), branchTableGain mainResidual t) :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mainA_table_gain a (83/500)
        (le_refl _) (by norm_num) (by norm_num [a]))
      (intervalIntegrable_mainA_table_gain (83/500) (25/128)
        (by norm_num [a]) (by norm_num) (by norm_num))
  rw [U3_A_inactive_prefix_gain_eq_zero, zero_add] at hsplit
  rw [← hsplit, ← U3_A_nine_integrals_eq_merged]
  exact U3_A_nine_positive_atom_gains_gt

/-- The literal U3 and U4 A-range both use the same actual mainResidual,
with the same H248/H430 arrays. The 18 positive atoms are counted as
nine per upper band, not as an unproved prime-counting inequality. -/
theorem U34_A_entire_two_bands_gain_gt :
    (18/1000000000 : ℝ) <
      (∫ t in a..(25/128 : ℝ), U3H430TableGain t) +
      (∫ t in a..(25/128 : ℝ), U4H430TableGain t) := by
  have hle : a ≤ (25/128 : ℝ) := by norm_num [a]
  have hU3 : (∫ t in a..(25/128 : ℝ), U3H430TableGain t) =
      (∫ t in a..(25/128 : ℝ), branchTableGain mainResidual t) := by
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hcut : t < tailCutoff := by
      have hh : (25/128 : ℝ) < tailCutoff := by norm_num [tailCutoff]
      exact ht.2.trans hh
    simp [U3H430TableGain, hcut, not_le.mpr hcut]
  have hU4 : (∫ t in a..(25/128 : ℝ), U4H430TableGain t) =
      (∫ t in a..(25/128 : ℝ), branchTableGain mainResidual t) := rfl
  rw [hU3, hU4]
  have h := U3_A_entire_interval_gain_gt
  linarith


end ImbalancedChen.Part5UpperTables.OriginalU34
