import ImbalancedChen.Part5OriginalU34H430APreciseEight
import ImbalancedChen.Part5OriginalU34H430ThirdCellNineTerm
import ImbalancedChen.Part5OriginalU34H430ANinePartition
import Mathlib.Tactic

/-! High-precision nine-term lower for the ORIGINAL A-band, with all nine
actual atom integrals, preserving the tiny h34 numerical slack. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem local_integrable_mainA_table_gain :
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

private theorem local_intervalIntegrable_mainA (l u : ℝ)
    (hl : a ≤ l) (hu : u ≤ (59 / 250 : ℝ)) (hlu : l ≤ u) :
    IntervalIntegrable (branchTableGain mainResidual) volume l u := by
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le hlu).2
  apply local_integrable_mainA_table_gain.mono_set
  intro t ht
  exact ⟨hl.trans ht.1, ht.2.trans_le hu⟩

noncomputable def U3_A_precise_lower : ℝ := (10714937921194803592502135540890472747 : ℝ)/(10^45 : ℝ)

theorem U3_A_precise_integral_lower :
    U3_A_precise_lower <
      (∫ t in a..(25/128 : ℝ), branchTableGain mainResidual t) := by
  have hsplit :
    (∫ t in a..(83/500 : ℝ), branchTableGain mainResidual t) +
      (∫ t in (83/500 : ℝ)..(25/128 : ℝ), branchTableGain mainResidual t) =
    (∫ t in a..(25/128 : ℝ), branchTableGain mainResidual t) :=
    intervalIntegral.integral_add_adjacent_intervals
      (local_intervalIntegrable_mainA a (83/500)
        (le_refl _) (by norm_num) (by norm_num [a]))
      (local_intervalIntegrable_mainA (83/500) (25/128)
        (by norm_num [a]) (by norm_num) (by norm_num))
  rw [U3_A_inactive_prefix_gain_eq_zero, zero_add] at hsplit
  rw [← hsplit, ← U3_A_nine_integrals_eq_merged]
  unfold U3_A_nine_positive_atom_gains U3_A_precise_lower
  linarith only [
    U3_A_cell199_nine_term_gain_gt,
    U3_A_cell198_nine_term_gain_gt,
    third_U3_A_real_table_gain_nine_term_cert,
    U3_A_cell196_nine_term_gain_gt,
    U3_A_cell195_nine_term_gain_gt,
    U3_A_cell194_nine_term_gain_gt,
    U3_A_cell193_nine_term_gain_gt,
    U3_A_cell192_nine_term_gain_gt,
    U3_A_cell191_nine_term_gain_gt]

theorem U34_A_precise_two_bands_lower :
    2*U3_A_precise_lower <
      (∫ t in a..(25/128 : ℝ), U3H430TableGain t) +
      (∫ t in a..(25/128 : ℝ), U4H430TableGain t) := by
  have hab : a ≤ (25/128 : ℝ) := by norm_num [a]
  have hU3 : (∫ t in a..(25/128 : ℝ), U3H430TableGain t) =
      (∫ t in a..(25/128 : ℝ), branchTableGain mainResidual t) := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hcut : t < tailCutoff := by
      have hh : (25/128 : ℝ) < tailCutoff := by norm_num [tailCutoff]
      exact ht.2.trans hh
    simp [U3H430TableGain, hcut, not_le.mpr hcut]
  have hU4 : (∫ t in a..(25/128 : ℝ), U4H430TableGain t) =
      (∫ t in a..(25/128 : ℝ), branchTableGain mainResidual t) := rfl
  rw [hU3,hU4]
  linarith only [U3_A_precise_integral_lower]

end ImbalancedChen.Part5UpperTables.OriginalU34
