import ImbalancedChen.Part5OriginalU34H430APreciseAggregate
import ImbalancedChen.Part5OriginalU34H430U3CAggregate
import ImbalancedChen.Part5OriginalU34H430U3tailAggregate
import ImbalancedChen.Part5OriginalU34H430U4CAggregate
import ImbalancedChen.Part5OriginalU34H430RationalBudget

/-!
The kernel-checked full numerical H248→H430 U3/U4 integral certificate.
It partitions the genuine original real integrals into the two A bands,
90 U3-C cells, 48 U3-tail cells plus the knot-50 clamp, and 62 U4-C
appearances.  Historical selected-owner, AP/count and W1/W2 licensing are
separate downstream obligations; no such premise is introduced here.
Consequently this certificate does not by itself close h34, P5.6, or hLower.
-/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
noncomputable section
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem U34H430_full_interval_table_gain_rational_lower :
    ((4977181706014011833704226595829151153034 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (a : ℝ)..(1/3 : ℝ), U3H430TableGain t) +
        (∫ t in (a : ℝ)..(59/250 : ℝ), U4H430TableGain t) := by
  have ha25 : a ≤ (25 / 128 : ℝ) := by
    change (417 / 5000 : ℝ) ≤ 25 / 128
    norm_num
  have ha57 : a ≤ (57 / 224 : ℝ) := by
    change (417 / 5000 : ℝ) ≤ 57 / 224
    norm_num
  have hU3AC :
      (∫ t in (a : ℝ)..(25/128 : ℝ), U3H430TableGain t) +
        (∫ t in (25/128 : ℝ)..(57/224 : ℝ), U3H430TableGain t) =
      (∫ t in (a : ℝ)..(57/224 : ℝ), U3H430TableGain t) :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_U3H430TableGain_exact
          (a) (25/128) le_rfl (by norm_num) ha25)
      (intervalIntegrable_U3H430TableGain_exact
          (25/128) (57/224) ha25 (by norm_num) (by norm_num))
  have hU3all :
      (∫ t in (a : ℝ)..(57/224 : ℝ), U3H430TableGain t) +
        (∫ t in (57/224 : ℝ)..(1/3 : ℝ), U3H430TableGain t) =
      (∫ t in (a : ℝ)..(1/3 : ℝ), U3H430TableGain t) :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_U3H430TableGain_exact
          (a) (57/224) le_rfl (by norm_num) ha57)
      (intervalIntegrable_U3H430TableGain_exact
          (57/224) (1/3) ha57 (by norm_num) (by norm_num))
  have hU4all :
      (∫ t in (a : ℝ)..(25/128 : ℝ), U4H430TableGain t) +
        (∫ t in (25/128 : ℝ)..(59/250 : ℝ), U4H430TableGain t) =
      (∫ t in (a : ℝ)..(59/250 : ℝ), U4H430TableGain t) :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_U4H430TableGain_exact
          (a) (25/128) le_rfl (by norm_num) ha25)
      (intervalIntegrable_U4H430TableGain_exact
          (25/128) (59/250) ha25 (by norm_num) (by norm_num))
  rw [← hU3all, ← hU3AC, ← hU4all,
    h430_219_rational_lower_decomposes]
  have hA := U34_A_precise_two_bands_lower
  unfold U3_A_precise_lower at hA
  linarith only [hA, U3C_full_U3_gain_lower,
    U3tail_full_U3_gain_lower, U4C_full_U4_gain_lower]

theorem U34H430_full_table_gain_rational_lower :
    ((4977181706014011833704226595829151153034 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in Ico a (1 / 3 : ℝ), U3H430TableGain t) +
        (∫ t in Ico a (59 / 250 : ℝ), U4H430TableGain t) := by
  have h := U34H430_full_interval_table_gain_rational_lower
  have hU3 :
      (∫ t in (a : ℝ)..(1/3 : ℝ), U3H430TableGain t) =
        (∫ t in Ico a (1 / 3 : ℝ), U3H430TableGain t) := by
    rw [intervalIntegral.integral_of_le (by norm_num [a]),
      integral_Ico_eq_integral_Ioc]
  have hU4 :
      (∫ t in (a : ℝ)..(59/250 : ℝ), U4H430TableGain t) =
        (∫ t in Ico a (59 / 250 : ℝ), U4H430TableGain t) := by
    rw [intervalIntegral.integral_of_le (by norm_num [a]),
      integral_Ico_eq_integral_Ioc]
  rw [hU3, hU4] at h
  exact h

theorem U34H430_full_table_gain_gt_original_saving :
    (4 : ℝ) *
        ((1332969598935451086936362257 /
            1298074214633706907132624082305024 : ℝ) +
          (282218209595396890358020075 /
            1298074214633706907132624082305024 : ℝ)) <
      (∫ t in Ico a (1 / 3 : ℝ), U3H430TableGain t) +
        (∫ t in Ico a (59 / 250 : ℝ), U4H430TableGain t) := by
  exact lt_trans h430_219_rational_lower_gt_original_saving
    U34H430_full_table_gain_rational_lower

theorem U34H430_original_saved_cost :
    (∫ t in Ico a (1 / 3 : ℝ), U3H430Coefficient t) +
        (∫ t in Ico a (59 / 250 : ℝ), U4H430Coefficient t) +
        (4 : ℝ) *
        ((1332969598935451086936362257 /
            1298074214633706907132624082305024 : ℝ) +
          (282218209595396890358020075 /
            1298074214633706907132624082305024 : ℝ)) <
      (∫ t in Ico a (1 / 3 : ℝ), U3H248Coefficient t) +
        (∫ t in Ico a (59 / 250 : ℝ), U4H248Coefficient t) := by
  exact U34H430_saved_cost_of_strict_integral_certificate _
    U34H430_full_table_gain_gt_original_saving

end
end ImbalancedChen.Part5UpperTables.OriginalU34
