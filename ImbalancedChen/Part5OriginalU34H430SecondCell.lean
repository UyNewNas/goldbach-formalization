import ImbalancedChen.Part5OriginalU34H430GainCell
import ImbalancedChen.Part5OriginalU34H430FirstCellPhysical
import Mathlib.Tactic

/-! Second consecutive original U3-A H248→H430 floor cell. This reuses
the general 200-cell interpretation and exact affine integral primitive.
No h34 prime-counting statement is inferred from the table integral. -/

namespace ImbalancedChen.Part5UpperTables.OriginalU34

open Set MeasureTheory
open ImbalancedChen.Part5UpperTables
open Part5OriginalUpsilon5CausalDictionary (a floorGrid)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem second_cell_mainResidual (t : ℝ)
    (ht : t ∈ Ioo (21167 / 125000 : ℝ) (2698 / 15625 : ℝ)) :
    mainResidual t = (1 / 2 : ℝ) + (-1 / 2 : ℝ) * t := by
  have hmu : t ≤ VariableEnvelope.mu := by
    dsimp [VariableEnvelope.mu]
    linarith only [ht.2]
  unfold mainResidual
  rw [VariableEnvelope.v_eq_A hmu]
  dsimp [VariableEnvelope.A]
  ring

private theorem second_cell_root_range (t : ℝ)
    (ht : t ∈ Ioo (21167 / 125000 : ℝ) (2698 / 15625 : ℝ)) :
    mainResidual t / a ∈ Ioo (floorGrid 198) (floorGrid 199) := by
  rw [second_cell_mainResidual t ht]
  have ha : (0 : ℝ) < a := by norm_num [a]
  have h198 : floorGrid 198 = (124 / 25 : ℝ) := by norm_num [floorGrid]
  have h199 : floorGrid 199 = (249 / 50 : ℝ) := by norm_num [floorGrid]
  rw [h198, h199]
  constructor
  · apply (lt_div_iff₀ ha).mpr
    dsimp [a]
    nlinarith only [ht.2]
  · apply (div_lt_iff₀ ha).mpr
    dsimp [a]
    nlinarith only [ht.1]

theorem H430_minus_H248_cell198 :
    (H430Numerators (198 : Fin 200) - H248Numerators (198 : Fin 200)) =
      (6983099831426656 : ℤ) := by decide

theorem second_U3_A_real_table_gain_eq (t : ℝ)
    (ht : t ∈ Ioo (21167 / 125000 : ℝ) (2698 / 15625 : ℝ)) :
    branchTableGain mainResidual t =
      ((6983099831426656 : ℝ) / (2 ^ 80 : ℝ)) *
      (4 / (((1 / 2 : ℝ) + (-1 / 2 : ℝ) * t) * t)) := by
  have hc := second_cell_root_range t ht
  have h198 : floorGrid 198 = (124 / 25 : ℝ) := by norm_num [floorGrid]
  have h199 : floorGrid 199 = (249 / 50 : ℝ) := by norm_num [floorGrid]
  have hs : mainResidual t / a ∈ Icc (1 : ℝ) 5 := by
    rw [h198, h199] at hc
    constructor <;> linarith only [hc.1, hc.2]
  have h2 : (2 : ℝ) ≤ mainResidual t / a := by
    rw [h198] at hc
    linarith only [hc.1]
  have hh := branchTableGain_eq_literal_open_cell mainResidual t (198 : Fin 200) hs hc h2
  rw [H430_minus_H248_cell198] at hh
  simpa [branchWeight, second_cell_mainResidual t ht] using hh

theorem second_U3_A_cell_ratio :
    (((2698 / 15625 : ℝ) *
        ((1 / 2 : ℝ) + (-1 / 2 : ℝ) * (21167 / 125000))) /
      ((21167 / 125000 : ℝ) *
        ((1 / 2 : ℝ) + (-1 / 2 : ℝ) * (2698 / 15625)))) =
      (671802 : ℝ) / 656177 := by norm_num

theorem second_U3_A_cell_weight_integral :
    (∫ t in (21167 / 125000 : ℝ)..(2698 / 15625 : ℝ),
      4 / (((1 / 2 : ℝ) + (-1 / 2 : ℝ) * t) * t)) =
      8 * Real.log ((671802 : ℝ) / 656177) := by
  have h := affine_weight_interval_integral_log_ratio
      (α := (1 / 2 : ℝ)) (β := (-1 / 2 : ℝ))
      (l := (21167 / 125000 : ℝ)) (u := (2698 / 15625 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [second_U3_A_cell_ratio] at h
  convert h using 1; norm_num

theorem second_U3_A_cell_weighted_gain_gt :
    ((6983099831426656 : ℝ) / (2 ^ 80 : ℝ)) *
      (∫ t in (21167 / 125000 : ℝ)..(2698 / 15625 : ℝ),
        4 / (((1 / 2 : ℝ) + (-1 / 2 : ℝ) * t) * t)) >
      (1 / 1000000000 : ℝ) := by
  rw [second_U3_A_cell_weight_integral]
  have hx : (0 : ℝ) ≤ 15625 / 1327979 := by norm_num
  have hlt : (15625 / 1327979 : ℝ) < 1 := by norm_num
  have hs := Real.sum_range_le_log_div hx hlt 1
  have hratio : (1 + (15625 / 1327979 : ℝ)) / (1 - (15625 / 1327979 : ℝ)) =
      (671802 : ℝ) / 656177 := by norm_num
  rw [hratio] at hs
  have hsum : (∑ i ∈ Finset.range 1,
      ((15625 / 1327979 : ℝ) ^ (2 * i + 1)) / (2 * ↑i + 1)) =
      15625 / 1327979 := by norm_num
  rw [hsum] at hs
  have hlog : (31250 / 1327979 : ℝ) ≤ Real.log ((671802 : ℝ) / 656177) := by
    linarith only [hs]
  have hfac : 0 ≤ ((6983099831426656 : ℝ) / (2 ^ 80 : ℝ)) * 8 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlog hfac
  nlinarith only [hmul]

theorem second_U3_A_real_table_gain_integral :
    (∫ t in (21167 / 125000 : ℝ)..(2698 / 15625 : ℝ),
       branchTableGain mainResidual t) =
      ((6983099831426656 : ℝ) / (2 ^ 80 : ℝ)) *
      (∫ t in (21167 / 125000 : ℝ)..(2698 / 15625 : ℝ),
       4 / (((1 / 2 : ℝ) + (-1 / 2 : ℝ) * t) * t)) := by
  have hlu : (21167 / 125000 : ℝ) ≤ 2698 / 15625 := by norm_num
  calc
    _ = ∫ t in Ioo (21167 / 125000 : ℝ) (2698 / 15625 : ℝ),
        branchTableGain mainResidual t := by
          rw [intervalIntegral.integral_of_le hlu, integral_Ioc_eq_integral_Ioo]
    _ = ∫ t in Ioo (21167 / 125000 : ℝ) (2698 / 15625 : ℝ),
        ((6983099831426656 : ℝ) / (2 ^ 80 : ℝ)) *
        (4 / (((1 / 2 : ℝ) + (-1 / 2 : ℝ) * t) * t)) := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t ht
          exact second_U3_A_real_table_gain_eq t ht
    _ = ((6983099831426656 : ℝ) / (2 ^ 80 : ℝ)) *
        (∫ t in Ioo (21167 / 125000 : ℝ) (2698 / 15625 : ℝ),
          4 / (((1 / 2 : ℝ) + (-1 / 2 : ℝ) * t) * t)) := by
          rw [integral_const_mul]
    _ = _ := by
          rw [intervalIntegral.integral_of_le hlu, integral_Ioc_eq_integral_Ioo]

theorem second_U3_A_real_table_gain_integral_gt :
    (1 / 1000000000 : ℝ) <
      (∫ t in (21167 / 125000 : ℝ)..(2698 / 15625 : ℝ),
        branchTableGain mainResidual t) := by
  rw [second_U3_A_real_table_gain_integral]
  exact second_U3_A_cell_weighted_gain_gt

theorem first_two_U3_A_real_table_gain_gt :
    (2 / 1000000000 : ℝ) <
      (∫ t in (83 / 500 : ℝ)..(21167 / 125000 : ℝ),
        branchTableGain mainResidual t) +
      (∫ t in (21167 / 125000 : ℝ)..(2698 / 15625 : ℝ),
        branchTableGain mainResidual t) := by
  linarith only [first_U3_A_real_table_gain_integral_gt,
    second_U3_A_real_table_gain_integral_gt]

end ImbalancedChen.Part5UpperTables.OriginalU34

