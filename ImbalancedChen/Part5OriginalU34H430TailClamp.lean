import ImbalancedChen.Part5OriginalU34H430ClampKnot
import ImbalancedChen.Part5OriginalU34H430AffinePrimitive
import ImbalancedChen.Part5OriginalU34H430LogInterval
import ImbalancedChen.Part5OriginalU34H430IntegralOrder
import Mathlib.Tactic

/-!
The genuine positive-measure U3-tail max-two clamp, on
(833/2500, 1/3). The H248 and H430 values are the adjacent-minimum at
knot 50, not the value of a purported open floor cell.
Only a numerical table-integral consequence is established here.
-/

namespace ImbalancedChen.Part5UpperTables.OriginalU34

open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a floorKnotValue floorValue)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem H248_knot50_exact :
    floorKnotValue H248Numerators (50 : Fin 201) =
      (37051106177624312459104 : ℝ) / (2 ^ 80 : ℝ) := by
  have h49 : H248Numerators (49 : Fin 200) =
      (37051106177624312459104 : ℤ) := by decide
  have h50 : H248Numerators (50 : Fin 200) =
      (37051106177624312459104 : ℤ) := by decide
  simp [floorKnotValue, floorValue, h49, h50]

private theorem H430_knot50_exact :
    floorKnotValue H430Numerators (50 : Fin 201) =
      (37052565421922458792801 : ℝ) / (2 ^ 80 : ℝ) := by
  have h49 : H430Numerators (49 : Fin 200) =
      (37052565421922458792801 : ℤ) := by decide
  have h50 : H430Numerators (50 : Fin 200) =
      (37052565421922458792801 : ℤ) := by decide
  simp [floorKnotValue, floorValue, h49, h50]

theorem H430_minus_H248_clamp_knot50 :
    floorKnotValue H430Numerators (50 : Fin 201) -
      floorKnotValue H248Numerators (50 : Fin 201) =
      (1459244298146333697 : ℝ) / (2 ^ 80 : ℝ) := by
  rw [H248_knot50_exact, H430_knot50_exact]
  ring

theorem tail_clamp_pointwise (t : ℝ)
    (ht : t ∈ Ioo (833 / 2500 : ℝ) (1 / 3 : ℝ)) :
    branchTableGain tailResidual t =
      ((1459244298146333697 : ℝ) / (2 ^ 80 : ℝ)) *
        (4 / (((1 / 2 : ℝ) + (-1 : ℝ) * t) * t)) := by
  have hclamp : tailResidual t / a ≤ (2 : ℝ) := by
    dsimp [tailResidual, a]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417 / 5000)).mpr
    nlinarith only [ht.1]
  have hb := upperRoot_eq_knot50_of_le_two H430Numerators hclamp
  have ha := upperRoot_eq_knot50_of_le_two H248Numerators hclamp
  unfold branchTableGain
  rw [hb, ha, H430_minus_H248_clamp_knot50]
  dsimp [branchWeight, tailResidual]
  ring

theorem tail_clamp_integral_eq_log :
    (∫ t in (833 / 2500 : ℝ)..(1 / 3 : ℝ), branchTableGain tailResidual t) =
      ((1459244298146333697 : ℝ) / (2 ^ 80 : ℝ)) *
        (8 * Real.log ((834 : ℝ) / 833)) := by
  have hlu : (833 / 2500 : ℝ) ≤ 1 / 3 := by norm_num
  have hprim := affine_weight_interval_integral_log_ratio
      (α := (1 / 2 : ℝ)) (β := (-1 : ℝ))
      (l := (833 / 2500 : ℝ)) (u := (1 / 3 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hratio : (((1 / 3 : ℝ) *
       ((1 / 2 : ℝ) + (-1 : ℝ) * (833 / 2500))) /
      ((833 / 2500 : ℝ) * ((1 / 2 : ℝ) + (-1 : ℝ) * (1 / 3)))) =
    (834 : ℝ) / 833 := by norm_num
  calc
    _ = ∫ t in Ioo (833 / 2500 : ℝ) (1 / 3 : ℝ),
          branchTableGain tailResidual t := by
            rw [intervalIntegral.integral_of_le hlu, integral_Ioc_eq_integral_Ioo]
    _ = ∫ t in Ioo (833 / 2500 : ℝ) (1 / 3 : ℝ),
          ((1459244298146333697 : ℝ) / (2 ^ 80 : ℝ)) *
          (4 / (((1 / 2 : ℝ) + (-1 : ℝ) * t) * t)) := by
            apply setIntegral_congr_fun measurableSet_Ioo
            intro t ht
            exact tail_clamp_pointwise t ht
    _ = ((1459244298146333697 : ℝ) / (2 ^ 80 : ℝ)) *
          (∫ t in Ioo (833 / 2500 : ℝ) (1 / 3 : ℝ),
          4 / (((1 / 2 : ℝ) + (-1 : ℝ) * t) * t)) := by
            rw [integral_const_mul]
    _ = ((1459244298146333697 : ℝ) / (2 ^ 80 : ℝ)) *
          (∫ t in (833 / 2500 : ℝ)..(1 / 3 : ℝ),
          4 / (((1 / 2 : ℝ) + (-1 : ℝ) * t) * t)) := by
            rw [intervalIntegral.integral_of_le hlu, integral_Ioc_eq_integral_Ioo]
    _ = _ := by rw [hprim, hratio]; ring

theorem tail_clamp_integral_gt_one_e_minus_eight :
    (1 / 100000000 : ℝ) <
      ∫ t in (833 / 2500 : ℝ)..(1 / 3 : ℝ),
        branchTableGain tailResidual t := by
  rw [tail_clamp_integral_eq_log]
  have hx : (0 : ℝ) ≤ 1 / 1667 := by norm_num
  have hlt : (1 / 1667 : ℝ) < 1 := by norm_num
  have hs := Real.sum_range_le_log_div hx hlt 1
  have hratio : (1 + (1 / 1667 : ℝ)) / (1 - (1 / 1667 : ℝ)) =
      (834 : ℝ) / 833 := by norm_num
  rw [hratio] at hs
  have hsum : (∑ i ∈ Finset.range 1,
      ((1 / 1667 : ℝ) ^ (2 * i + 1)) / (2 * ↑i + 1)) =
      1 / 1667 := by norm_num
  rw [hsum] at hs
  have hlog : (2 / 1667 : ℝ) ≤ Real.log ((834 : ℝ) / 833) := by
    linarith only [hs]
  have hfac : 0 ≤ ((1459244298146333697 : ℝ) / (2 ^ 80 : ℝ)) * 8 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlog hfac
  nlinarith only [hmul]

end ImbalancedChen.Part5UpperTables.OriginalU34

