import ImbalancedChen.Part5OriginalU34H430TailClamp
import ImbalancedChen.Part5OriginalU34H430AffineCellBridge
import Mathlib.Tactic

/-! Strict nine-term rational log certificate for the positive-measure
original U3-tail max-two clamp, retaining knot-50's minimum. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem tail_clamp_integral_lower_of_n9_cert (bound : ℝ)
    (hCert : bound <
      (((1459244298146333697 : ℝ)/(2^80 : ℝ))*8) *
        (2 * ∑ j ∈ Finset.range 9,
          (((834/833 : ℝ)-1)/((834/833 : ℝ)+1))^(2*j+1)/(2*j+1))) :
    bound < (∫ t in (833/2500 : ℝ)..(1/3 : ℝ),
      branchTableGain tailResidual t) := by
  rw [tail_clamp_integral_eq_log]
  have hR : (1 : ℝ) < 834/833 := by norm_num
  have hlog := log_ratio_series_lower hR 9
  have hpos : 0 ≤ (((1459244298146333697 : ℝ)/(2^80 : ℝ))*8) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlog hpos
  calc
    bound < (((1459244298146333697 : ℝ)/(2^80 : ℝ))*8) *
      (2 * ∑ j ∈ Finset.range 9,
        (((834/833 : ℝ)-1)/((834/833 : ℝ)+1))^(2*j+1)/(2*j+1)) := hCert
    _ ≤ (((1459244298146333697 : ℝ)/(2^80 : ℝ))*8) *
        Real.log (834/833 : ℝ) := hmul
    _ = ((1459244298146333697 : ℝ)/(2^80 : ℝ)) *
        (8 * Real.log (834/833 : ℝ)) := by ring

theorem tail_clamp_integral_lower_n9 :
    (11585446787708104805870271151836560557/(10^45) : ℝ) <
      (∫ t in (833/2500 : ℝ)..(1/3 : ℝ),
        branchTableGain tailResidual t) := by
  apply tail_clamp_integral_lower_of_n9_cert
  norm_num [Finset.sum_range_succ]

end ImbalancedChen.Part5UpperTables.OriginalU34
