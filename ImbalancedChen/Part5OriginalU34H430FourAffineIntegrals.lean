import ImbalancedChen.Part5OriginalU34H430AffinePrimitive
import ImbalancedChen.Part5OriginalU34H430Integrable
import Mathlib.Tactic

/-! Four distinct affine integral branch formulas for the original U3/U4
H430 table saving: the A-branch appears twice, once for each original upper
band, so its formula is intentionally shared rather than duplicated. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34

open Part5OriginalUpsilon5CausalDictionary (a)

theorem mainA_weight_integral :
    (∫ t in a..VariableEnvelope.mu,
      4 / (((1 / 2 : ℝ) + (-1 / 2 : ℝ) * t) * t)) =
      (4 / (1 / 2 : ℝ)) *
        Real.log ((VariableEnvelope.mu * ((1 / 2 : ℝ) + (-1 / 2 : ℝ) * a)) /
          (a * ((1 / 2 : ℝ) + (-1 / 2 : ℝ) * VariableEnvelope.mu))) := by
  apply affine_weight_interval_integral_log_ratio <;>
    norm_num [a, VariableEnvelope.mu]

theorem U3_mainC_weight_integral :
    (∫ t in VariableEnvelope.mu..tailCutoff,
      4 / (((57 / 64 : ℝ) + (-5 / 2 : ℝ) * t) * t)) =
      (4 / (57 / 64 : ℝ)) *
        Real.log ((tailCutoff * ((57 / 64 : ℝ) + (-5 / 2 : ℝ) * VariableEnvelope.mu)) /
          (VariableEnvelope.mu * ((57 / 64 : ℝ) + (-5 / 2 : ℝ) * tailCutoff))) := by
  apply affine_weight_interval_integral_log_ratio <;>
    norm_num [VariableEnvelope.mu, tailCutoff]

theorem U3_tail_weight_integral :
    (∫ t in tailCutoff..(1 / 3 : ℝ),
      4 / (((1 / 2 : ℝ) + (-1 : ℝ) * t) * t)) =
      (4 / (1 / 2 : ℝ)) *
        Real.log (((1 / 3 : ℝ) * ((1 / 2 : ℝ) + (-1 : ℝ) * tailCutoff)) /
          (tailCutoff * ((1 / 2 : ℝ) + (-1 : ℝ) * (1 / 3 : ℝ)))) := by
  apply affine_weight_interval_integral_log_ratio <;>
    norm_num [tailCutoff]

theorem U4_mainC_weight_integral :
    (∫ t in VariableEnvelope.mu..(59 / 250 : ℝ),
      4 / (((57 / 64 : ℝ) + (-5 / 2 : ℝ) * t) * t)) =
      (4 / (57 / 64 : ℝ)) *
        Real.log (((59 / 250 : ℝ) * ((57 / 64 : ℝ) + (-5 / 2 : ℝ) * VariableEnvelope.mu)) /
          (VariableEnvelope.mu * ((57 / 64 : ℝ) + (-5 / 2 : ℝ) * (59 / 250 : ℝ)))) := by
  apply affine_weight_interval_integral_log_ratio <;>
    norm_num [VariableEnvelope.mu]

end ImbalancedChen.Part5UpperTables.OriginalU34

