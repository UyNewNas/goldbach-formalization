import ImbalancedChen.Part5OriginalU34H430FullIntegralCertificate
import ImbalancedChen.P5OriginalCoefficientArithmetic

/-!
# Typed source bridge for the original H248→H312→H430 saving

This file replaces duplicated rational literals in the accepted H430
integral certificate by the original typed constants from
`P5OriginalCoefficientArithmetic`.

It does not establish selected-history ownership, W1/W2 payment,
signed AP or same-`(Q, ρ)` costs, `h34`, or `hLower`.
-/

namespace ImbalancedChen.Part5UpperTables.OriginalU34

noncomputable section
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a)

theorem U34H430_full_table_gain_gt_typed_original_saving :
    (4 : ℝ) *
        (_root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table248to312 +
          _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table312to430) <
      (∫ t in Ico a (1 / 3 : ℝ), U3H430TableGain t) +
        (∫ t in Ico a (59 / 250 : ℝ), U4H430TableGain t) := by
  simpa only [
    _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table248to312,
    _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table312to430
  ] using U34H430_full_table_gain_gt_original_saving

theorem U34H430_original_saved_cost_typed_tables :
    (∫ t in Ico a (1 / 3 : ℝ), U3H430Coefficient t) +
          (∫ t in Ico a (59 / 250 : ℝ), U4H430Coefficient t) +
          (4 : ℝ) *
            (_root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table248to312 +
              _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table312to430) <
        (∫ t in Ico a (1 / 3 : ℝ), U3H248Coefficient t) +
          (∫ t in Ico a (59 / 250 : ℝ), U4H248Coefficient t) := by
  simpa only [
    _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table248to312,
    _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table312to430
  ] using U34H430_original_saved_cost

end
end ImbalancedChen.Part5UpperTables.OriginalU34
