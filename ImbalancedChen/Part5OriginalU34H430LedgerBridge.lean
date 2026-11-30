import ImbalancedChen.Part5OriginalU34H430TypedSourceBridge
import Mathlib.Tactic

/-!
# Original P5 ledger absorption of the certified H430 table saving

The original coefficient ledger stores `table248to312 + table312to430`
in Chen-quarter units inside `baselineContinuation`.  The H430 integral
certificate is in the corresponding unquartered coefficient-cost units.
This file removes the two typed table increments from the non-table ledger
and proves that one quarter of the certified real U3/U4 saving pays them.

This is an exact numerical-unit bridge only.  It does not prove selected-history
ownership, count-source identity, W1/W2, signed AP, same-`(Q, ρ)` costs, `h34`,
P5.6, or `hLower`.
-/

namespace ImbalancedChen.Part5UpperTables.OriginalU34

noncomputable section
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a)

def originalNonTableContinuation : ℝ :=
  _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.originalFeedbackSlope *
      (_root_.ImbalancedChen.P5OriginalCoefficientArithmetic.K0 -
        _root_.ImbalancedChen.currentK) +
    _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.E0Gross +
    _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.E1Gross -
    _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.oldSavedFloorPayment

theorem baselineContinuation_eq_nonTable_add_typed_tables :
    _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.baselineContinuation =
      originalNonTableContinuation +
        (_root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table248to312 +
          _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table312to430) := by
  simp only [originalNonTableContinuation,
    _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.baselineContinuation]
  ring

theorem U34H430_baselineContinuation_absorbed :
    ((∫ t in Ico a (1 / 3 : ℝ), U3H430Coefficient t) +
        (∫ t in Ico a (59 / 250 : ℝ), U4H430Coefficient t)) / 4 +
        _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.baselineContinuation <
      ((∫ t in Ico a (1 / 3 : ℝ), U3H248Coefficient t) +
        (∫ t in Ico a (59 / 250 : ℝ), U4H248Coefficient t)) / 4 +
        originalNonTableContinuation := by
  rw [baselineContinuation_eq_nonTable_add_typed_tables]
  linarith only [U34H430_original_saved_cost_typed_tables]

end
end ImbalancedChen.Part5UpperTables.OriginalU34
