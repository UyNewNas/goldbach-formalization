import ImbalancedChen.Part5OriginalU34H430LedgerBridge

namespace ImbalancedChen.Part5UpperTables.OriginalU34

open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a)

example :
    (4 : ℝ) *
        ((1332969598935451086936362257 /
            1298074214633706907132624082305024 : ℝ) +
          (282218209595396890358020075 /
            1298074214633706907132624082305024 : ℝ)) <
      (∫ t in Ico a (1 / 3 : ℝ), U3H430TableGain t) +
        (∫ t in Ico a (59 / 250 : ℝ), U4H430TableGain t) :=
  U34H430_full_table_gain_gt_original_saving

example :
    (∫ t in Ico a (1 / 3 : ℝ), U3H430Coefficient t) +
        (∫ t in Ico a (59 / 250 : ℝ), U4H430Coefficient t) +
        (4 : ℝ) *
        ((1332969598935451086936362257 /
            1298074214633706907132624082305024 : ℝ) +
          (282218209595396890358020075 /
            1298074214633706907132624082305024 : ℝ)) <
      (∫ t in Ico a (1 / 3 : ℝ), U3H248Coefficient t) +
        (∫ t in Ico a (59 / 250 : ℝ), U4H248Coefficient t) :=
  U34H430_original_saved_cost

example :
    (4 : ℝ) *
        (_root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table248to312 +
          _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table312to430) <
      (∫ t in Ico a (1 / 3 : ℝ), U3H430TableGain t) +
        (∫ t in Ico a (59 / 250 : ℝ), U4H430TableGain t) :=
  U34H430_full_table_gain_gt_typed_original_saving

example :
    (∫ t in Ico a (1 / 3 : ℝ), U3H430Coefficient t) +
        (∫ t in Ico a (59 / 250 : ℝ), U4H430Coefficient t) +
        (4 : ℝ) *
          (_root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table248to312 +
            _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table312to430) <
      (∫ t in Ico a (1 / 3 : ℝ), U3H248Coefficient t) +
        (∫ t in Ico a (59 / 250 : ℝ), U4H248Coefficient t) :=
  U34H430_original_saved_cost_typed_tables

example :
    _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.baselineContinuation =
      originalNonTableContinuation +
        (_root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table248to312 +
          _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.table312to430) :=
  baselineContinuation_eq_nonTable_add_typed_tables

example :
    ((∫ t in Ico a (1 / 3 : ℝ), U3H430Coefficient t) +
        (∫ t in Ico a (59 / 250 : ℝ), U4H430Coefficient t)) / 4 +
        _root_.ImbalancedChen.P5OriginalCoefficientArithmetic.baselineContinuation <
      ((∫ t in Ico a (1 / 3 : ℝ), U3H248Coefficient t) +
        (∫ t in Ico a (59 / 250 : ℝ), U4H248Coefficient t)) / 4 +
        originalNonTableContinuation :=
  U34H430_baselineContinuation_absorbed

end ImbalancedChen.Part5UpperTables.OriginalU34
