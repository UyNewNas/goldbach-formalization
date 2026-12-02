import ImbalancedChen.P5OriginalRemovedH248Bound

open MeasureTheory
open ImbalancedChen

-- Exact original table, complete interval, original upper endpoint, no assumptions.
example :
    4 * (∫ t in (25 / 224 : ℝ)..(19 / 125 : ℝ),
      Part5UpperTables.H248 ((1 - t) / (2 * t)) / (t * (1 - t) / 2)) ≤
        (43198430030913582340978331223541 : ℝ) /
          2596148429267413814265248164610048 := by
  exact P5OriginalRemovedH248Bound.original_removedH248_integral_le

-- The F089 minus sign and outer Chen quarter use the upper bound in this direction.
example :
    -P5OriginalCoefficientArithmetic.removedH248 / 4 ≤
      -(4 * (∫ t in (25 / 224 : ℝ)..(19 / 125 : ℝ),
        Part5UpperTables.H248 ((1 - t) / (2 * t)) / (t * (1 - t) / 2))) / 4 := by
  exact div_le_div_of_nonneg_right
    (neg_le_neg P5OriginalRemovedH248Bound.original_removedH248_integral_le)
    (by norm_num)

#check P5OriginalRemovedH248Bound.original_removedH248_integral_le
#print axioms P5OriginalRemovedH248Bound.original_removedH248_integral_le
#print P5OriginalCoefficientArithmetic.directAtK0
#print axioms P5OriginalCoefficientArithmetic.directAtK0_value
#print axioms Part5UpperTables.upperFloor_eq_floorValue_on_open_cell
#print axioms Part5UpperTables.OriginalU34.affine_weight_interval_integral_log_ratio
#print axioms P2ContinuousSieveRational.log_bounds
