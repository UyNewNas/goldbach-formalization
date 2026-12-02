import ImbalancedChen.Certificates.OriginalNodeArraysV1.All40CheckedTable
import ImbalancedChen.P5OriginalCoefficientArithmetic

/-! The original ordinary start credit from the two certified Q112 queries. -/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open OriginalU2CoupledRecurrenceSourceOnly P5OriginalCoefficientArithmetic
open OriginalU2All40CheckedTable20261024wSourceOnly (literalBlocks_read_eq_original)

/-- The actual ordinary two-start factors cover the saved grouped credit with
the original factor three, ordinary increment and subtracted H248 term. -/
theorem original_grouped_ordinary_factor_endpoint :
    3 * savedL1 + savedL2 + ordinaryStartChange - removedH248 ≤
      3 * ((4 / (417 / 5000 : ℝ)) *
        thirdTailLowerFactor ((249 / 448 : ℝ) / (417 / 5000 : ℝ))) +
      (4 / (19 / 125 : ℝ)) *
        thirdTailLowerFactor ((249 / 448 : ℝ) / (19 / 125 : ℝ)) := by
  have ha_value : literalQueryNumeratorLo 51875 7784 =
      9713975975193128659183554636162169 := by
    unfold literalQueryNumeratorLo
    rw [← literalBlocks_read_eq_original]
    decide +kernel
  have hh_value : literalQueryNumeratorLo 31125 8512 =
      5073123414186945056775457275062240 := by
    unfold literalQueryNumeratorLo
    rw [← literalBlocks_read_eq_original]
    decide +kernel
  have ha := (original_compact_numerator_encloses
    (q := ((51875 : ℤ) : ℚ) / ((7784 : ℤ) : ℚ)) (by norm_num) (by norm_num)).1
  have hh := (original_compact_numerator_encloses
    (q := ((31125 : ℤ) : ℚ) / ((8512 : ℤ) : ℚ)) (by norm_num) (by norm_num)).1
  rw [(original_query_numerators_literal 51875 7784 (by norm_num) (by norm_num)).1,
    ha_value] at ha
  rw [(original_query_numerators_literal 31125 8512 (by norm_num) (by norm_num)).1,
    hh_value] at hh
  norm_num [nodeValue, originalWeightP, L, lower] at ha hh
  norm_num [savedL1, savedL2, ordinaryStartChange, removedH248]
  linarith only [ha, hh]

end ImbalancedChen.P5OriginalRestoreThirdEnvelope
