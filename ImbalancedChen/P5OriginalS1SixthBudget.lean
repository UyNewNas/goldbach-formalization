import ImbalancedChen.P5OriginalCoefficientArithmetic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The unpaired S1 baseline in Chen-quarter units, with the sixth root
credit exposed and both original baseline reserves paid. -/

namespace ImbalancedChen.P5OriginalCoefficientArithmetic

noncomputable section

def s1BaselineWithSixth (sixth : ℝ) : ℝ :=
  root savedL1 savedL2 savedL5 sixth savedU3 savedU4 savedU7 savedU8 savedU9 savedU1011 +
    (ordinaryStartChange - removedH248 + 3 / 32 + slantedRestoration) / 4 -
    2 * baselineReserve

theorem s1BaselineWithSixth_floor :
    s1BaselineWithSixth (30193 / 10000) =
      5338343873005115758217118463356263710275424013 /
        2742952509978644604793778369418231808000000000 := by
  norm_num [s1BaselineWithSixth, root, savedL1, savedL2, savedL5, savedU3, savedU4,
    savedU7, savedU8, savedU9, savedU1011, ordinaryStartChange, removedH248,
    slantedRestoration, baselineReserve]

theorem s1BaselineWithSixth_gt_of_floor {sixth : ℝ} (hsixth : 30193 / 10000 ≤ sixth) :
    (973 : ℝ) / 500 < s1BaselineWithSixth sixth := by
  have hstrict : (973 : ℝ) / 500 < s1BaselineWithSixth (30193 / 10000) := by
    rw [s1BaselineWithSixth_floor]
    norm_num
  have hmono : s1BaselineWithSixth (30193 / 10000) ≤ s1BaselineWithSixth sixth := by
    dsimp only [s1BaselineWithSixth, root]
    linarith only [hsixth]
  exact hstrict.trans_le hmono

/-- The calibrated S1 lower and upper coefficients leave the stated positive
margin at the first-stage exponent `3 / 4`. -/
theorem s1_transfer_gap_three_quarters :
    (789811390349 : ℝ) / 1037664180000000 ≤
      973 / 500 - (3380883 / 500000) * Real.log (1 / (3 / 4)) := by
  have hseries := Real.log_div_le_sum_range_add
    (show (0 : ℝ) ≤ 1 / 7 by norm_num) (show (1 : ℝ) / 7 < 1 by norm_num) 6
  have hlog : Real.log (1 / (3 / 4 : ℝ)) ≤ 1791104291 / 6225985080 := by
    norm_num [Finset.sum_range_succ] at hseries ⊢
    linarith only [hseries]
  linarith only [hlog]

end

end ImbalancedChen.P5OriginalCoefficientArithmetic
