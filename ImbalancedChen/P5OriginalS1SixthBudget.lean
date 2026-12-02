import ImbalancedChen.P5OriginalCoefficientArithmetic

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

end

end ImbalancedChen.P5OriginalCoefficientArithmetic
