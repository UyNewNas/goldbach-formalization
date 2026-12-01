import ImbalancedChen.P1OriginalFourthQ80Prefix64Rows16
import ImbalancedChen.P1OriginalFourthQ80Prefix64Rows32
import ImbalancedChen.P1OriginalFourthQ80Prefix64Rows48

/-!
The four signed integer floors give a closed lower value on the limiting
integrals of the first sixty-four original half-open row boxes.
-/
namespace ImbalancedChen.P1OriginalFourthQ80Prefix64

open P1OriginalFourthArchiveWireSource (originalFourthWireRows)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow)
open P1OriginalFourthRowQ80Integral (limitingRowIntegral)
open P1OriginalFourthPrefixRowGain (original_prefix_floor_sum_le)
open P1OriginalFourthRowQ80PrefixLeaves
  (packedRowUnitsInt original_first16_units checked_prefix_units_eq)

private theorem joinBlock {begin count : ℕ} {x y : ℤ}
    (hpre : ((originalFourthWireRows.take begin).map packedRowUnitsInt).sum = x)
    (hnext : (((originalFourthWireRows.drop begin).take count).map packedRowUnitsInt).sum = y) :
    ((originalFourthWireRows.take (begin + count)).map packedRowUnitsInt).sum = x + y := by
  rw [List.take_add, List.map_append, List.sum_append, hpre, hnext]

/-- The exact signed four-floor total on the first sixty-four original rows. -/
theorem original_first64_units :
    ((originalFourthWireRows.take 64).map packedRowUnitsInt).sum = 130588087428601187 := by
  have h32 := joinBlock original_first16_units block16_units
  have h48 := joinBlock h32 block32_units
  have h64 := joinBlock h48 block48_units
  norm_num at h64
  simpa only [List.map_take] using h64

theorem original_first64_gain_le :
    (130588087428601187 : ℝ) / 2^80 ≤
      ((originalFourthWireRows.take 64).map
        (fun r => limitingRowIntegral (toCommonRow r))).sum := by
  have hn : 64 ≤ (1500 : ℕ) := by decide
  have h := original_prefix_floor_sum_le hn
  rw [← checked_prefix_units_eq hn, original_first64_units] at h
  exact h

end ImbalancedChen.P1OriginalFourthQ80Prefix64
