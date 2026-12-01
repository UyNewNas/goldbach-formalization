import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0064_0128
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0128_0192
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0192_0256
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0256_0320
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0320_0384
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0384_0448
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0448_0512
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0512_0576
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0576_0640
import ImbalancedChen.P1OriginalFourthQ80Prefix64

/-!
The certified ordered prefix gives a lower bound on the sum of its exact
limiting integrals.
-/
namespace ImbalancedChen.P1OriginalFourthQ80PrefixBlocks

open P1OriginalFourthArchiveWireSource (originalFourthWireRows)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow)
open P1OriginalFourthRowQ80Integral (limitingRowIntegral)
open P1OriginalFourthPrefixRowGain (original_prefix_floor_sum_le)
open P1OriginalFourthRowQ80PrefixLeaves (packedRowUnitsInt checked_prefix_units_eq)
open P1OriginalFourthQ80Prefix64 (original_first64_units)

private theorem joinBlock {begin count : ℕ} {x y : ℤ}
    (hpre : ((originalFourthWireRows.take begin).map packedRowUnitsInt).sum = x)
    (hnext : (((originalFourthWireRows.drop begin).take count).map packedRowUnitsInt).sum = y) :
    ((originalFourthWireRows.take (begin + count)).map packedRowUnitsInt).sum = x + y := by
  rw [List.take_add, List.map_append, List.sum_append, hpre, hnext]

theorem original_first640_units :
    ((originalFourthWireRows.take 640).map packedRowUnitsInt).sum = 1324481397564479280 := by
  have h0 := joinBlock original_first64_units block_units_64_128
  have h1 := joinBlock h0 block_units_128_192
  have h2 := joinBlock h1 block_units_192_256
  have h3 := joinBlock h2 block_units_256_320
  have h4 := joinBlock h3 block_units_320_384
  have h5 := joinBlock h4 block_units_384_448
  have h6 := joinBlock h5 block_units_448_512
  have h7 := joinBlock h6 block_units_512_576
  have h8 := joinBlock h7 block_units_576_640
  norm_num at h8
  simpa only [List.map_take] using h8

theorem original_first640_gain_le :
    (1324481397564479280 : ℝ) / 2^80 ≤
      ((originalFourthWireRows.take 640).map
        (fun r => limitingRowIntegral (toCommonRow r))).sum := by
  have hn : 640 ≤ (1500 : ℕ) := by decide
  have h := original_prefix_floor_sum_le hn
  rw [← checked_prefix_units_eq hn, original_first640_units] at h
  exact h

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
