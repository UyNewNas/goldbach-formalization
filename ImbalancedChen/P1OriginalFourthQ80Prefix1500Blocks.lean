import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0064_0128
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0128_0192
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0192_0256
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0256_0320
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0320_0384
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0384_0448
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0448_0512
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0512_0576
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0576_0640
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0640_0704
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0704_0768
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0768_0832
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0832_0896
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0896_0960
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock0960_1024
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock1024_1088
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock1088_1152
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock1152_1216
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock1216_1280
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock1280_1344
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock1344_1408
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock1408_1472
import ImbalancedChen.P1OriginalFourthQ80PrefixBlock1472_1500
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

theorem original_first1500_units :
    ((originalFourthWireRows.take 1500).map packedRowUnitsInt).sum = 3342323542555344579 := by
  have h0 := joinBlock original_first64_units block_units_64_128
  have h1 := joinBlock h0 block_units_128_192
  have h2 := joinBlock h1 block_units_192_256
  have h3 := joinBlock h2 block_units_256_320
  have h4 := joinBlock h3 block_units_320_384
  have h5 := joinBlock h4 block_units_384_448
  have h6 := joinBlock h5 block_units_448_512
  have h7 := joinBlock h6 block_units_512_576
  have h8 := joinBlock h7 block_units_576_640
  have h9 := joinBlock h8 block_units_640_704
  have h10 := joinBlock h9 block_units_704_768
  have h11 := joinBlock h10 block_units_768_832
  have h12 := joinBlock h11 block_units_832_896
  have h13 := joinBlock h12 block_units_896_960
  have h14 := joinBlock h13 block_units_960_1024
  have h15 := joinBlock h14 block_units_1024_1088
  have h16 := joinBlock h15 block_units_1088_1152
  have h17 := joinBlock h16 block_units_1152_1216
  have h18 := joinBlock h17 block_units_1216_1280
  have h19 := joinBlock h18 block_units_1280_1344
  have h20 := joinBlock h19 block_units_1344_1408
  have h21 := joinBlock h20 block_units_1408_1472
  have h22 := joinBlock h21 block_units_1472_1500
  norm_num at h22
  simpa only [List.map_take] using h22

theorem original_first1500_gain_le :
    (3342323542555344579 : ℝ) / 2^80 ≤
      ((originalFourthWireRows.take 1500).map
        (fun r => limitingRowIntegral (toCommonRow r))).sum := by
  have hn : 1500 ≤ (1500 : ℕ) := by decide
  have h := original_prefix_floor_sum_le hn
  rw [← checked_prefix_units_eq hn, original_first1500_units] at h
  exact h

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
