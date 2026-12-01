import ImbalancedChen.P1OriginalFourthManifest58Q80Leaf870000_870064
import ImbalancedChen.P1OriginalFourthManifest58Q80Leaf870064_870128
import ImbalancedChen.P1OriginalFourthManifest58Q80Range

namespace ImbalancedChen.P1OriginalFourthManifest58Q80

open P1OriginalFourthQ80ArchiveRanges

attribute [local irreducible] unitsAt

theorem assembled_units_870000_870128 : unitsAt 870000 128 = 1702160752987823915 := by
  have h1 := join_units units_870000_870064 units_870064_870128
  norm_num at h1
  exact h1

theorem range_gain_870000_870128 :
    (1702160752987823915 : ℝ) / 2^80 ≤ integralAt 870000 128 := by
  exact P1OriginalFourthManifest58Q80Range.manifest58_subrange_exact_gain_le
    (offset := 0) (by decide) assembled_units_870000_870128

end ImbalancedChen.P1OriginalFourthManifest58Q80
