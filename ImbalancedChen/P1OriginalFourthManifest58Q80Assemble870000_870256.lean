import ImbalancedChen.P1OriginalFourthManifest58Q80Leaf870000_870064
import ImbalancedChen.P1OriginalFourthManifest58Q80Leaf870064_870128
import ImbalancedChen.P1OriginalFourthManifest58Q80Leaf870128_870192
import ImbalancedChen.P1OriginalFourthManifest58Q80Leaf870192_870256
import ImbalancedChen.P1OriginalFourthManifest58Q80Range

namespace ImbalancedChen.P1OriginalFourthManifest58Q80

open P1OriginalFourthQ80ArchiveRanges

attribute [local irreducible] unitsAt

theorem assembled_units_870000_870256 : unitsAt 870000 256 = 3387615012195544738 := by
  have h1 := join_units units_870000_870064 units_870064_870128
  have h2 := join_units h1 units_870128_870192
  have h3 := join_units h2 units_870192_870256
  norm_num at h3
  exact h3

theorem range_gain_870000_870256 :
    (3387615012195544738 : ℝ) / 2^80 ≤ integralAt 870000 256 := by
  exact P1OriginalFourthManifest58Q80Range.manifest58_subrange_exact_gain_le
    (offset := 0) (by decide) assembled_units_870000_870256

end ImbalancedChen.P1OriginalFourthManifest58Q80
