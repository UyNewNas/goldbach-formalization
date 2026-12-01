import ImbalancedChen.P1OriginalFourthManifest58Q80Leaf870000_870064
import ImbalancedChen.P1OriginalFourthManifest58Q80Leaf870064_870128
import ImbalancedChen.P1OriginalFourthManifest58Q80Leaf870128_870192
import ImbalancedChen.P1OriginalFourthManifest58Q80Leaf870192_870256
import ImbalancedChen.P1OriginalFourthManifest58Q80Leaf870256_870320
import ImbalancedChen.P1OriginalFourthManifest58Q80Leaf870320_870384
import ImbalancedChen.P1OriginalFourthManifest58Q80Leaf870384_870448
import ImbalancedChen.P1OriginalFourthManifest58Q80Leaf870448_870512
import ImbalancedChen.P1OriginalFourthManifest58Q80Range

namespace ImbalancedChen.P1OriginalFourthManifest58Q80

open P1OriginalFourthQ80ArchiveRanges

attribute [local irreducible] unitsAt

theorem assembled_units_870000_870512 : unitsAt 870000 512 = 7079975707588544117 := by
  have h1 := join_units units_870000_870064 units_870064_870128
  have h2 := join_units h1 units_870128_870192
  have h3 := join_units h2 units_870192_870256
  have h4 := join_units h3 units_870256_870320
  have h5 := join_units h4 units_870320_870384
  have h6 := join_units h5 units_870384_870448
  have h7 := join_units h6 units_870448_870512
  norm_num at h7
  exact h7

theorem range_gain_870000_870512 :
    (7079975707588544117 : ℝ) / 2^80 ≤ integralAt 870000 512 := by
  exact P1OriginalFourthManifest58Q80Range.manifest58_subrange_exact_gain_le
    (offset := 0) (by decide) assembled_units_870000_870512

end ImbalancedChen.P1OriginalFourthManifest58Q80
