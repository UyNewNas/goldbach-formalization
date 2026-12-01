import ImbalancedChen.P1OriginalFourthManifest58HullBlock0
import ImbalancedChen.P1OriginalFourthManifest58HullBlock1
import ImbalancedChen.P1OriginalFourthManifest58HullBlock2
import ImbalancedChen.P1OriginalFourthManifest58HullBlock3

namespace ImbalancedChen.P1OriginalFourthManifest58HullSlice

open P1OriginalFourthDenseHullAdmission

/-- Every original archive position from 876000 through 878999 has
original integer geometry admission. -/
theorem admitted_slice : AdmitsArchiveRange 876000 3000 :=
  admitsArchiveRange_append admitted_block0
    (admitsArchiveRange_append admitted_block1
      (admitsArchiveRange_append admitted_block2 admitted_block3))

end ImbalancedChen.P1OriginalFourthManifest58HullSlice
