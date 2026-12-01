import ImbalancedChen.P1OriginalFourthQ80ArchiveRanges
import ImbalancedChen.P1OriginalFourthManifest58HullRightOuterSlice

/-!
The published manifest 58 admission supplies the physical interpretation
of any checked numeric subrange within that manifest.
-/
namespace ImbalancedChen.P1OriginalFourthManifest58Q80Range

open P1OriginalFourthQ80ArchiveRanges
open P1OriginalFourthManifest58HullSlice (admitted_manifest58)

theorem manifest58_subrange_gain_le {offset count : ℕ} (h : offset + count ≤ 15000) :
    (unitsAt (870000 + offset) count : ℝ) / 2^80 ≤ integralAt (870000 + offset) count :=
  gain_le_of_admitted (admitsArchiveSubrange admitted_manifest58 h)

theorem manifest58_subrange_exact_gain_le {offset count : ℕ} {units : ℤ}
    (h : offset + count ≤ 15000) (hu : unitsAt (870000 + offset) count = units) :
    (units : ℝ) / 2^80 ≤ integralAt (870000 + offset) count := by
  rw [← hu]
  exact manifest58_subrange_gain_le h

end ImbalancedChen.P1OriginalFourthManifest58Q80Range
