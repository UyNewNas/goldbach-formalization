import ImbalancedChen.P1OriginalFourthIndexedArchive
import ImbalancedChen.P1OriginalFourthStripPartition

/-! The archived first-coordinate ranges are checked independently. The
midpoint test is unchanged and reads only the indexed original window
of each certified strip. -/

namespace ImbalancedChen.P1OriginalFourthIndexedStripCertificates

open P1OriginalFourthArchiveWireSource
open P1OriginalFourthIndexedArchive
open P1OriginalFourthGuillotineBlocks
open P1OriginalFourthStripPartition

theorem strip16Certificate : stripCertificate 16 506 274 := by
  apply stripCheck_sound
  rw [stripCheck, ← archiveBlockBytesIndexed_eq]
  decide

theorem strip17Certificate : stripCertificate 17 780 244 := by
  apply stripCheck_sound
  rw [stripCheck, ← archiveBlockBytesIndexed_eq]
  decide

theorem strip18Certificate : stripCertificate 18 1024 209 := by
  apply stripCheck_sound
  rw [stripCheck, ← archiveBlockBytesIndexed_eq]
  decide

theorem strip19Certificate : stripCertificate 19 1233 181 := by
  apply stripCheck_sound
  rw [stripCheck, ← archiveBlockBytesIndexed_eq]
  decide

theorem strip20Certificate : stripCertificate 20 1414 796 := by
  apply stripCheck_sound
  rw [stripCheck, ← archiveBlockBytesIndexed_eq]
  decide

/-- These seven independently checked ranges are consecutive in the
original archive and preserve the order of all 2210 occurrences. -/
theorem firstSevenStripCertificates :
    consecutiveCertificates 0 [(14,138),(15,368),(16,274),(17,244),(18,209),(19,181),(20,796)] :=
  ⟨firstTwoStripCertificates.1, firstTwoStripCertificates.2.1,
    strip16Certificate, strip17Certificate, strip18Certificate, strip19Certificate,
    strip20Certificate, trivial⟩

theorem first2210_halfOpen_disjoint : (originalFourthWireRows.take 2210).Pairwise Sep := by
  have hIDs : [(14,138),(15,368),(16,274),(17,244),(18,209),(19,181),(20,796)].Pairwise
      (fun (a b : ℕ × ℕ) => a.1 ≠ b.1) := by decide
  have h := (consecutiveCertificates_sound 0 _ hIDs firstSevenStripCertificates).2
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.drop_zero,
    show 138 + (368 + (274 + (244 + (209 + (181 + (796 + 0)))))) = (2210 : ℕ) by decide] using h

end ImbalancedChen.P1OriginalFourthIndexedStripCertificates
