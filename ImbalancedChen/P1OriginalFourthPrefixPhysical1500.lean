import ImbalancedChen.P1OriginalFourthPrefixPhysicalGain
import ImbalancedChen.P1OriginalFourthIndexedStripCertificates

/-!
The same checked original prefix supplies both hypotheses of the physical
estimate. The geometry check covers 1500 rows; the disjoint strip certificate
covers 2210 and is restricted to the very same prefix.
-/
namespace ImbalancedChen.P1OriginalFourthPrefixPhysicalGain

open P1OriginalFourthArchiveWireSource (originalFourthWireRows)
open P1OriginalFourthGuillotineBlocks (box Sep)
open P2OriginalFourthCapProducerInterface (Point)

theorem prefix1500_rowDensitySum_le_archiveDensity {n : ℕ} (hn : n ≤ 1500) {t : Point}
    (ht : ∃ r ∈ originalFourthWireRows.take n, t ∈ box r) :
    rowDensitySum (originalFourthWireRows.take n) t ≤ archiveDensity t :=
  prefix_rowDensitySum_le_archiveDensity_of_pairwise hn
    (List.Pairwise.sublist (List.take_sublist_take_left (hn.trans (by decide)))
      P1OriginalFourthIndexedStripCertificates.first2210_halfOpen_disjoint) ht

end ImbalancedChen.P1OriginalFourthPrefixPhysicalGain
