import ImbalancedChen.P1OriginalFourthManifestSegments
import ImbalancedChen.P1OriginalFourthByteSeek

/-!
The layout certificate uses the original tracked byte literal. It verifies
split and leaf lengths without reconstructing the contents or changing the
record encoding.
-/
namespace ImbalancedChen.P1OriginalFourthIndexedArchive

open P1OriginalFourthArchiveWireSource
open P1OriginalFourthManifestSegments
open P1OriginalFourthByteSeek
open P1OriginalFourthPackedTable

set_option maxHeartbeats 12000000 in
private theorem originalFourthFastLayout :
    fastLayoutCheck originalFourthLiteral 62885159 = true := by decide

theorem originalFourthLayout : layoutCheck originalFourthLiteral 62885159 = true :=
  fastLayoutCheck_sound originalFourthLiteral 62885159 originalFourthFastLayout

noncomputable def archiveBlockBytesIndexed (start count : ℕ) : List ℕ :=
  seek originalFourthLiteral 62885159 (17 * start) (17 * count)

attribute [local irreducible] originalFourthLiteral originalFourthWireRows

theorem archiveBlockBytesIndexed_eq (start count : ℕ) :
    archiveBlockBytesIndexed start count = archiveBlockBytes start count :=
  seek_eq originalFourthLiteral 62885159 (17 * start) (17 * count) originalFourthLayout

theorem decode_archiveBlockIndexed (start count : ℕ) :
    decodeWireRows (archiveBlockBytesIndexed start count) =
      some ((originalFourthWireRows.drop start).take count) := by
  rw [archiveBlockBytesIndexed_eq, decode_archiveBlock]

end ImbalancedChen.P1OriginalFourthIndexedArchive
