import ImbalancedChen.P1OriginalFourthDisjointS058Slab00Batch00
import ImbalancedChen.P1OriginalFourthDisjointS058Slab00Batch01
import ImbalancedChen.P1OriginalFourthDisjointS058Slab00Batch02
import ImbalancedChen.P1OriginalFourthDisjointS058Slab00Batch03
import ImbalancedChen.P1OriginalFourthDisjointS058Slab00Batch04
import ImbalancedChen.P1OriginalFourthDisjointS058Slab00Batch05
import ImbalancedChen.P1OriginalFourthDisjointS058Slab00Batch06
import ImbalancedChen.P1OriginalFourthNumericCover

/-! The independently verified roots cover the first 2937 occurrences of
original manifest segment 58. Coverage sorts only position indices. -/
namespace ImbalancedChen.P1OriginalFourthDisjointS058Slab00

open P1OriginalFourthArchiveWireSource
open P1OriginalFourthGuillotineBlocks
open P1OriginalFourthIndexedRootBatches
open P1OriginalFourthIndexedRangeCover

def batches : List (List RootIndices) := [batch00, batch01, batch02, batch03, batch04, batch05, batch06]

private theorem allBatchesChecked :
    ∀ b ∈ batches, batchCheck 870000 2937 b = true := by
  intro b hb
  simp [batches] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact batch00_checked
  · exact batch01_checked
  · exact batch02_checked
  · exact batch03_checked
  · exact batch04_checked
  · exact batch05_checked
  · exact batch06_checked

theorem source_cover : sortedCover 870000 2937 batches.flatten := by
  apply P1OriginalFourthNumericCover.sortedRange_of_partition 12 870000 2937
  decide

theorem original_firstSlab_halfOpen_disjoint :
    ((originalFourthWireRows.drop 870000).take 2937).Pairwise Sep := by
  have hRange : 870000 + 2937 ≤ originalFourthWireRows.length := by
    rw [originalFourth_wire_source.2.1]
    decide
  exact archiveRange_halfOpen_disjoint 870000 2937 _ hRange
    (flattenBatches_checked 870000 2937 _ allBatchesChecked) (by decide) source_cover

end ImbalancedChen.P1OriginalFourthDisjointS058Slab00
