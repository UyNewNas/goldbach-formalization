import ImbalancedChen.P2OriginalCertificateBudgetAssembly
import ImbalancedChen.P4AOriginalFull87CellIndexedArchiveWeight
import ImbalancedChen.P4AOriginalFull87SourcePrimeTests
import ImbalancedChen.P2OriginalSaving19SourceMeasure

/-! F032/F036: reuse the original budget and source-indexed archive.
The stage-19 integral has the identical source and kernel in Full87.
No simplex floor certificate or physical coefficient bound is assumed. -/
namespace ImbalancedChen.P1Full87ArchiveSlotLedger
noncomputable section
open scoped Classical BigOperators
open Set MeasureTheory
open P2OriginalCertificateBudget
open P4AOriginalFull87SourceDictionary (Cell)
open P4AOriginalFull87ArchiveSourceIndex (archivedRecordForOriginalCell)
open P4AOriginalFull87CellIndexedArchiveWeight (original_cell_archive_selected_sum_exact)
open P4AOriginalFull87ArchivedStageNumericReconcile
open P4AOriginalFull87SourcePrimeTests (cellIntegral)
open P4AOriginalFull87StrictActionTrim (sourceSet)
open P4AOriginalFull87EighthKernelControl (kernel)
open P2OriginalSaving19SourceMeasure (selectedSaving selectedSaving_eq_sum_cells)

/-- The six existing original archive family totals agree separately
with the six adopted ledger slots, before adding the final increments. -/
theorem original_archive_family_slots :
    radialWhole = savingLower 14 ∧
    (ascendingRows.map Prod.snd).sum = savingLower 15 ∧
    (descendingRows.map Prod.snd).sum = savingLower 16 ∧
    (unequalRows.map MomentArchiveRow.final).sum = savingLower 17 ∧
    (thirdRows.map MomentArchiveRow.final).sum = savingLower 18 ∧
    (historyRows.map MomentArchiveRow.final).sum = savingLower 19 := by
  rw [ascending_sum_exact,descending_sum_exact,unequal_final_sum_exact,
    third_final_sum_exact,history_final_sum_exact]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The two refinements are increments, not two additional base cells.
This exact arithmetic is independent of the outstanding integral certificates. -/
theorem original_eight_slot_archive_sum :
    (∑ c : Cell, (archivedRecordForOriginalCell c).2) +
      savingLower 20 + savingLower 21 =
      ∑ j : Fin 8, savingLower ⟨14 + j.val,by omega⟩ := by
  rw [original_cell_archive_selected_sum_exact]
  rw [show savingLower 20 = (77410436074156865471 : ℚ)/79228162514264337593543950336 from rfl,
    show savingLower 21 = (481322793305152847935 : ℚ)/79228162514264337593543950336 from rfl]
  norm_num [savingLower,Fin.sum_univ_succ]

/-- The manuscript's STRICT F036 threshold, not just positivity.
Uses the existing rational endpoints and actual currentK. -/
theorem F036_upper_slack_strict :
    (96522 / 10^12 : ℝ) < currentK - ((rawUpper : ℝ) + 2 * (upperReserve : ℝ)) := by
  rw [endpoint_slack]
  norm_num [upperSlack]

/-- G19's complete thirteen-cell integral is exactly its Full87 part.
This consumes the original strict exported ownership join and preserves
both actual cap factors and the entire coordinate product. -/
theorem original19_selectedSaving_eq_full87 :
    selectedSaving = ∑ i : Fin 13, cellIntegral (.ascendingPair i) := by
  rw [selectedSaving_eq_sum_cells]
  apply Finset.sum_congr rfl
  intro i _
  have hsource : sourceSet (.ascendingPair i) = OriginalAscendingThirteenCellOwnership.cell i := by
    ext t
    exact OriginalAscendingThirteenExportOwnershipJoin.strictExportedRows_iff_StrictRows i t
  unfold cellIntegral
  rw [hsource]
  rfl

end
end ImbalancedChen.P1Full87ArchiveSlotLedger

