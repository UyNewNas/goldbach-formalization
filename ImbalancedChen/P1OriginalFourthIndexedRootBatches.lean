import ImbalancedChen.P1OriginalFourthIndexedArchive
import ImbalancedChen.P1OriginalFourthRootPartition

/-! Each root certificate reads only its selected original row positions.
The root keys and exact positions can be checked in independent batches. -/

namespace ImbalancedChen.P1OriginalFourthIndexedRootBatches

open P1OriginalFourthPackedTable
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthIndexedArchive
open P1OriginalFourthGuillotineBlocks
open P1OriginalFourthRootPartition

abbrev RootIndices := Endpoints × List ℕ

noncomputable def readIndexedRow (i : ℕ) : Option FourthWireRow :=
  ((decodeWireRows (archiveBlockBytesIndexed i 1)).getD [])[0]?

theorem readIndexedRow_eq (i : ℕ) :
    readIndexedRow i = originalFourthWireRows[i]? := by
  rw [readIndexedRow, decode_archiveBlockIndexed]
  simp only [Option.getD_some]
  rw [List.getElem?_take_of_lt (by decide : (0 : ℕ) < 1), List.getElem?_drop, Nat.add_zero]

private def emptyRow : FourthWireRow := ⟨fun _ => 0, fun _ => 0, 0⟩

noncomputable def rootRows (group : RootIndices) : Endpoints × List FourthWireRow :=
  (group.1, group.2.map (fun i => (readIndexedRow i).getD emptyRow))

noncomputable def entryCheck (start count : ℕ) (group : RootIndices) : Bool :=
  (group.2.all (fun i => decide (start ≤ i ∧ i < start + count ∧ i < 3699127))) &&
    rootCheck group.1 (rootRows group).2

noncomputable def batchCheck (start count : ℕ) (batch : List RootIndices) : Bool :=
  batch.all (entryCheck start count)

theorem batchCheck_append (start count : ℕ) (left right : List RootIndices)
    (hl : batchCheck start count left = true) (hr : batchCheck start count right = true) :
    batchCheck start count (left ++ right) = true := by
  apply List.all_eq_true.mpr
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact List.all_eq_true.mp hl g h
  · exact List.all_eq_true.mp hr g h

/-- The check binds each selected position to its actual original archive
occurrence and also proves that the position lies in the stated range. -/
theorem batch_source_exact (start count : ℕ) (batch : List RootIndices)
    (h : batchCheck start count batch = true) (group : RootIndices) (hg : group ∈ batch)
    (i : ℕ) (hi : i ∈ group.2) :
    start ≤ i ∧ i < start + count ∧ ∃ r,
      originalFourthWireRows[i]? = some r ∧ readIndexedRow i = some r ∧ r ∈ (rootRows group).2 := by
  have he := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h group hg)).1
  obtain ⟨hlo, hhi, ha⟩ := of_decide_eq_true (List.all_eq_true.mp he i hi)
  have hidx : i < originalFourthWireRows.length := by
    simpa only [originalFourth_wire_source.2.1] using ha
  let r := originalFourthWireRows[i]
  have hrow : originalFourthWireRows[i]? = some r := List.getElem?_eq_getElem hidx
  have hread := (readIndexedRow_eq i).trans hrow
  refine ⟨hlo, hhi, r, hrow, hread, List.mem_map.mpr ⟨i, hi, ?_⟩⟩
  simp only [hread, Option.getD_some]

/-- Checked root batches combine using the original physical half-open
box separation, including distinct roots in the same first-coordinate strip. -/
theorem batch_halfOpen_disjoint (start count : ℕ) (batch : List RootIndices)
    (h : batchCheck start count batch = true)
    (hIDs : batch.Pairwise (fun a b => a.1 ≠ b.1)) :
    ((batch.map rootRows).flatMap Prod.snd).Pairwise Sep := by
  apply rootPartition_halfOpen_disjoint
  · exact List.pairwise_map.mpr hIDs
  · intro p hp
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h g hg)).2

end ImbalancedChen.P1OriginalFourthIndexedRootBatches
