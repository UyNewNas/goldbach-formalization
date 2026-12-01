import ImbalancedChen.P1OriginalFourthRootPartition

/-! A bounded row-index certificate uses array lookups for the original
position, the grouped position, and the inverse. It retains every wire
occurrence through its position and compares all nine original fields. -/

namespace ImbalancedChen.P1OriginalFourthIndexBlocks

open P1OriginalFourthPackedTable
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthManifestSegments
open P1OriginalFourthGuillotineBlocks
open P1OriginalFourthRootPartition

private def emptyRow : FourthWireRow := ⟨fun _ => 0, fun _ => 0, 0⟩

/-- Missing indices fail the range conditions instead of selecting a valid
archive position. -/
def indexAt (table : Array ℕ) (size i : ℕ) : ℕ := table[i]?.getD size

def sameRow (a b : FourthWireRow) : Prop :=
  a.lo = b.lo ∧ a.hi = b.hi ∧ a.mask = b.mask

instance (a b : FourthWireRow) : Decidable (sameRow a b) := by
  unfold sameRow
  infer_instance

private theorem sameRow_eq {a b : FourthWireRow} (h : sameRow a b) : a = b := by
  cases a
  cases b
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

def atPosition (source grouped : Array FourthWireRow) (order inverse : Array ℕ) (i : ℕ) : Prop :=
  let n := source.size
  let o := indexAt order n i
  let j := indexAt inverse n i
  i < n ∧ i < grouped.size ∧ o < n ∧ j < n ∧ indexAt order n j = i ∧
    sameRow (grouped[i]?.getD emptyRow) (source[o]?.getD emptyRow)

instance (source grouped : Array FourthWireRow) (order inverse : Array ℕ) (i : ℕ) :
    Decidable (atPosition source grouped order inverse i) := by
  unfold atPosition
  infer_instance

/-- A certificate for this half-open position range uses indexed retrieval.
The count can be bounded independently of the original archive length. -/
def indexBlockCheck (source grouped : Array FourthWireRow) (order inverse : Array ℕ)
    (start count : ℕ) : Bool :=
  (List.range count).all (fun d => decide (atPosition source grouped order inverse (start + d)))

theorem indexBlockCheck_sound (source grouped : Array FourthWireRow) (order inverse : Array ℕ)
    (start count i : ℕ) (h : indexBlockCheck source grouped order inverse start count = true)
    (hlo : start ≤ i) (hhi : i < start + count) :
    atPosition source grouped order inverse i := by
  have hd : i - start ∈ List.range count := List.mem_range.mpr (by omega)
  have hp := List.all_eq_true.mp h (i - start) hd
  have he : start + (i - start) = i := by omega
  rw [he] at hp
  exact of_decide_eq_true hp

private theorem indexedArrayEq (array : Array FourthWireRow) (rows : List FourthWireRow)
    (h : array.toList = rows) (i : ℕ) (hi : i < array.size) (hr : i < rows.length) :
    array[i] = rows[i] := by
  subst rows
  simp only [Array.getElem_toList]

/-- The checked blocks supply the exact inverse and row bindings required
by the archive root composition theorem. -/
theorem archive_halfOpen_disjoint_of_indexBlocks
    (roots : List (Endpoints × List FourthWireRow))
    (hIDs : roots.Pairwise (fun a b => a.1 ≠ b.1))
    (hRootChecks : ∀ p ∈ roots, rootCheck p.1 p.2 = true)
    (source grouped : Array FourthWireRow) (order inverse : Array ℕ)
    (hSource : source.toList = originalFourthWireRows)
    (hGrouped : grouped.toList = roots.flatMap Prod.snd)
    (hSize : grouped.size = source.size)
    (hBlocks : ∀ i < source.size, ∃ start count, start ≤ i ∧ i < start + count ∧
      indexBlockCheck source grouped order inverse start count = true) :
    originalFourthWireRows.Pairwise Sep := by
  have sourceSize : source.size = originalFourthWireRows.length := by
    rw [← hSource, Array.length_toList]
  have groupedSize : (roots.flatMap Prod.snd).length = originalFourthWireRows.length := by
    rw [← hGrouped, Array.length_toList, hSize, sourceSize]
  have hAt (i : ℕ) (hi : i < originalFourthWireRows.length) :
      atPosition source grouped order inverse i := by
    obtain ⟨s, c, hl, hh, hb⟩ := hBlocks i (sourceSize.symm ▸ hi)
    exact indexBlockCheck_sound source grouped order inverse s c i hb hl hh
  let forward (i : Fin originalFourthWireRows.length) : Fin originalFourthWireRows.length :=
    ⟨indexAt order source.size i.val, by
      have hi := (hAt i.val i.isLt).2.2.1
      omega⟩
  let backward (i : Fin originalFourthWireRows.length) : Fin originalFourthWireRows.length :=
    ⟨indexAt inverse source.size i.val, by
      have hi := (hAt i.val i.isLt).2.2.2.1
      omega⟩
  apply archive_halfOpen_disjoint_of_rootIndexCover roots hIDs hRootChecks groupedSize forward backward
  · intro i
    exact Fin.ext (hAt i.val i.isLt).2.2.2.2.1
  · intro i
    have hi := hAt i.val i.isLt
    have h := sameRow_eq hi.2.2.2.2.2
    have hg : i.val < grouped.size := hi.2.1
    have hs : indexAt order source.size i.val < source.size := hi.2.2.1
    rw [Array.getElem?_eq_getElem hg, Array.getElem?_eq_getElem hs] at h
    change grouped[i.val] = source[(forward i).val] at h
    calc
      (roots.flatMap Prod.snd)[i.val]'(groupedSize.symm ▸ i.isLt) =
          grouped[i.val] := (indexedArrayEq grouped _ hGrouped _ hg _).symm
      _ = source[(forward i).val] := h
      _ = originalFourthWireRows[(forward i).val] :=
        indexedArrayEq source _ hSource _ hs _

private noncomputable def prefix150 : Array FourthWireRow :=
  ((decodeWireRows (archiveBlockBytes 0 150)).getD []).toArray

private theorem prefix150_toList : prefix150.toList = originalFourthWireRows.take 150 := by
  simp [prefix150, decode_archiveBlock]

/-- The indices emitted by the numeric archive partition for root
(14,13,13,12). Each position is checked against the exact original bytes. -/
def sampleIndices : List ℕ :=
  [2,3,8,9,10,11,12,13,24,25,28,29,30,31,34,35,81,82,83,84,85,86,88,89,90,91,92,93,94,137]

noncomputable def sampleRows : List FourthWireRow :=
  let source := prefix150
  sampleIndices.map (fun i => source[i]?.getD emptyRow)

private theorem sampleIndicesBound : sampleIndices.all (fun i => decide (i < 150)) = true := by
  decide

theorem sampleRow_eq_original (i : ℕ) (hi : i ∈ sampleIndices) :
    ∃ h : i < originalFourthWireRows.length,
      prefix150[i]?.getD emptyRow = originalFourthWireRows[i]'h := by
  have hsmall : i < 150 := of_decide_eq_true (List.all_eq_true.mp sampleIndicesBound i hi)
  have hprefix : (originalFourthWireRows.take 150).length = 150 := by
    simp [originalFourth_wire_source.2.1]
  have hlen : prefix150.size = 150 := by
    simpa only [Array.length_toList, hprefix] using congrArg List.length prefix150_toList
  have harray : i < prefix150.size := hlen.symm ▸ hsmall
  have htake : i < (originalFourthWireRows.take 150).length := hprefix.symm ▸ hsmall
  have horiginal : i < originalFourthWireRows.length := by
    rw [originalFourth_wire_source.2.1]
    omega
  refine ⟨horiginal, ?_⟩
  rw [Array.getElem?_eq_getElem harray]
  change prefix150[i] = originalFourthWireRows[i]
  exact (indexedArrayEq prefix150 _ prefix150_toList i harray htake).trans List.getElem_take

private theorem sampleRootCheck : rootCheck ![14,13,13,12] sampleRows = true := by
  decide

theorem sampleRoot_halfOpen_disjoint :
    sampleRows.length = 30 ∧ sampleRows.Pairwise Sep := by
  have h := sampleRootCheck
  simp only [rootCheck, Bool.and_eq_true] at h
  exact ⟨rfl, check_sound 40 _ _ _ h.2⟩

end ImbalancedChen.P1OriginalFourthIndexBlocks
