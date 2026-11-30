import ImbalancedChen.P1HistoricalFifthTypedArchiveShape

/-!
P1.4 narrow index bridge for the verified typed archive.

This module *only* proves that the 292633 positional indices correspond to
members of the already formalized typed row list. It does not prove byte-level
source authentication, dynamic historical owners, Full87 policies, or signed
numerical gain. Keep this separate from the heavy owner/gate construction.
-/

namespace ImbalancedChen.P1HistoricalFifthIndexBridge

open ImbalancedChen.P1HistoricalFifthTypedArchiveShape
open ImbalancedChen.P1OriginalPrefixRowDecodeSoundness

abbrev ArchiveIndex := Fin 292633

/-- Transport a bounded natural index using the independently proved total
length, without unfolding all 143 literal archive blocks in dependent types. -/
private def sourceIndex (i : ArchiveIndex) :
    Fin ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows.toList.length :=
  ⟨i.val, by simpa only [rows_toList_length] using i.isLt⟩

/-- Positional row lookup retains the original ordered archive index. -/
def archiveRow (i : ArchiveIndex) : FifthWireRow :=
  ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows.toList[(sourceIndex i).val]

theorem archiveIndex_card : Fintype.card ArchiveIndex = 292633 := by
  simp only [ArchiveIndex, Fintype.card_fin]

theorem archiveRow_source_member (i : ArchiveIndex) :
    archiveRow i ∈ ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows.toList := by
  exact List.getElem_mem (sourceIndex i).isLt

/-- Every typed source row has an original positional witness; a separate
Finset representation must not silently discard archive multiplicity. -/
theorem source_member_iff_index (row : FifthWireRow) :
    row ∈ ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows.toList ↔
      ∃ i : ArchiveIndex, archiveRow i = row := by
  constructor
  · intro hr
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hr
    let i : ArchiveIndex := ⟨j.val, by simpa only [rows_toList_length] using j.isLt⟩
    refine ⟨i, ?_⟩
    have hij : sourceIndex i = j := Fin.ext rfl
    simpa only [archiveRow, hij, List.get_eq_getElem] using hj
  · rintro ⟨i, hi⟩
    exact hi ▸ archiveRow_source_member i

end ImbalancedChen.P1HistoricalFifthIndexBridge

