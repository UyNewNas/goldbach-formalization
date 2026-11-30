import ImbalancedChen.P1HistoricalFifthIndexBridge
import ImbalancedChen.P1HistoricalFifthTableParser

/-!
P1.4: instantiate the existing table decoder through an exact positional
source-row witness, without unfolding the 292633 literal entries.

No new mathematical assumption: the source coverage hypothesis of the generic
lemma is supplied by the compiled source_member_iff_index theorem.
This is not a proof of raw NPY authenticity or any Full87 gate.
-/

namespace ImbalancedChen.P1HistoricalFifthDecodedIndexBridge

noncomputable section
open ImbalancedChen.P1HistoricalFifthIndexBridge
open ImbalancedChen.P1HistoricalFifthTableParser
open ImbalancedChen.P1OriginalVariableFifthContinuation hiding Label5
open ImbalancedChen.P1OriginalPrefixRowDecodeSoundness

private theorem decodeTableAt_iff_positional_witness
    {ι : Type*} (raw : Array FifthWireRow) (atIndex : ι → FifthWireRow)
    (hsource : ∀ wire, wire ∈ raw.toList ↔ ∃ i, atIndex i = wire)
    (m : ℕ) (r : FifthRow m) :
    r ∈ decodeTableAt raw m ↔ ∃ i : ι, r ∈ decodeFifthRows (atIndex i) m := by
  constructor
  · intro hr
    obtain ⟨wire, hwire, hdecoded⟩ := (mem_decodeTableAt raw m r).mp hr
    obtain ⟨i, hi⟩ := (hsource wire).mp hwire
    refine ⟨i, ?_⟩
    rw [hi]
    exact hdecoded
  · rintro ⟨i, hi⟩
    exact (mem_decodeTableAt raw m r).mpr
      ⟨atIndex i, (hsource (atIndex i)).mpr ⟨i, rfl⟩, hi⟩

theorem decoded_actual_iff_source_index (m : ℕ) (r : FifthRow m) :
    r ∈ decodeTableAt ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows m ↔
      ∃ i : ArchiveIndex, r ∈ decodeFifthRows (archiveRow i) m := by
  exact decodeTableAt_iff_positional_witness
    ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows
    archiveRow source_member_iff_index m r

end
end ImbalancedChen.P1HistoricalFifthDecodedIndexBridge

