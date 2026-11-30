import ImbalancedChen.P1OpaqueRowBoundary
import ImbalancedChen.P1HistoricalFifthDecodedIndexBridge

/-! Minimal sourceRow-to-archive decoder bridge: no global licensed set. -/
namespace ImbalancedChen.P1HistoricalFifthSourceArchiveMembership
noncomputable section
attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows
open ImbalancedChen.P1HistoricalFifthIndexBridge
open ImbalancedChen.P1OpaqueRowBoundary
open ImbalancedChen.P1HistoricalFifthDecodedIndexBridge
open ImbalancedChen.P1OriginalVariableFifthContinuation
open ImbalancedChen.P1OriginalPrefixRowDecodeSoundness
open ImbalancedChen.P1HistoricalFifthTableParser

theorem sourceDecoded_in_actualArchive (m : ℕ) (i : ArchiveIndex)
    (r : FifthRow m)
    (hr : r ∈ decodeFifthRows (sourceRow i) m) :
    r ∈ decodeTableAt ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows m := by
  have hdecEq :
      decodeFifthRows (sourceRow i) m =
        decodeFifthRows (archiveRow i) m :=
    congrArg (fun raw : FifthWireRow => decodeFifthRows raw m) (sourceRow_eq i)
  exact (decoded_actual_iff_source_index m r).mpr ⟨i, hdecEq ▸ hr⟩

end
end ImbalancedChen.P1HistoricalFifthSourceArchiveMembership
