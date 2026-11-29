import ImbalancedChen.P1HistoricalFifthIndexBridge

namespace ImbalancedChen.P1OpaqueRowBoundary
open ImbalancedChen.P1HistoricalFifthIndexBridge
open ImbalancedChen.P1OriginalPrefixRowDecodeSoundness

@[irreducible] def sourceRow (i : ArchiveIndex) : FifthWireRow := archiveRow i

theorem sourceRow_eq (i : ArchiveIndex) : sourceRow i = archiveRow i := by
  unfold sourceRow
  exact Eq.refl (archiveRow i)

end ImbalancedChen.P1OpaqueRowBoundary
