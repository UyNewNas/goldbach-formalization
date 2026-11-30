import ImbalancedChen.P1OriginalFifthCorrelatedRawBoxGates
import ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock142

namespace ImbalancedChen.P5HistoricalTypedGateAdmissibility
open P1OriginalPrefixRowDecodeSoundness P1OriginalFifthCorrelatedRawBoxGates

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem firstGateChunk :
    ∀ raw ∈ Data.P1HistoricalFifthSavedDataBlock142.rows.toList.take 32,
      correlatedRawBoxGateCheck 0 raw = true := by
  decide +kernel

end ImbalancedChen.P5HistoricalTypedGateAdmissibility
