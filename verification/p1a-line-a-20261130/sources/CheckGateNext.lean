import ImbalancedChen.P1OriginalFifthCorrelatedRawBoxGates
import ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock142

namespace ImbalancedChen.P5HistoricalTypedGateAdmissibility
open P1OriginalPrefixRowDecodeSoundness P1OriginalFifthCorrelatedRawBoxGates

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem nextGateChunk :
    ∀ raw ∈ (Data.P1HistoricalFifthSavedDataBlock142.rows.toList.drop 32).take 128,
      correlatedRawBoxGateCheck 0 raw = true := by
  decide +kernel

end ImbalancedChen.P5HistoricalTypedGateAdmissibility
