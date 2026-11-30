import ImbalancedChen.P1OriginalFifthCorrelatedRawBoxGates
import ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock001
import ImbalancedChen.P5HistoricalZeroGateIntegerBridge

namespace ImbalancedChen.P5HistoricalTypedGateAdmissibility
open P1OriginalPrefixRowDecodeSoundness P1OriginalFifthCorrelatedRawBoxGates
open P5HistoricalZeroGateIntegerBridge

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem block001_first128_original_zero_gates :
    ∀ raw ∈ Data.P1HistoricalFifthSavedDataBlock001.rows.toList.take 128,
      correlatedRawBoxGateCheck 0 raw = true := by
  have hall : (Data.P1HistoricalFifthSavedDataBlock001.rows.toList.take 128).all
      (fun raw => decide (integerZeroGateRows raw)) = true := by
    decide +kernel
  intro raw hraw
  have hrow : integerZeroGateRows raw :=
    of_decide_eq_true (List.all_eq_true.mp hall raw hraw)
  exact (integerZeroGateRows_iff raw).mp hrow

end ImbalancedChen.P5HistoricalTypedGateAdmissibility
