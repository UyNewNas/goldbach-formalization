import ImbalancedChen.P1HistoricalFifthHistoryAdmissionBlock000
import ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock031

/-!
Exact original archived history admission for source block 031.
Reuses original integer formula and data, no new assumption.
This is not an actual dynamic Full87 owner or signed gain statement.
-/
namespace ImbalancedChen.P1HistoricalFifthHistoryAdmission

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem block031_original_history_admission :
    ∀ raw ∈ ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock031.rows.toList,
      originalHistoryAdmission raw := by
  decide +kernel

end ImbalancedChen.P1HistoricalFifthHistoryAdmission
