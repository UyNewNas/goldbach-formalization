import ImbalancedChen.P1HistoricalFifthHistoryAdmissionBlock000
import ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock117

/-!
Exact original archived history admission for source block 117.
Reuses original integer formula and data, no new assumption.
This is not an actual dynamic Full87 owner or signed gain statement.
-/
namespace ImbalancedChen.P1HistoricalFifthHistoryAdmission

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem block117_original_history_admission :
    ∀ raw ∈ ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock117.rows.toList,
      originalHistoryAdmission raw := by
  decide +kernel

end ImbalancedChen.P1HistoricalFifthHistoryAdmission
