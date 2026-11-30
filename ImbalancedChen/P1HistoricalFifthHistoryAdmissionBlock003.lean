import ImbalancedChen.P1HistoricalFifthHistoryAdmissionBlock000
import ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock003

/-!
Original historical admission: saved 2048-row data block 003.
The predicate and the 11 integer planes are inherited from the
kernel-checked exact original finite core. This is one closed finite
source certificate, not a global dynamic Full87 policy conclusion.
-/
namespace ImbalancedChen.P1HistoricalFifthHistoryAdmission

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem block003_original_history_admission :
    ∀ raw ∈ ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock003.rows.toList,
      originalHistoryAdmission raw := by
  decide +kernel

end ImbalancedChen.P1HistoricalFifthHistoryAdmission
