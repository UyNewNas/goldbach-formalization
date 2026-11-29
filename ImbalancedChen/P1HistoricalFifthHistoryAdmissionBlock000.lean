import ImbalancedChen.P5OriginalHistoryGapCornerFiniteCore
import ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock000

/-!
Exact historical integer admission on first original 2048 rows.
Predicate and 11 plane arithmetic were copied exactly from the existing
P5OriginalHistoryGapCorner source into independently compiled core.
No new axiom/sorry/admit/native_decide/unsafe, no policy/gain inference.
-/
namespace ImbalancedChen.P1HistoricalFifthHistoryAdmission
open ImbalancedChen.P1OriginalPrefixRowDecodeSoundness
open ImbalancedChen.P5OriginalHistoryGapCornerFiniteCore

def originalHistoryAdmission (raw : FifthWireRow) : Prop :=
  rawKeyOrdered raw ∧ 0 < producerThirdGap400 raw

instance originalHistoryAdmissionDecidable (raw : FifthWireRow) :
    Decidable (originalHistoryAdmission raw) := by
  unfold originalHistoryAdmission rawKeyOrdered
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem block000_original_history_admission :
    ∀ raw ∈ ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock000.rows.toList,
      originalHistoryAdmission raw := by
  decide +kernel

end ImbalancedChen.P1HistoricalFifthHistoryAdmission
