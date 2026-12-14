import ImbalancedChen.P5OriginalLowerGainBaselineCore
import ImbalancedChen.P5OriginalLowerGainFullRestore

/-! Numerical-certificate consumer; the analytic declarations retain their
original names in the imported Core module. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology
open P2OriginalLowerCompactStartCapConstructor
open P2LowerCapPlanIntegerRetention
open P5OriginalStartsCommonBetaCount
open MathlibNt.SieveTheory

/-- S1 may retain the exact same policy while crediting only the second
start's third gain and the already certified restoration. No negative
cost is removed, and no saved I3 endpoint is postulated. -/
theorem ordinary_third_restore_le_full_baseline (Sa Sh : CompactStart) :
    lowerGainOrdinaryGrouped 0 + lowerGainFullThreeIntegral Sh +
      (5900940623085383187303 : ℝ) / 2 ^ 80 ≤
        lowerGainFullRestoredBaseline Sa Sh := by
  have ha3 := lowerGainFullThreeIntegral_nonneg Sa
  have ha4 := lowerGainFullFourIntegral_nonneg Sa
  have ha5 := lowerGainFullFiveIntegral_nonneg Sa
  have hh4 := lowerGainFullFourIntegral_nonneg Sh
  have hh5 := lowerGainFullFiveIntegral_nonneg Sh
  have hr := sourceRestoreIntegral_bound
  unfold lowerGainFullRestoredBaseline lowerGainFullGrouped
  linarith

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
