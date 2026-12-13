import ImbalancedChen.F096FullDeletedHalfCore
import ImbalancedChen.F096ActualDeletedSwitch
import ImbalancedChen.F096FullFibreSum
import ImbalancedChen.Certificates.P2ContinuousFibreFubini

/-!
SOURCE_ONLY / NOT_ROOT_ACCEPTED.
Full open fibres with MOVING wall z<u, on the literal adopted pair cells.
For the lower bound it suffices to embed their disjoint union into the
actual half-open deleted domain: no null-wall equality is needed.
No arithmetic count is subtracted.
-/
namespace ImbalancedChen.F096FullDeletedHalf

noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval
open ImbalancedChen.Certificates
open PairedV2 PairedV2.FullMask
open P2AdoptedUnion P2PairedSupportFubini P2ContinuousFibreFubini
open P2SemanticGainSetIntegral
open F096ActualDeletedSwitch

/-- Preserve the strict extra certificate endpoint required by the already
compiled retained_switch_budget interface, not only its rounded target. -/
theorem full_deleted_exact_budget :
    (2095161/1000000000 : ℝ) + 3799514/1000000000 +
      55858378943374979/100000000000000000000 <
        ∫ x : Point in deletedDomain,buchstabKernel x := by
  linarith only [full_half_baseline_lower,full_deleted_buchstab_ge_half_add_extra]

theorem full_deleted_three_gains :
    (6453258/1000000000 : ℝ) <
      ∫ x : Point in deletedDomain,buchstabKernel x := by
  linarith only [full_deleted_exact_budget]

end
end ImbalancedChen.F096FullDeletedHalf
