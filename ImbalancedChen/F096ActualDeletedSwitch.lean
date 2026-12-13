import ImbalancedChen.F096ActualDeletedSwitchCore
import ImbalancedChen.Certificates.P2SemanticGainSetIntegral
import ImbalancedChen.P5ZU11CanonicalSwitchedIntegrable
import ImbalancedChen.P1AdoptedE0E1Geometry

/-!
SOURCE_ONLY / UNCOMPILED / NOT_ROOT_ACCEPTED.
F096.additive: literal adopted inner fibre inside the full deleted U11
domain. The full deleted switch kernel is split into the old half-baseline
and the actual nonnegative Buchstab excess. The extra certificate is
transferred by set integral monotonicity, not by a pointwise majorant
inferred from an average. The n48 ownership and the two old crop
enclosures are separate outstanding obligations.
-/
namespace ImbalancedChen.F096ActualDeletedSwitch

noncomputable section

open Set MeasureTheory
open Certificates.PairedV2
open Certificates.PairedV2.FullMask
open Certificates.PairedV2.FullMask.P1E0E1 (pairRegion)
open Certificates.PairedV2.FullMask.P2AdoptedUnion
open Certificates.PairedV2.FullMask.P2SemanticGainSetIntegral
open P2HistoricalFibreBinding
open P5Z.U11Integral P5Z.U11Canonical

/-- The extra bound on the adopted inner fibre is also a lower bound on
the extra integral over the whole ORIGINAL deleted U11 domain. -/
theorem full_deleted_extra_lower :
    (55858378943374979 / 100000000000000000000 : ℝ) ≤
      ∫ x in deletedDomain, semanticKernel x := by
  apply unionSemanticIntegral_lower.trans
  unfold unionSemanticIntegral
  apply setIntegral_mono_set integrableOn_deleted_semantic
  · filter_upwards [ae_restrict_mem measurableSet_deletedDomain] with x hx
    exact semantic_nonneg_deleted hx
  · exact Filter.Eventually.of_forall (fun x hx => inner_region_subset_deleted hx)

/-- Full deletion, not just the inner support: old half-baseline PLUS
the certified extra gain. Old crop enclosures are not asserted here. -/
theorem full_deleted_buchstab_ge_half_add_extra :
    (∫ x in deletedDomain, halfBaselineKernel x) +
        (55858378943374979 / 100000000000000000000 : ℝ) ≤
      ∫ x in deletedDomain, buchstabKernel x := by
  have hsplit :
      (∫ x in deletedDomain, buchstabKernel x) -
        (∫ x in deletedDomain, halfBaselineKernel x) =
        ∫ x in deletedDomain, semanticKernel x := by
    rw [← integral_sub integrableOn_deleted_buchstab integrableOn_deleted_half]
    exact integral_congr_ae (Filter.Eventually.of_forall
      buchstabKernel_sub_halfBaselineKernel)
  linarith only [hsplit,full_deleted_extra_lower]

end

end ImbalancedChen.F096ActualDeletedSwitch
