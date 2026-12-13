import ImbalancedChen.F096FullDeletedHalfCore
import ImbalancedChen.F096InnerQ80
import ImbalancedChen.Certificates.P2PairedSupportFubiniCore

/-! SOURCE_ONLY / NOT_ROOT_ACCEPTED.
Connect the new finite Q80 checker to the original deleted U11 integral,
without importing the old numerical enclosure. The strip checks remain
explicit obligations, and no parent-cell ownership is asserted. -/
namespace ImbalancedChen.F096DeletedQ80Assembly
noncomputable section
open MeasureTheory Set
open ImbalancedChen.Certificates
open PairedV2 PairedV2.FullMask
open P2AdoptedUnion P2PairedSupportFubini P2SemanticGainSetIntegral
open F096ActualDeletedSwitch

theorem inner_union_lower (hc : ∀ i : Fin 186, F096InnerQ80.StripChecked i) :
    (55858378943374979 / 100000000000000000000 : ℝ) ≤
      unionSemanticIntegral := by
  have h := (F096InnerQ80.integral_lower_of_all_strips hc).le
  rw [← unionIntegral_eq_integral] at h
  exact h.trans unionSemanticIntegral_ge_constant

theorem deleted_extra_lower (hc : ∀ i : Fin 186, F096InnerQ80.StripChecked i) :
    (55858378943374979 / 100000000000000000000 : ℝ) ≤
      ∫ x in deletedDomain, semanticKernel x := by
  apply (inner_union_lower hc).trans
  unfold unionSemanticIntegral
  apply setIntegral_mono_set integrableOn_deleted_semantic
  · filter_upwards [ae_restrict_mem measurableSet_deletedDomain] with x hx
    exact semantic_nonneg_deleted hx
  · exact Filter.Eventually.of_forall (fun x hx => inner_region_subset_deleted hx)

theorem deleted_split :
    (∫ x in deletedDomain, buchstabKernel x) -
      (∫ x in deletedDomain, halfBaselineKernel x) =
      ∫ x in deletedDomain, semanticKernel x := by
  rw [← integral_sub integrableOn_deleted_buchstab integrableOn_deleted_half]
  exact integral_congr_ae (Filter.Eventually.of_forall
    buchstabKernel_sub_halfBaselineKernel)

theorem deleted_exact_budget (hc : ∀ i : Fin 186, F096InnerQ80.StripChecked i) :
    (2095161/1000000000 : ℝ) + 3799514/1000000000 +
      55858378943374979/100000000000000000000 <
        ∫ x in deletedDomain,buchstabKernel x := by
  linarith only [F096FullDeletedHalf.full_half_baseline_lower,
    deleted_split, deleted_extra_lower hc]

theorem deleted_three_gains (hc : ∀ i : Fin 186, F096InnerQ80.StripChecked i) :
    (6453258/1000000000 : ℝ) < ∫ x in deletedDomain,buchstabKernel x := by
  linarith only [deleted_exact_budget hc]

end
end ImbalancedChen.F096DeletedQ80Assembly
