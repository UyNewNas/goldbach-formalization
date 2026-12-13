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

def deletedDomain : Set LogFour :=
  originalDomain ∅ ∩ {x | (x 0,x 1) ∈ pairRegion}

theorem deletedDomain_subset_original : deletedDomain ⊆ originalDomain ∅ :=
  inter_subset_left

theorem deletedDomain_eq_sdiff :
    deletedDomain = originalDomain ∅ \ originalDomain pairRegion := by
  ext x
  simp only [deletedDomain,originalDomain,mem_inter_iff,mem_setOf_eq,
    mem_diff,mem_empty_iff_false,not_false_eq_true,and_true]
  tauto

theorem measurableSet_deletedDomain : MeasurableSet deletedDomain := by
  have h0 : Measurable (fun x : LogFour => x 0) := measurable_pi_apply 0
  have h1 : Measurable (fun x : LogFour => x 1) := measurable_pi_apply 1
  have hmask : {x : LogFour | (x 0,x 1) ∈ pairRegion} =
      ⋃ r : Row, {x : LogFour | (x 0,x 1) ∈ P1E0E1.pairCell r} := by
    ext x
    simp [pairRegion]
  rw [deletedDomain,hmask]
  apply (measurableSet_originalDomain ∅ measurableSet_empty).inter
  apply MeasurableSet.iUnion
  intro r
  exact (measurableSet_le measurable_const h0).inter
    ((measurableSet_lt h0 measurable_const).inter
      ((measurableSet_le measurable_const h1).inter
        (measurableSet_lt h1 measurable_const)))

theorem inner_region_subset_deleted : region ⊆ deletedDomain := by
  intro x hx
  obtain ⟨r,hr⟩ := Set.mem_iUnion.mp hx
  obtain ⟨haw,hwz,hzu,huh,hht,htd,_⟩ := row_fibre_argument r hr
  norm_num [a] at haw
  norm_num [h] at huh hht
  norm_num [d] at htd
  exact ⟨⟨haw.le,hwz,hzu,huh,hht.le,htd,by simp⟩,
    P1E0E1.fibre_region_projects_pairRegion hx⟩

theorem deleted_subset_box : deletedDomain ⊆ box := by
  intro x hx
  have hb := originalDomain_subset_compactBox ∅ hx.1
  simpa [box,compactBox,a,d] using hb

/-- Exact original U11 density, including the single Chen factor. -/
theorem quarter_switched_eq_buchstabKernel {x : LogFour}
    (hx : x ∈ deletedDomain) :
    (harmonicDensity x *
      switchedKernel (K : ℝ) LiLiuPrereqBuchstab.buchstab x)/4 =
        buchstabKernel x := by
  have h0 := (coordinates_pos (deleted_subset_box hx) 0).ne'
  have h1 := (coordinates_pos (deleted_subset_box hx) 1).ne'
  have h2 := (coordinates_pos (deleted_subset_box hx) 2).ne'
  have h3 := (coordinates_pos (deleted_subset_box hx) 3).ne'
  unfold harmonicDensity switchedKernel buchstabKernel weight pairedChenQuarterWeight
  rw [show 1-(x 0+x 1+x 2+x 3)=1-x 0-x 1-x 2-x 3 by ring]
  field_simp [h0,h1,h2,h3] <;> ring

theorem semantic_nonneg_deleted {x : LogFour} (hx : x ∈ deletedDomain) :
    0 ≤ semanticKernel x := by
  have harg := (originalDomain_argument_mem ∅ x hx.1).1
  have hhalf := LiLiuPrereqBuchstab.one_half_le_buchstab
    (show (1 : ℝ) ≤ (1-(x 0+x 1+x 2+x 3))/x 2 by linarith)
  have hw : 0 ≤ weight x := by
    rw [weight_eq_raw]
    exact mul_nonneg (by norm_num [K]) (rawKernel_nonneg (deleted_subset_box hx))
  apply mul_nonneg hw
  unfold gain pairedSemanticBuchstabGain
  rw [show 1-x 0-x 1-x 2-x 3=1-(x 0+x 1+x 2+x 3) by ring]
  exact sub_nonneg.mpr hhalf

theorem integrableOn_deleted_semantic :
    IntegrableOn semanticKernel deletedDomain volume :=
  integrableOn_semanticKernel_box.mono_set deleted_subset_box

theorem integrableOn_deleted_half :
    IntegrableOn halfBaselineKernel deletedDomain volume :=
  (continuousOn_halfBaselineKernel.integrableOn_compact isCompact_Icc).mono_set
    deleted_subset_box

theorem integrableOn_deleted_buchstab :
    IntegrableOn buchstabKernel deletedDomain volume :=
  (continuousOn_buchstabKernel.integrableOn_compact isCompact_Icc).mono_set
    deleted_subset_box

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
