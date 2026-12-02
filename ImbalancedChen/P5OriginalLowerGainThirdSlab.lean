import ImbalancedChen.P5OriginalLowerGainThirdCore
import ImbalancedChen.ActualThirdOriginalSymmetricJensenLeaf

/-! Outer integration for the original third lower gain. Open slab boundaries
permit ordinary disjointness; the reused reciprocal moments have the same mass. -/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open Set MeasureTheory
open P2OriginalLowerCompactStartCapConstructor (CompactStart)
open OriginalThirdSymmetricJensenSourceOnly (finPrismEquiv finPrismEquiv_symm_apply
  finPrismEquiv_volume_preserving)
open OriginalThirdTriangleMomentsSourceOnly (xyWeight xyTriangle xySquare triangleMass
  integral_xyTriangle_weight)
open scoped BigOperators

/-- An outer region with the open third-coordinate interval of one slab. -/
def lowerGainThreeSlab (s : Set (ℝ × ℝ)) (l r : ℝ) : Set (Fin 3 → ℝ) :=
  finPrismEquiv ⁻¹' (s ×ˢ Ioo l r)

theorem measurableSet_lowerGainThreeSlab {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (l r : ℝ) : MeasurableSet (lowerGainThreeSlab s l r) :=
  (hs.prod measurableSet_Ioo).preimage finPrismEquiv.measurable

private theorem integral_one_div_Ioo {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in Ioo a b, 1 / u) = Real.log (b / a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact integral_one_div_of_pos ha (ha.trans_le hab)

theorem lowerGainThree_rectangle_mass {xl xr yl yr : ℝ}
    (hxl : 0 < xl) (hyl : 0 < yl) (hx : xl ≤ xr) (hy : yl ≤ yr) :
    (∫ p in Ioo xl xr ×ˢ Ioo yl yr, xyWeight p) =
      Real.log (xr / xl) * Real.log (yr / yl) := by
  rw [Measure.volume_eq_prod]
  change (∫ p in Ioo xl xr ×ˢ Ioo yl yr, (1 / p.1) * (1 / p.2)
    ∂(volume.prod volume)) = _
  rw [setIntegral_prod_mul (fun x : ℝ => 1 / x) (fun y : ℝ => 1 / y),
    integral_one_div_Ioo hxl hx, integral_one_div_Ioo hyl hy]

/-- The diagonal history box keeps the strict order of the manuscript. -/
def lowerGainThreeDiagonal (a b : ℝ) : Set (ℝ × ℝ) :=
  (Ioo a b ×ˢ Ioo a b) ∩ {p | p.2 < p.1}

theorem measurableSet_lowerGainThreeDiagonal (a b : ℝ) :
    MeasurableSet (lowerGainThreeDiagonal a b) :=
  (measurableSet_Ioo.prod measurableSet_Ioo).inter
    (isOpen_lt continuous_snd continuous_fst).measurableSet

/-- Reuse the closed reciprocal triangle formula after removing its null edges. -/
theorem lowerGainThree_diagonal_mass {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ p in lowerGainThreeDiagonal a b, xyWeight p) = Real.log (b / a) ^ 2 / 2 := by
  have hne : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ p.1 := by
    rw [Measure.volume_eq_prod]
    have hm : MeasurableSet {p : ℝ × ℝ | p.2 ≠ p.1} :=
      (isClosed_eq continuous_snd continuous_fst).measurableSet.compl
    exact (Measure.ae_prod_iff_ae_ae hm).mpr
      (Filter.Eventually.of_forall (fun x => volume.ae_ne x))
  have hf (x : ℝ) : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ x := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne x)
  have hs (x : ℝ) : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ x := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne x)
  have heq : lowerGainThreeDiagonal a b =ᵐ[volume] xyTriangle a b := by
    filter_upwards [hne, hf a, hf b, hs a, hs b] with p hp hpa hpb hqa hqb
    apply propext
    change ((a < p.1 ∧ p.1 < b) ∧ (a < p.2 ∧ p.2 < b)) ∧ p.2 < p.1 ↔
      ((a ≤ p.1 ∧ p.1 ≤ b) ∧ (a ≤ p.2 ∧ p.2 ≤ b)) ∧ p.2 ≤ p.1
    exact ⟨fun h => ⟨⟨⟨h.1.1.1.le, h.1.1.2.le⟩, ⟨h.1.2.1.le, h.1.2.2.le⟩⟩, h.2.le⟩,
      fun h => ⟨⟨⟨lt_of_le_of_ne h.1.1.1 hpa.symm, lt_of_le_of_ne h.1.1.2 hpb⟩,
        ⟨lt_of_le_of_ne h.1.2.1 hqa.symm, lt_of_le_of_ne h.1.2.2 hqb⟩⟩,
        lt_of_le_of_ne h.2 hp⟩⟩
  rw [setIntegral_congr_set heq, integral_xyTriangle_weight ha hab]
  rfl

/-- Integrate a uniform normalized slice floor over the actual slab. The
outer region may be an off-diagonal rectangle or a strict diagonal triangle. -/
theorem lowerGainThree_slab_integral_ge (S : CompactStart)
    {s : Set (ℝ × ℝ)} {xl xr yl yr l r c : ℝ}
    (hs : MeasurableSet s) (hxl : 0 < xl) (hyl : 0 < yl)
    (houter : s ⊆ Icc xl xr ×ˢ Icc yl yr) (hlr : l ≤ r)
    (hslab : lowerGainThreeSlab s l r ⊆ lowerGainPositiveBox S 3)
    (hf : ∀ p ∈ s, 4 / (p.1 * p.2) * c ≤
      ∫ z in l..r, lowerGainIdealThreeKernel S ![p.1, p.2, z]) :
    4 * c * (∫ p in s, xyWeight p) ≤
      ∫ t in lowerGainThreeSlab s l r, lowerGainIdealThreeKernel S t := by
  let G (p : (ℝ × ℝ) × ℝ) := lowerGainIdealThreeKernel S ![p.1.1, p.1.2, p.2]
  have hcoord (p : (ℝ × ℝ) × ℝ) :
      finPrismEquiv.symm p = (![p.1.1, p.1.2, p.2] : Fin 3 → ℝ) :=
    finPrismEquiv_symm_apply p
  have hpre : finPrismEquiv.symm ⁻¹' lowerGainThreeSlab s l r = s ×ˢ Ioo l r := by
    simp [lowerGainThreeSlab, preimage_preimage]
  have hp := finPrismEquiv_volume_preserving.symm finPrismEquiv
  have hI : IntegrableOn G (s ×ˢ Ioo l r) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← hpre]
    simpa only [Function.comp_def, G, hcoord] using
      (hp.integrableOn_comp_preimage finPrismEquiv.symm.measurableEmbedding).2
        ((integrableOn_lowerGainIdealThreeKernel S).mono_set hslab)
  have htransport := hp.setIntegral_preimage_emb finPrismEquiv.symm.measurableEmbedding
    (lowerGainIdealThreeKernel S) (lowerGainThreeSlab s l r)
  rw [hpre, Measure.volume_eq_prod] at htransport
  simp only [hcoord] at htransport
  change (∫ p in s ×ˢ Ioo l r, G p ∂(volume.prod volume)) = _ at htransport
  rw [setIntegral_prod _ hI] at htransport
  have hinner : IntegrableOn (fun p => ∫ z in Ioo l r, G (p, z)) s := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hI
    exact hI.integral_prod_left
  have hw : ContinuousOn (fun p : ℝ × ℝ => 4 * c * xyWeight p) (Icc xl xr ×ˢ Icc yl yr) := by
    apply continuousOn_const.mul
    unfold xyWeight
    exact (continuousOn_const.div continuous_fst.continuousOn
      (fun p hp => (hxl.trans_le hp.1.1).ne')).mul
      (continuousOn_const.div continuous_snd.continuousOn
        (fun p hp => (hyl.trans_le hp.2.1).ne'))
  have hminor : IntegrableOn (fun p => 4 * c * xyWeight p) s volume :=
    (hw.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set houter
  rw [← htransport, ← integral_const_mul]
  apply setIntegral_mono_on hminor hinner hs
  intro p hp
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlr]
  have he : 4 * c * xyWeight p = 4 / (p.1 * p.2) * c := by unfold xyWeight; ring
  rw [he]
  simpa only [G] using hf p hp

/-- Finite disjoint slabs can be credited together to the same full integral. -/
theorem lowerGainFullThreeIntegral_ge_disjoint (S : CompactStart) {ι : Type*}
    (cells : Finset ι) (region : ι → Set (Fin 3 → ℝ)) (credit : ι → ℝ)
    (hm : ∀ i ∈ cells, MeasurableSet (region i))
    (hd : (↑cells : Set ι).PairwiseDisjoint region)
    (hsub : ∀ i ∈ cells, region i ⊆ lowerGainPositiveBox S 3)
    (hle : ∀ i ∈ cells, credit i ≤ ∫ t in region i, lowerGainIdealThreeKernel S t) :
    ∑ i ∈ cells, credit i ≤ lowerGainFullThreeIntegral S := by
  have hI := integrableOn_lowerGainIdealThreeKernel S
  have hbox : MeasurableSet (lowerGainPositiveBox S 3) :=
    MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioo)
  have hnon : 0 ≤ᵐ[volume.restrict (lowerGainPositiveBox S 3)] lowerGainIdealThreeKernel S := by
    filter_upwards [ae_restrict_mem hbox] with t ht
    exact lowerGainIdealThreeKernel_nonneg S ht
  have hUnion : (⋃ i ∈ cells, region i) ⊆ lowerGainPositiveBox S 3 := by
    intro t ht
    simp only [mem_iUnion] at ht
    obtain ⟨i, hi, ht⟩ := ht
    exact hsub i hi ht
  calc
    _ ≤ ∑ i ∈ cells, ∫ t in region i, lowerGainIdealThreeKernel S t := Finset.sum_le_sum hle
    _ = ∫ t in ⋃ i ∈ cells, region i, lowerGainIdealThreeKernel S t :=
      (integral_biUnion_finset cells hm hd (fun i hi => hI.mono_set (hsub i hi))).symm
    _ ≤ lowerGainFullThreeIntegral S := setIntegral_mono_set hI hnon hUnion.eventuallyLE

end ImbalancedChen.P5OriginalRestoreThirdEnvelope
