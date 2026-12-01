import ImbalancedChen.P1OriginalFourthArchiveIntegral
import ImbalancedChen.P1OriginalFourthQ80Prefix512Blocks
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual archived producer maximum keeps its original fixed eligibility
while its endpoint buffer tends to zero. On checked original rectangles,
the unbuffered physical density is the integrable dominating function. -/
namespace ImbalancedChen.P1OriginalFourthBufferedArchiveIntegral

noncomputable section
open Set Filter MeasureTheory Topology
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthGuillotineBlocks (box)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow)
open P1OriginalFourthArchiveMeasurable (rowSupport mem_rowSupport measurable_rowSupport measurable_producerProfile4)
open P1OriginalFourthPrefixPhysicalGain (archiveDensity)
open P1OriginalFourthArchiveIntegral (archiveDensity_integrableOn_prefix prefix_floor_sum_le_archiveIntegral)
open P1OriginalFourthN8193 (stored)
open P1OriginalFourthRowQ80Integral (rowUnits)
open P1OriginalVariableFourthContinuation (producerEligible producerProfile4 profile4
  finiteMax_le finiteMax_seed_le finiteMax_row_le producerProfile4_seed_le)
open OriginalU2CoupledRecurrenceSourceOnly (upper upper_antitone_gt_one)
open P1OriginalFourthFourSubintervals (upper_differentiable)

def archiveLevelAt (e : ℝ) (t : Point) : ℝ :=
  producerProfile4 e originalRows4 originalAdmission4 (oldCap t) t

def archiveDensityAt (e : ℝ) (t : Point) : ℝ :=
  4 * (upper ((oldCap t - total t) / t 3) - upper ((archiveLevelAt e t - total t) / t 3)) /
    (t 0 * t 1 * t 2 * (t 3)^2)

theorem archiveDensityAt_zero (t : Point) : archiveDensityAt 0 t = archiveDensity t := rfl

theorem archiveLevelAt_antitone (t : Point) : Antitone (fun e => archiveLevelAt e t) := by
  intro e f hef
  unfold archiveLevelAt producerProfile4 profile4
  apply finiteMax_le
  · exact finiteMax_seed_le _ _ _ _
  · intro r hr helig
    have h := finiteMax_row_le originalRows4 (fun row => producerEligible originalAdmission4 row t)
      (fun row => row.bufferedCandidate e t) (oldCap t) r hr helig
    have h' : r.bufferedCandidate f t ≤ r.bufferedCandidate e t := by
      unfold ProducerRow.bufferedCandidate
      linarith
    exact h'.trans h

theorem archiveLevelAt_lower (e : ℝ) (he : 0 ≤ e) (t : Point) :
    archiveLevelAt 0 t - 2 * e ≤ archiveLevelAt e t := by
  apply (sub_le_iff_le_add).mpr
  unfold archiveLevelAt producerProfile4 profile4
  apply finiteMax_le
  · have h := producerProfile4_seed_le e originalRows4 originalAdmission4 (oldCap t) t
    exact h.trans (le_add_of_nonneg_right (by positivity))
  · intro r hr helig
    have h := finiteMax_row_le originalRows4 (fun row => producerEligible originalAdmission4 row t)
      (fun row => row.bufferedCandidate e t) (oldCap t) r hr helig
    simp only [ProducerRow.bufferedCandidate, mul_zero, sub_zero] at h ⊢
    linarith

private theorem physical_prefix_member {n : ℕ} (hn : n ≤ 1500) {t : Point}
    (ht : t ∈ rowSupport (originalFourthWireRows.take n)) :
    ∃ r : ProducerRow, r.Geometry ∧ t ∈ r.box := by
  obtain ⟨raw, hraw, hbox⟩ := (mem_rowSupport _ _).mp ht
  have ha := P1OriginalFourthManifestDirectGeometry.firstManifest_prefix_admitted.2 raw
    ((List.take_sublist_take_left hn).subset hraw)
  refine ⟨raw.toProducerRow, originalAdmission4_geometry _ ha, ?_⟩
  change t ∈ P1OriginalFourthRowGap.box (toCommonRow raw) at hbox
  exact P1OriginalFourthRowGap.box_subset (toCommonRow raw) hbox

private theorem physical_denominator_nonneg (r : ProducerRow) (hg : r.Geometry)
    {t : Point} (ht : t ∈ r.box) : 0 ≤ t 0 * t 1 * t 2 * (t 3)^2 := by
  have h := r.ordered hg t ht
  have h3 := h.2.1
  have h2 := h3.trans_le h.2.2
  have h1 := h2.trans_le h.1.2.1
  have h0 := h1.trans_le h.1.2.2.1
  positivity

private theorem legal_level (e : ℝ) (r : ProducerRow) (hg : r.Geometry)
    {t : Point} (ht : t ∈ r.box) : 1 < (archiveLevelAt e t - total t) / t 3 := by
  have hpos := (r.ordered hg t ht).2.1
  have hOld := (r.residual_range hg t ht).1
  have hseed : oldCap t ≤ archiveLevelAt e t := producerProfile4_seed_le _ _ _ _ _
  exact hOld.trans_le (div_le_div_of_nonneg_right (sub_le_sub_right hseed (total t)) hpos.le)

theorem archiveDensityAt_nonneg (e : ℝ) (r : ProducerRow) (hg : r.Geometry)
    {t : Point} (ht : t ∈ r.box) : 0 ≤ archiveDensityAt e t := by
  have hpos := (r.ordered hg t ht).2.1
  have hseed : oldCap t ≤ archiveLevelAt e t := producerProfile4_seed_le _ _ _ _ _
  have horder := div_le_div_of_nonneg_right (sub_le_sub_right hseed (total t)) hpos.le
  have hle := upper_antitone_gt_one (r.residual_range hg t ht).1 (legal_level e r hg ht) horder
  unfold archiveDensityAt
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle))
    (physical_denominator_nonneg r hg ht)

theorem archiveDensityAt_antitone (r : ProducerRow) (hg : r.Geometry)
    {t : Point} (ht : t ∈ r.box) : Antitone (fun e => archiveDensityAt e t) := by
  intro e f hef
  have hpos := (r.ordered hg t ht).2.1
  have horder := div_le_div_of_nonneg_right
    (sub_le_sub_right (archiveLevelAt_antitone t hef) (total t)) hpos.le
  have hle := upper_antitone_gt_one (legal_level f r hg ht) (legal_level e r hg ht) horder
  unfold archiveDensityAt
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hle _) (by norm_num))
    (physical_denominator_nonneg r hg ht)

private def legalUpper : ℝ → ℝ := (Ioi (1 : ℝ)).piecewise upper (fun _ => 0)

private theorem measurable_legalUpper : Measurable legalUpper := by
  have h : ContinuousOn upper (Ioi (1 : ℝ)) := by
    intro x hx
    exact (upper_differentiable hx).continuousAt.continuousWithinAt
  exact h.measurable_piecewise continuous_const.continuousOn measurableSet_Ioi

theorem archiveDensityAt_aestronglyMeasurable {n : ℕ} (hn : n ≤ 1500) (e : ℝ) :
    AEStronglyMeasurable (archiveDensityAt e) (volume.restrict (rowSupport (originalFourthWireRows.take n))) := by
  have hold := P1OriginalFourthRowGap.old_continuous.measurable
  have hl : Measurable (archiveLevelAt e) := measurable_producerProfile4 e _ _ hold
  have htotal : Measurable total := by
    unfold total
    fun_prop
  have h3 : Measurable (fun t : Point => t 3) := measurable_pi_apply 3
  have hden : Measurable (fun t : Point => t 0 * t 1 * t 2 * (t 3)^2) := by fun_prop
  have hm : Measurable (fun t : Point =>
      4 * (legalUpper ((oldCap t - total t) / t 3) -
        legalUpper ((archiveLevelAt e t - total t) / t 3)) / (t 0 * t 1 * t 2 * (t 3)^2)) := by
    have a := measurable_legalUpper.comp ((hold.sub htotal).div h3)
    have b := measurable_legalUpper.comp ((hl.sub htotal).div h3)
    exact (measurable_const.mul (a.sub b)).div hden
  apply hm.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (measurable_rowSupport (originalFourthWireRows.take n))] with t ht
  obtain ⟨r, hg, hb⟩ := physical_prefix_member hn ht
  simp [archiveDensityAt, legalUpper, (r.residual_range hg t hb).1, legal_level e r hg hb]

theorem archiveDensityAt_integrableOn_prefix {n : ℕ} (hn : n ≤ 1500) {e : ℝ} (he : 0 ≤ e) :
    IntegrableOn (archiveDensityAt e) (rowSupport (originalFourthWireRows.take n)) := by
  refine Integrable.mono' (archiveDensity_integrableOn_prefix hn)
    (archiveDensityAt_aestronglyMeasurable hn e) ?_
  filter_upwards [ae_restrict_mem (measurable_rowSupport (originalFourthWireRows.take n))] with t ht
  obtain ⟨r, hg, hb⟩ := physical_prefix_member hn ht
  rw [Real.norm_eq_abs, abs_of_nonneg (archiveDensityAt_nonneg e r hg hb)]
  simpa only [archiveDensityAt_zero] using archiveDensityAt_antitone r hg hb he

private def bufferSeq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem bufferSeq_pos (k : ℕ) : 0 < bufferSeq k := by
  unfold bufferSeq
  positivity

private theorem bufferSeq_tendsto : Tendsto bufferSeq atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem densityAt_bufferSeq_tendsto (r : ProducerRow) (hg : r.Geometry)
    {t : Point} (ht : t ∈ r.box) :
    Tendsto (fun k => archiveDensityAt (bufferSeq k) t) atTop (𝓝 (archiveDensity t)) := by
  have hlower : Tendsto (fun k => archiveLevelAt 0 t - 2 * bufferSeq k) atTop
      (𝓝 (archiveLevelAt 0 t)) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (bufferSeq_tendsto.const_mul (2 : ℝ))
  have hlevel : Tendsto (fun k => archiveLevelAt (bufferSeq k) t) atTop
      (𝓝 (archiveLevelAt 0 t)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
      (fun k => archiveLevelAt_lower (bufferSeq k) (bufferSeq_pos k).le t)
      (fun k => archiveLevelAt_antitone t (bufferSeq_pos k).le)
  have hratio : Tendsto (fun k => (archiveLevelAt (bufferSeq k) t - total t) / t 3) atTop
      (𝓝 ((archiveLevelAt 0 t - total t) / t 3)) :=
    (hlevel.sub tendsto_const_nhds).div_const _
  have hUpper := ((upper_differentiable (legal_level 0 r hg ht)).continuousAt.tendsto).comp hratio
  change Tendsto (fun k => upper ((archiveLevelAt (bufferSeq k) t - total t) / t 3)) atTop
    (𝓝 (upper ((archiveLevelAt 0 t - total t) / t 3))) at hUpper
  rw [← archiveDensityAt_zero]
  exact ((tendsto_const_nhds.sub hUpper).const_mul (4 : ℝ)).div_const _

theorem archiveBuffered_integral_tendsto {n : ℕ} (hn : n ≤ 1500) :
    Tendsto (fun k => ∫ t in rowSupport (originalFourthWireRows.take n),
      archiveDensityAt (bufferSeq k) t) atTop
      (𝓝 (∫ t in rowSupport (originalFourthWireRows.take n), archiveDensity t)) := by
  apply MeasureTheory.tendsto_integral_of_dominated_convergence archiveDensity
  · intro k
    exact archiveDensityAt_aestronglyMeasurable hn _
  · exact archiveDensity_integrableOn_prefix hn
  · intro k
    filter_upwards [ae_restrict_mem (measurable_rowSupport (originalFourthWireRows.take n))] with t ht
    obtain ⟨r, hg, hb⟩ := physical_prefix_member hn ht
    rw [Real.norm_eq_abs, abs_of_nonneg (archiveDensityAt_nonneg _ r hg hb)]
    simpa only [archiveDensityAt_zero] using archiveDensityAt_antitone r hg hb (bufferSeq_pos k).le
  · filter_upwards [ae_restrict_mem (measurable_rowSupport (originalFourthWireRows.take n))] with t ht
    obtain ⟨r, hg, hb⟩ := physical_prefix_member hn ht
    exact densityAt_bufferSeq_tendsto r hg hb

theorem exists_buffered_prefix_floor_gain {n : ℕ} (hn : n ≤ 1500) (η : ℝ) (hη : 0 < η) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 ≤ e → e < e₀ →
      ((((originalFourthWireRows.take n).map
        (fun r => rowUnits stored (toCommonRow r))).sum : ℤ) : ℝ) / 2^80 - η <
        ∫ t in rowSupport (originalFourthWireRows.take n), archiveDensityAt e t := by
  let C : ℝ := ((((originalFourthWireRows.take n).map
    (fun r => rowUnits stored (toCommonRow r))).sum : ℤ) : ℝ) / 2^80
  have hC : C - η < ∫ t in rowSupport (originalFourthWireRows.take n), archiveDensity t :=
    (sub_lt_self _ hη).trans_le (prefix_floor_sum_le_archiveIntegral hn)
  obtain ⟨k, hk⟩ := ((archiveBuffered_integral_tendsto hn).eventually (lt_mem_nhds hC)).exists
  refine ⟨bufferSeq k, bufferSeq_pos k, fun e he hsmall => hk.trans_le ?_⟩
  apply setIntegral_mono_on (archiveDensityAt_integrableOn_prefix hn (bufferSeq_pos k).le)
    (archiveDensityAt_integrableOn_prefix hn he) (measurable_rowSupport _)
  intro t ht
  obtain ⟨r, hg, hb⟩ := physical_prefix_member hn ht
  exact archiveDensityAt_antitone r hg hb hsmall.le

theorem exists_first512_buffered_archive_gain (η : ℝ) (hη : 0 < η) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 ≤ e → e < e₀ →
      (1035156399045628570 : ℝ) / 2^80 - η <
        ∫ t in rowSupport (originalFourthWireRows.take 512), archiveDensityAt e t := by
  have hn : 512 ≤ (1500 : ℕ) := by decide
  have h := exists_buffered_prefix_floor_gain hn η hη
  rw [← P1OriginalFourthRowQ80PrefixLeaves.checked_prefix_units_eq hn,
    P1OriginalFourthQ80PrefixBlocks.original_first512_units] at h
  exact h

end
end ImbalancedChen.P1OriginalFourthBufferedArchiveIntegral
