import ImbalancedChen.P1OriginalFourthArchiveMeasurable
import ImbalancedChen.P1OriginalFourthQ80Prefix256Blocks

/-!
On any already admitted original row the entire archive maximum stays in
the legal residual interval (1,5]. This gives an integrable majorant and
allows the previously checked prefix floor sum to be compared with the
integral of the actual unbuffered archive kernel on that physical support.
-/
namespace ImbalancedChen.P1OriginalFourthArchiveIntegral

noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthPackedTable (FourthWireRow)
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthGuillotineBlocks (box)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow)
open P1OriginalFourthPrefixPhysicalGain
open P1OriginalFourthArchiveMeasurable
open P1OriginalFourthN8193 (stored)
open P1OriginalFourthRowQ80Integral (rowUnits)
open P1OriginalVariableFourthContinuation
  (producerEligible producerProfile4 producerProfile4_seed_le profile4 finiteMax_le)
open OriginalU2CoupledRecurrenceSourceOnly (upper upper_antitone_gt_one)
open P1OriginalFourthFourSubintervals (upper_differentiable)

private def oldResidual (t : Point) : ℝ := (oldCap t - total t) / t 3

private def archiveResidual (t : Point) : ℝ :=
  (producerProfile4 0 originalRows4 originalAdmission4 (oldCap t) t - total t) / t 3

private def physicalDenominator (t : Point) : ℝ := t 0 * t 1 * t 2 * (t 3)^2

private def archiveMajorant (t : Point) : ℝ :=
  4 * (upper (oldResidual t) - upper 5) / physicalDenominator t

private theorem denom_pos (r : ProducerRow) (hg : r.Geometry) {t : Point} (ht : t ∈ r.box) :
    0 < physicalDenominator t := by
  have ho := r.ordered hg t ht
  have h3 := ho.2.1
  have h2 := h3.trans_le ho.2.2
  have h1 := h2.trans_le ho.1.2.1
  have h0 := h1.trans_le ho.1.2.2.1
  unfold physicalDenominator
  positivity

private theorem residual_bounds (r : ProducerRow) (hg : r.Geometry) {t : Point}
    (ht : t ∈ r.box) :
    1 < oldResidual t ∧ oldResidual t ≤ archiveResidual t ∧ archiveResidual t ≤ 5 := by
  have h3 := (r.ordered hg t ht).2.1
  have hr := r.residual_range hg t ht
  have hseed := producerProfile4_seed_le 0 originalRows4 originalAdmission4 (oldCap t) t
  refine ⟨hr.1, div_le_div_of_nonneg_right (sub_le_sub_right hseed (total t)) h3.le, ?_⟩
  unfold archiveResidual
  apply (div_le_iff₀ h3).mpr
  have hcap : producerProfile4 0 originalRows4 originalAdmission4 (oldCap t) t ≤
      total t + 5 * t 3 := by
    unfold producerProfile4 profile4
    apply finiteMax_le
    · have h := (div_lt_iff₀ h3).mp (hr.2.1.trans hr.2.2)
      linarith
    · intro row _ helig
      have h := (div_lt_iff₀ h3).mp
        (row.residual_range (originalAdmission4_geometry _ helig.1) t helig.2).2.2
      simp only [ProducerRow.bufferedCandidate, mul_zero, sub_zero]
      linarith
  linarith

private theorem majorant_continuousOn (r : ProducerRow) (hg : r.Geometry) :
    ContinuousOn archiveMajorant r.box := by
  intro t ht
  have h3 := (r.ordered hg t ht).2.1
  have htotal : Continuous total := by
    unfold total
    fun_prop
  have hRatio : ContinuousAt oldResidual t :=
    (P1OriginalFourthRowGap.old_continuous.sub htotal).continuousAt.div
      (continuous_apply (3 : Fin 4)).continuousAt h3.ne'
  have hOld : ContinuousAt (fun u => upper (oldResidual u)) t :=
    ContinuousAt.comp' (f := oldResidual) (g := upper) (x := t)
      (upper_differentiable (r.residual_range hg t ht).1).continuousAt hRatio
  have hden : Continuous physicalDenominator := by
    unfold physicalDenominator
    fun_prop
  have hnum : ContinuousAt (fun u => 4 * (upper (oldResidual u) - upper 5)) t :=
    continuousAt_const.mul (hOld.sub continuousAt_const)
  exact (hnum.div hden.continuousAt (denom_pos r hg ht).ne').continuousWithinAt

private theorem norm_archiveDensity_le_majorant (r : ProducerRow) (hg : r.Geometry) {t : Point}
    (ht : t ∈ r.box) :
    ‖archiveDensity t‖ ≤ archiveMajorant t := by
  obtain ⟨hold, horder, hhi⟩ := residual_bounds r hg ht
  have hnew := hold.trans_le horder
  have hmax := upper_antitone_gt_one hold hnew horder
  have hmin := upper_antitone_gt_one hnew (by norm_num : (1 : ℝ) < 5) hhi
  have hden := (denom_pos r hg ht).le
  change ‖4 * (upper (oldResidual t) - upper (archiveResidual t)) / physicalDenominator t‖ ≤
    4 * (upper (oldResidual t) - upper 5) / physicalDenominator t
  rw [Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hmax)) hden)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hmin _) (by norm_num)) hden

private theorem archiveDensity_integrableOn_box {n : ℕ} (hn : n ≤ 1500)
    (r : FourthWireRow) (hr : r ∈ originalFourthWireRows.take n) :
    IntegrableOn archiveDensity (box r) := by
  have ha := P1OriginalFourthManifestDirectGeometry.firstManifest_prefix_admitted.2 r
    ((List.take_sublist_take_left hn).subset hr)
  have hg := originalAdmission4_geometry _ ha
  have hb : box r ⊆ r.toProducerRow.box := by
    intro t ht
    change t ∈ P1OriginalFourthRowGap.box (toCommonRow r) at ht
    exact P1OriginalFourthRowGap.box_subset (toCommonRow r) ht
  have hMaj : IntegrableOn archiveMajorant (box r) :=
    ((majorant_continuousOn r.toProducerRow hg).integrableOn_compact isCompact_Icc).mono_set hb
  have hsubset : box r ⊆ rowSupport (originalFourthWireRows.take n) := by
    intro t ht
    exact (mem_rowSupport _ _).mpr ⟨r, hr, ht⟩
  have hm := (archiveDensity_aestronglyMeasurable_on_prefix hn).mono_measure
    (Measure.restrict_mono hsubset le_rfl)
  change Integrable archiveDensity (volume.restrict (box r))
  refine Integrable.mono' hMaj hm ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (box r) from
    measurableSet_logPrimeBox _ _)] with t ht
  exact norm_archiveDensity_le_majorant r.toProducerRow hg (hb ht)

theorem archiveDensity_integrableOn_prefix {n : ℕ} (hn : n ≤ 1500) :
    IntegrableOn archiveDensity (rowSupport (originalFourthWireRows.take n)) := by
  suffices aux : ∀ xs : List FourthWireRow,
      (∀ r ∈ xs, IntegrableOn archiveDensity (box r)) →
      IntegrableOn archiveDensity (rowSupport xs) from
    aux _ (fun r hr => archiveDensity_integrableOn_box hn r hr)
  intro xs
  induction xs with
  | nil => intro _; exact integrableOn_empty
  | cons r xs ih =>
    intro h
    exact (h _ List.mem_cons_self).union (ih (fun q hq => h q (List.mem_cons_of_mem r hq)))

private theorem rowDensitySum_zero_outside (xs : List FourthWireRow) {t : Point}
    (ht : t ∉ rowSupport xs) : rowDensitySum xs t = 0 := by
  induction xs with
  | nil => simp [rowDensitySum]
  | cons r xs ih =>
    have h₁ : t ∉ box r := fun h => ht (Or.inl h)
    have h₂ : t ∉ rowSupport xs := fun h => ht (Or.inr h)
    change rowIndicator r t + rowDensitySum xs t = 0
    rw [rowIndicator, indicator_of_notMem h₁, ih h₂, zero_add]

theorem prefix_floor_sum_le_archiveIntegral {n : ℕ} (hn : n ≤ 1500) :
    ((((originalFourthWireRows.take n).map
      (fun r => rowUnits stored (toCommonRow r))).sum : ℤ) : ℝ) / 2^80 ≤
      ∫ t in rowSupport (originalFourthWireRows.take n), archiveDensity t := by
  let xs := originalFourthWireRows.take n
  have hs := measurable_rowSupport xs
  have hrestrict : (rowSupport xs).indicator (rowDensitySum xs) = rowDensitySum xs := by
    funext t
    by_cases ht : t ∈ rowSupport xs
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht, rowDensitySum_zero_outside xs ht]
  have hsum := rowDensitySum_integrable xs (fun _ hr => P1OriginalFourthPrefixRowGain.checked_prefix_row hn hr)
  calc
    _ ≤ ∫ t, rowDensitySum xs t := prefix_floor_sum_le_integrated_density hn
    _ = ∫ t in rowSupport xs, rowDensitySum xs t := by
      rw [← integral_indicator hs, hrestrict]
    _ ≤ _ := setIntegral_mono_on hsum.integrableOn (archiveDensity_integrableOn_prefix hn) hs
      (fun t ht => prefix1500_rowDensitySum_le_archiveDensity hn ((mem_rowSupport xs t).mp ht))

theorem original_first256_gain_le_archiveIntegral :
    (504281927483052556 : ℝ) / 2^80 ≤
      ∫ t in rowSupport (originalFourthWireRows.take 256), archiveDensity t := by
  have hn : 256 ≤ (1500 : ℕ) := by decide
  have h := prefix_floor_sum_le_archiveIntegral hn
  rw [← P1OriginalFourthRowQ80PrefixLeaves.checked_prefix_units_eq hn,
    P1OriginalFourthQ80PrefixBlocks.original_first256_units] at h
  exact h

end
end ImbalancedChen.P1OriginalFourthArchiveIntegral
