import ImbalancedChen.P1OriginalFourthAdmittedHistoricalResidual
import ImbalancedChen.P1OriginalFourthAdmittedHistoricalSuzuki
import ImbalancedChen.P1OriginalFourthAdmittedArchiveTrim

/-!
The actual cofinal historical Gamma seed consumes the original first
1500-row Q80 lower bound on a fixed trim of the physical archived support.
The same support is used in the pointwise comparison and its integral.
-/
namespace ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh

noncomputable section
open Set MeasureTheory HistoricalThirdCoarse VariableEnvelope
open scoped Classical
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthArchiveMeasurable (measurable_producerProfile4)
open P1OriginalFourthArchiveSeed (archiveSeedDensity)
open P1OriginalFourthArchiveSuzuki (archiveSuzukiKernel archiveSuzukiKernel_eq_archiveSeedDensity
  archiveDensityAt_le_legalSuzukiSeed)
open P1OriginalFourthBufferedArchiveIntegral (archiveDensityAt archiveDensityAt_integrableOn_prefix)
open P1OriginalFourthFourSubintervals (upper_differentiable)
open P1OriginalVariableFourthContinuation (producerProfile4)
open P1OriginalFifthGrid400RefinedFullBoxCover (refinedMesh)
open OriginalU2CoupledRecurrenceSourceOnly (upper upper_antitone_gt_one)

private def residual (seed : Point → ℝ) (t : Point) : ℝ :=
  (seed t - total t) / t 3

private def denominator (t : Point) : ℝ :=
  t 0 * t 1 * t 2 * (t 3)^2

private def legalUpper : ℝ → ℝ :=
  (Ioi (1 : ℝ)).piecewise upper (fun _ => 0)

private theorem measurable_legalUpper : Measurable legalUpper := by
  have h : ContinuousOn upper (Ioi (1 : ℝ)) := by
    intro t ht
    exact (upper_differentiable ht).continuousAt.continuousWithinAt
  exact h.measurable_piecewise continuous_const.continuousOn measurableSet_Ioi

private theorem measurable_residual {seed : Point → ℝ} (hseed : Measurable seed) :
    Measurable (residual seed) := by
  have hTotal : Measurable total := by
    unfold total
    fun_prop
  exact (hseed.sub hTotal).div (measurable_pi_apply 3)

private theorem coordinate_pos (t : Point) (ht : ∀ i, (3 / 200 : ℝ) ≤ t i) :
    ∀ i, 0 < t i :=
  fun i => (by norm_num : (0 : ℝ) < 3 / 200).trans_le (ht i)

private theorem denominator_lower (t : Point) (ht : ∀ i, (3 / 200 : ℝ) ≤ t i) :
    (3 / 200 : ℝ)^5 ≤ denominator t := by
  let c : ℝ := 3 / 200
  have hc : 0 ≤ c := by norm_num [c]
  have hp := coordinate_pos t ht
  have h01 := mul_le_mul (ht 0) (ht 1) hc (hp 0).le
  have h012 := mul_le_mul h01 (ht 2) hc (mul_nonneg (hp 0).le (hp 1).le)
  have h3 : c^2 ≤ (t 3)^2 := pow_le_pow_left₀ hc (ht 3) 2
  calc
    c^5 = c * c * c * (c^2) := by ring
    _ ≤ denominator t := mul_le_mul h012 h3 (sq_nonneg _)
      (mul_nonneg (mul_nonneg (hp 0).le (hp 1).le) (hp 2).le)

/-- Uniform boundedness on exactly the genuine physical support where the
historical floor and original row upper residual have been certified. -/
private theorem integrableOn_archiveSuzukiKernel_of_bounds
    (e : ℝ) (seed : Point → ℝ) (hs : Measurable seed) {S : Set Point}
    (hS : MeasurableSet S) (hV : volume S ≠ ⊤)
    (hBound : ∀ t ∈ S, (∀ i, (3 / 200 : ℝ) ≤ t i) ∧
      1 + cubeMargin / 2 ≤ residual seed t ∧
      residual seed t ≤ residual (fun u => producerProfile4 e originalRows4 originalAdmission4 (seed u) u) t ∧
      residual (fun u => producerProfile4 e originalRows4 originalAdmission4 (seed u) u) t ≤ 5) :
    IntegrableOn (fun t => archiveSuzukiKernel e (seed t) t) S := by
  let level : Point → ℝ := fun t =>
    producerProfile4 e originalRows4 originalAdmission4 (seed t) t
  let margin : ℝ := 1 + cubeMargin / 2
  let C : ℝ := 4 * (upper margin - upper 5) / (3 / 200 : ℝ)^5
  have hMargin : 1 < margin := by norm_num [margin, cubeMargin]
  have h5 : (1 : ℝ) < 5 := by norm_num
  have hlevel : Measurable level := measurable_producerProfile4 e _ _ hs
  have hDen : Measurable denominator := by
    unfold denominator
    fun_prop
  have hMs := measurable_legalUpper.comp (measurable_residual hs)
  have hMl := measurable_legalUpper.comp (measurable_residual hlevel)
  have hM : Measurable (fun t => 4 * (legalUpper (residual seed t) -
      legalUpper (residual level t)) / denominator t) :=
    (measurable_const.mul (hMs.sub hMl)).div hDen
  have hMeas : AEStronglyMeasurable (fun t => archiveSuzukiKernel e (seed t) t)
      (volume.restrict S) := by
    apply hM.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem hS] with t ht
    obtain ⟨htc, hm, horder, _⟩ := hBound t ht
    have ha := hMargin.trans_le hm
    have hb := ha.trans_le horder
    rw [archiveSuzukiKernel_eq_archiveSeedDensity e (seed t) t (coordinate_pos t htc)]
    have ha' : legalUpper (residual seed t) = upper (residual seed t) := by
      unfold legalUpper Set.piecewise
      exact if_pos ha
    have hb' : legalUpper (residual level t) = upper (residual level t) := by
      unfold legalUpper Set.piecewise
      exact if_pos hb
    rw [ha', hb']
    rfl
  have hC : IntegrableOn (fun _ : Point => C) S := integrableOn_const hV
  refine Integrable.mono' hC hMeas ?_
  filter_upwards [ae_restrict_mem hS] with t ht
  obtain ⟨htc, hm, horder, htop⟩ := hBound t ht
  have hLower := hMargin.trans_le hm
  have hUpper := hLower.trans_le horder
  have hD := denominator_lower t htc
  have hd0 : (0 : ℝ) < (3 / 200)^5 := by norm_num
  have hSub := sub_nonneg.mpr (upper_antitone_gt_one hLower hUpper horder)
  have hGap := sub_le_sub (upper_antitone_gt_one hMargin hLower hm)
    (upper_antitone_gt_one hUpper h5 htop)
  rw [archiveSuzukiKernel_eq_archiveSeedDensity e (seed t) t (coordinate_pos t htc)]
  change ‖4 * (upper (residual seed t) - upper (residual level t)) / denominator t‖ ≤ C
  have hnonneg : 0 ≤ (4 : ℝ) * (upper (residual seed t) - upper (residual level t)) :=
    mul_nonneg (by norm_num) hSub
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnonneg (hd0.le.trans hD))]
  calc
    _ ≤ (4 * (upper (residual seed t) - upper (residual level t))) / (3 / 200 : ℝ)^5 :=
      div_le_div_of_nonneg_left hnonneg hd0 hD
    _ ≤ C := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGap (by norm_num)) hd0.le

private theorem first1500_trim_finite {δ : ℝ} (hδ : 0 < δ) :
    volume (supportTrim δ (originalFourthWireRows.take 1500)) ≠ ⊤ := by
  let K : Set Point := Icc 0 1
  apply ne_of_lt
  refine (measure_mono (show supportTrim δ (originalFourthWireRows.take 1500) ⊆ K from ?_)).trans_lt
    isCompact_Icc.measure_lt_top
  intro t ht
  obtain ⟨raw, hraw, htrim⟩ := (mem_supportTrim _ _ _).mp ht
  have ha := P1OriginalFourthManifestDirectGeometry.firstManifest_prefix_admitted.2 raw hraw
  have hb := trimmedBox_subset _ hδ.le htrim
  have h := raw.toProducerRow.ordered (originalAdmission4_geometry _ ha) t hb
  have h0n := h.2.1.le.trans (h.2.2.trans (h.1.2.1.trans h.1.2.2.1))
  have h1n := h.2.1.le.trans (h.2.2.trans h.1.2.1)
  have h2n := h.2.1.le.trans h.2.2
  have h0top := h.1.2.2.2.trans (by norm_num [mu] : mu ≤ (1 : ℝ))
  have h1top := h.1.2.2.1.trans h0top
  have h2top := h.1.2.1.trans h1top
  have h3top := h.2.2.trans h2top
  change (∀ i, 0 ≤ t i) ∧ (∀ i, t i ≤ 1)
  constructor
  · intro i
    fin_cases i
    · exact h0n
    · exact h1n
    · exact h2n
    · exact h.2.1.le
  · intro i
    fin_cases i
    · exact h0top
    · exact h1top
    · exact h2top
    · exact h3top

/-- The original archived coefficient supplies this actual cofinal
historical-Suzuki integral on the fixed positive trim selected before
the buffer, historical mesh, and even target. -/
theorem exists_first1500_actual_historical_suzuki_gain (η : ℝ) (hη : 0 < η) :
    ∃ δ e₀ : ℝ, 0 < δ ∧ 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < e₀ →
      ∀ chi : ℝ, 0 < chi → chi ≤ e / 20 →
      ∀ mMin qMin : ℕ, ∃ q₀ : ℕ, qMin ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
        mMin ≤ refinedMesh q ∧
        (3342323542555344579 : ℝ) / 2^80 - η <
          ∫ t in supportTrim δ (originalFourthWireRows.take 1500),
            archiveSuzukiKernel e (exponent e chi (refinedMesh q) (prefix3 t)) t := by
  obtain ⟨δ, e₁, hδ, he₁, htrim⟩ := exists_first1500_trimmed_archive_gain η hη
  refine ⟨δ, min e₁ (commonE0 δ), hδ, lt_min he₁ (commonE0_pos hδ), ?_⟩
  intro e he heMin chi hchi hchie mMin qMin
  have he' : e < e₁ := heMin.trans_le (min_le_left _ _)
  have heMesh : e < commonE0 δ := heMin.trans_le (min_le_right _ _)
  obtain ⟨q₀, hqMin, hq⟩ := exists_first1500_actual_refined_residual_bounds
    δ hδ e he heMesh chi hchi hchie mMin qMin
  refine ⟨q₀, hqMin, fun q hq' => ⟨(hq q hq').1, (htrim e he.le he').trans_le ?_⟩⟩
  let S := supportTrim δ (originalFourthWireRows.take 1500)
  let seed : Point → ℝ := fun t => exponent e chi (refinedMesh q) (prefix3 t)
  let level : Point → ℝ := fun t =>
    producerProfile4 e originalRows4 originalAdmission4 (seed t) t
  have hBound (t : Point) (ht : t ∈ S) :
      (∀ i, (3 / 200 : ℝ) ≤ t i) ∧ seed t ≤ oldCap t ∧
      1 + cubeMargin / 2 ≤ residual seed t ∧
      residual seed t ≤ residual level t ∧ residual level t ≤ 5 := by
    obtain ⟨raw, hraw, hb⟩ := (mem_supportTrim _ _ _).mp ht
    exact (hq q hq').2 raw hraw t hb
  have hmeas : MeasurableSet S := measurableSet_supportTrim _ _
  have hint := integrableOn_archiveSuzukiKernel_of_bounds e seed
    (measurable_historical_seed e chi (refinedMesh q)) hmeas (first1500_trim_finite hδ)
    (fun t ht => ⟨(hBound t ht).1, (hBound t ht).2.2⟩)
  have hArchive := (archiveDensityAt_integrableOn_prefix (le_refl (1500 : ℕ)) he.le).mono_set
    (supportTrim_subset (originalFourthWireRows.take 1500) hδ)
  apply setIntegral_mono_on hArchive hint hmeas
  intro t ht
  obtain ⟨hc, hs, hres, _, _⟩ := hBound t ht
  apply archiveDensityAt_le_legalSuzukiSeed e (seed t) t (coordinate_pos t hc) hs
  exact (by norm_num [cubeMargin] : (1 : ℝ) < 1 + cubeMargin / 2).trans_le hres

end
end ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh
