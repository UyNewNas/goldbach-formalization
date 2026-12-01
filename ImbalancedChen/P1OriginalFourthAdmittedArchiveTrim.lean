import ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh
import ImbalancedChen.P1OriginalFourthArchiveSuzuki1500
import ImbalancedChen.AffinePrimeGates

/-!
The physical half-open support of the first 1500 original archive rows
is exhausted, up to the actual coordinate walls, by positive trims.
The original integral lower bound survives a fixed trim chosen before
the small buffer and historical mesh.
-/
namespace ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthPackedTable (FourthWireRow)
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthArchiveMeasurable (rowSupport mem_rowSupport measurable_rowSupport)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow)
open P1OriginalFourthBufferedArchiveIntegral

/-- The same archived occurrences as in the untrimmed physical support. -/
def supportTrim (δ : ℝ) : List FourthWireRow → Set Point
  | [] => ∅
  | raw :: rows => trimmedBox raw.toProducerRow δ ∪ supportTrim δ rows

theorem mem_supportTrim (δ : ℝ) (rows : List FourthWireRow) (t : Point) :
    t ∈ supportTrim δ rows ↔ ∃ raw ∈ rows, t ∈ trimmedBox raw.toProducerRow δ := by
  induction rows with
  | nil => simp [supportTrim]
  | cons raw rows ih =>
    simp [supportTrim, ih, List.mem_cons, or_and_right, exists_or]

theorem measurableSet_supportTrim (δ : ℝ) (rows : List FourthWireRow) :
    MeasurableSet (supportTrim δ rows) := by
  induction rows with
  | nil => exact MeasurableSet.empty
  | cons raw rows ih =>
    change MeasurableSet (trimmedBox raw.toProducerRow δ ∪ supportTrim δ rows)
    apply MeasurableSet.union _ ih
    have heq : trimmedBox raw.toProducerRow δ =
        Icc (fun i => (raw.toProducerRow.lower i : ℝ) + δ)
          (fun i => (raw.toProducerRow.upper i : ℝ) - δ) := by
      ext t
      change (∀ i, (raw.toProducerRow.lower i : ℝ) + δ ≤ t i ∧
          t i ≤ (raw.toProducerRow.upper i : ℝ) - δ) ↔
        (∀ i, (raw.toProducerRow.lower i : ℝ) + δ ≤ t i) ∧
          (∀ i, t i ≤ (raw.toProducerRow.upper i : ℝ) - δ)
      exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
    rw [heq]
    exact isClosed_Icc.measurableSet

theorem supportTrim_subset (rows : List FourthWireRow) {δ : ℝ} (hδ : 0 < δ) :
    supportTrim δ rows ⊆ rowSupport rows := by
  intro t ht
  obtain ⟨raw, hraw, htrim⟩ := (mem_supportTrim δ rows t).mp ht
  refine (mem_rowSupport rows t).mpr ⟨raw, hraw, ?_⟩
  change t ∈ P1OriginalFourthRowGap.box (toCommonRow raw)
  apply mem_logPrimeBox.mpr
  intro i
  change (raw.toProducerRow.lower i : ℝ) ≤ t i ∧ t i < (raw.toProducerRow.upper i : ℝ)
  exact ⟨by linarith [(htrim i).1], by linarith [(htrim i).2]⟩

theorem supportTrim_antitone (rows : List FourthWireRow) :
    Antitone (fun δ => supportTrim δ rows) := by
  intro δ δ' h t ht
  obtain ⟨raw, hraw, htrim⟩ := (mem_supportTrim δ' rows t).mp ht
  apply (mem_supportTrim δ rows t).mpr
  exact ⟨raw, hraw, fun i => ⟨by linarith [(htrim i).1], by linarith [(htrim i).2]⟩⟩

private theorem exists_trim_of_strict (r : ProducerRow) (t : Point)
    (ht : ∀ i, (r.lower i : ℝ) < t i ∧ t i < (r.upper i : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ t ∈ trimmedBox r δ := by
  let f : Fin 4 × Bool → ℝ := fun x =>
    if x.2 then (r.upper x.1 : ℝ) - t x.1 else t x.1 - (r.lower x.1 : ℝ)
  let δ : ℝ := Finset.univ.inf' ⟨(0, false), Finset.mem_univ _⟩ f
  have hδ : 0 < δ := by
    apply (Finset.lt_inf'_iff _).mpr
    intro x _
    cases hx : x.2
    · simp [f, hx, (ht x.1).1]
    · simp [f, hx, (ht x.1).2]
  have hL (i : Fin 4) : δ ≤ t i - (r.lower i : ℝ) := by
    simpa [f] using Finset.inf'_le f (Finset.mem_univ (i, false))
  have hU (i : Fin 4) : δ ≤ (r.upper i : ℝ) - t i := by
    simpa [f] using Finset.inf'_le f (Finset.mem_univ (i, true))
  exact ⟨δ, hδ, fun i => ⟨by linarith [hL i], by linarith [hU i]⟩⟩

private theorem ae_row_has_trim (r : ProducerRow) :
    ∀ᵐ t ∂(volume : Measure Point), t ∈ r.box →
      ∃ δ : ℝ, 0 < δ ∧ t ∈ trimmedBox r δ := by
  have hproj (i : Fin 4) : (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ) ≠ 0 := by
    intro h
    have hh := congrArg (fun L : Point →L[ℝ] ℝ => L (fun _ => 1)) h
    norm_num at hh
  have hl := ae_primeAffineGate_no_wall
    (fun i : Fin 4 => (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ))
    (fun i => (r.lower i : ℝ)) hproj
  have hu := ae_primeAffineGate_no_wall
    (fun i : Fin 4 => (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ))
    (fun i => (r.upper i : ℝ)) hproj
  filter_upwards [hl, hu] with t hl hu
  intro ht
  apply exists_trim_of_strict r t
  intro i
  exact ⟨lt_of_le_of_ne (ht.1 i) (Ne.symm (hl i)), lt_of_le_of_ne (ht.2 i) (hu i)⟩

private theorem ae_support_has_trim (rows : List FourthWireRow) :
    ∀ᵐ t ∂(volume : Measure Point), t ∈ rowSupport rows →
      ∃ δ : ℝ, 0 < δ ∧ t ∈ supportTrim δ rows := by
  induction rows with
  | nil => simp [rowSupport]
  | cons raw rows ih =>
    filter_upwards [ae_row_has_trim raw.toProducerRow, ih] with t hr hrows
    rintro (hb | hb)
    · change t ∈ P1OriginalFourthRowGap.box (toCommonRow raw) at hb
      obtain ⟨δ, hδ, ht⟩ := hr (P1OriginalFourthRowGap.box_subset _ hb)
      exact ⟨δ, hδ, Or.inl ht⟩
    · obtain ⟨δ, hδ, ht⟩ := hrows hb
      exact ⟨δ, hδ, Or.inr ht⟩

private def trimSeq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem trimSeq_pos (k : ℕ) : 0 < trimSeq k := by
  unfold trimSeq
  positivity

private theorem tendsto_supportTrim_integral (rows : List FourthWireRow) {f : Point → ℝ}
    (hf : IntegrableOn f (rowSupport rows)) :
    Tendsto (fun k => ∫ t in supportTrim (trimSeq k) rows, f t) atTop
      (𝓝 (∫ t in rowSupport rows, f t)) := by
  let μ := (volume : Measure Point).restrict (rowSupport rows)
  let T : ℕ → Set Point := fun k => supportTrim (trimSeq k) rows
  have hm (k : ℕ) : MeasurableSet (T k) := measurableSet_supportTrim _ _
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun t => ‖f t‖)
    (fun k => (hf.aestronglyMeasurable.indicator (hm k))) hf.norm
    (fun k => ae_of_all _ (fun t => by
      by_cases ht : t ∈ T k
      · simp only [indicator_of_mem ht, le_rfl]
      · simp only [indicator_of_notMem ht, norm_zero, norm_nonneg]))
    (show ∀ᵐ t ∂μ, Tendsto (fun k => (T k).indicator f t) atTop (𝓝 (f t)) from by
      filter_upwards [ae_restrict_of_ae (ae_support_has_trim rows),
        ae_restrict_mem (measurable_rowSupport rows)] with t h ht
      obtain ⟨δ, hδ, htδ⟩ := h ht
      have hseq : Tendsto trimSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      apply tendsto_const_nhds.congr'
      filter_upwards [hseq.eventually (gt_mem_nhds hδ)] with k hk
      exact (indicator_of_mem ((supportTrim_antitone rows hk.le) htδ) f).symm)
  have hEq (k : ℕ) :
      (∫ t, (T k).indicator f t ∂μ) = ∫ t in T k, f t := by
    rw [integral_indicator (hm k)]
    rw [show μ.restrict (T k) = volume.restrict (T k) by
      unfold μ
      rw [Measure.restrict_restrict (hm k), inter_eq_left.mpr (supportTrim_subset rows (trimSeq_pos k))]]
  simpa only [hEq] using h

theorem exists_first1500_trimmed_archive_gain (η : ℝ) (hη : 0 < η) :
    ∃ δ e₀ : ℝ, 0 < δ ∧ 0 < e₀ ∧ ∀ e : ℝ, 0 ≤ e → e < e₀ →
      (3342323542555344579 : ℝ) / 2^80 - η <
        ∫ t in supportTrim δ (originalFourthWireRows.take 1500), archiveDensityAt e t := by
  let rows := originalFourthWireRows.take 1500
  have hn : 1500 ≤ (1500 : ℕ) := le_rfl
  have h := exists_buffered_prefix_floor_gain hn η hη
  rw [← P1OriginalFourthRowQ80PrefixLeaves.checked_prefix_units_eq hn,
    P1OriginalFourthQ80PrefixBlocks.original_first1500_units] at h
  obtain ⟨e₁, he₁, hfull⟩ := h
  let e₀ := e₁ / 2
  have he₀ : 0 < e₀ := half_pos he₁
  have hfull₀ := hfull e₀ he₀.le (by dsimp [e₀]; linarith)
  have hlim := tendsto_supportTrim_integral rows (archiveDensityAt_integrableOn_prefix hn he₀.le)
  obtain ⟨k, hk⟩ := (hlim.eventually (lt_mem_nhds hfull₀)).exists
  have hδ := trimSeq_pos k
  have hsub := supportTrim_subset rows hδ
  refine ⟨trimSeq k, e₀, hδ, he₀, fun e he he' => hk.trans_le ?_⟩
  apply setIntegral_mono_on ((archiveDensityAt_integrableOn_prefix hn he₀.le).mono_set hsub)
    ((archiveDensityAt_integrableOn_prefix hn he).mono_set hsub) (measurableSet_supportTrim _ _)
  intro t ht
  obtain ⟨raw, hraw, htrim⟩ := (mem_supportTrim _ _ _).mp ht
  have ha := P1OriginalFourthManifestDirectGeometry.firstManifest_prefix_admitted.2 raw hraw
  exact archiveDensityAt_antitone _ (originalAdmission4_geometry _ ha)
    (trimmedBox_subset _ hδ.le htrim) he'.le

end
end ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh
