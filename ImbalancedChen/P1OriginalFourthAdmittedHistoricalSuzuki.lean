import ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh
import ImbalancedChen.P1OriginalFourthArchiveSuzuki

/-!
The real-valued historical exponent is a finite measurable lookup. On
the checked physical trims, its range and cube gate give the hypotheses
of the existing archive Suzuki comparison.
-/
namespace ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh

noncomputable section
open Set MeasureTheory HistoricalThirdCoarse
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthBufferedArchiveIntegral (archiveDensityAt)
open P1OriginalFourthArchiveSuzuki (archiveSuzukiKernel archiveDensityAt_le_legalSuzukiSeed)
open P1OriginalFifthGrid400RefinedFullBoxCover (refinedMesh)

theorem measurable_historical_exponent (e chi : ℝ) (m : ℕ) :
    Measurable (exponent e chi m) := by
  unfold exponent historicalPrefixLookup
  simp only [Rat.cast_add, Rat.cast_sum]
  apply Measurable.sub _ measurable_const
  apply measurable_const.add
  apply Finset.measurable_sum
  intro j _hj
  let C := logPrimeMeshCell ((0 : ℚ) : ℝ) ((19 / 96 : ℚ) : ℝ) m j
  have hC : MeasurableSet C := measurableSet_logPrimeMeshCell _ _ _ _
  change Measurable (fun t => ((if t ∈ C then gamma e (box m j) - (299 / 500 : ℚ) else 0 : ℚ) : ℝ))
  have h (t : Fin 3 → ℝ) :
      ((if t ∈ C then gamma e (box m j) - (299 / 500 : ℚ) else 0 : ℚ) : ℝ) =
      if t ∈ C then ((gamma e (box m j) - (299 / 500 : ℚ) : ℚ) : ℝ) else 0 := by
    by_cases ht : t ∈ C <;> simp [ht]
  simp only [h]
  exact measurable_const.piecewise hC measurable_const

theorem measurable_historical_seed (e chi : ℝ) (m : ℕ) :
    Measurable (fun t : Point => exponent e chi m (prefix3 t)) := by
  apply (measurable_historical_exponent e chi m).comp
  apply measurable_pi_lambda
  intro i
  exact measurable_pi_apply i.castSucc

/-- The actual first 1500 rows use the inherited historical lookup in the
Suzuki kernel at every cofinal mesh size on each positive physical trim. -/
theorem exists_first1500_actual_refined_suzuki_comparison (δ : ℝ) (hδ : 0 < δ)
    (e : ℝ) (he : 0 < e) (he0 : e < commonE0 δ)
    (chi : ℝ) (hchi : 0 < chi) (hchie : chi ≤ e / 20) (mMin qMin : ℕ) :
    ∃ q₀ : ℕ, qMin ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      mMin ≤ refinedMesh q ∧ ∀ raw ∈ originalFourthWireRows.take 1500, ∀ t : Point,
      t ∈ trimmedBox raw.toProducerRow δ →
      archiveDensityAt e t ≤ archiveSuzukiKernel e
        (exponent e chi (refinedMesh q) (prefix3 t)) t := by
  obtain ⟨q₀, hqmin, hq⟩ := exists_first1500_actual_refined_mesh δ hδ e he he0 chi hchi hchie mMin qMin
  refine ⟨q₀, hqmin, fun q hq₀ => ⟨(hq q hq₀).1, ?_⟩⟩
  intro raw hraw t ht
  obtain ⟨_, _, _, _, _, _, hSeed, hLegal⟩ := (hq q hq₀).2 raw hraw t ht
  have ha := P1OriginalFourthManifestDirectGeometry.firstManifest_prefix_admitted.2 raw hraw
  have ho := raw.toProducerRow.ordered (originalAdmission4_geometry _ ha) t
    (trimmedBox_subset _ hδ.le ht)
  have h3 := ho.2.1
  have h2 := h3.trans_le ho.2.2
  have h1 := h2.trans_le ho.1.2.1
  have h0 := h1.trans_le ho.1.2.2.1
  apply archiveDensityAt_le_legalSuzukiSeed _ _ _ _ hSeed hLegal
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end
end ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh
