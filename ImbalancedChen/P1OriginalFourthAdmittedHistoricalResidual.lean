import ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh

/-!
The common admissible-row margin also stays away from the Suzuki endpoint 1.
On the same archived physical trims the actual producer never exceeds
residual 5, including every row eligible for the selected tuple.
-/
namespace ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh

noncomputable section
open Set HistoricalThirdCoarse VariableEnvelope
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalVariableFourthContinuation (producerProfile4 producerProfile4_seed_le
  producerEligible profile4 finiteMax_le)
open P1OriginalFifthGrid400RefinedFullBoxCover (refinedMesh)

theorem actual_archive_residual_bounds (e : ℝ) (he : 0 ≤ e) (seed : ℝ)
    (r : ProducerRow) (hr : originalAdmission4 r) (t : Point) (ht : t ∈ r.box)
    (hSeed : seed ≤ oldCap t) (hClose : oldCube.eval t + cubeMargin / 2 ≤ seed) :
    (∀ i, (3 / 200 : ℝ) ≤ t i) ∧
      1 + cubeMargin / 2 ≤ (seed - total t) / t 3 ∧
      (seed - total t) / t 3 ≤
        (producerProfile4 e originalRows4 originalAdmission4 seed t - total t) / t 3 ∧
      (producerProfile4 e originalRows4 originalAdmission4 seed t - total t) / t 3 ≤ 5 := by
  have hg := originalAdmission4_geometry _ hr
  have ho := r.ordered hg t ht
  have h3 : 0 < t 3 := ho.2.1
  have hc3 : (3 / 200 : ℝ) ≤ t 3 := by
    apply le_trans _ (ht.1 3)
    have hcast : ((3 / 200 : ℚ) : ℝ) ≤ (r.lower 3 : ℝ) :=
      (Rat.cast_le (K := ℝ)).mpr hg.2.2.2.2.1
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hcast
  have hc2 := hc3.trans ho.2.2
  have hc1 := hc2.trans ho.1.2.1
  have hc0 := hc1.trans ho.1.2.2.1
  have htupper : t 3 ≤ 1 :=
    ho.2.2.trans (ho.1.2.1.trans (ho.1.2.2.1.trans
      (ho.1.2.2.2.trans (by norm_num [mu]))))
  have hslack : cubeMargin / 2 * t 3 ≤ cubeMargin / 2 :=
    mul_le_of_le_one_right (by norm_num [cubeMargin]) htupper
  have hLower : 1 + cubeMargin / 2 ≤ (seed - total t) / t 3 := by
    apply (le_div_iff₀ h3).mpr
    rw [oldCube_eval] at hClose
    rw [total, Fin.sum_univ_four]
    nlinarith [ho.2.2]
  have hUpper : producerProfile4 e originalRows4 originalAdmission4 seed t ≤
      total t + 5 * t 3 := by
    unfold producerProfile4 profile4
    apply finiteMax_le
    · have hOld := r.residual_range hg t ht
      have h := (div_lt_iff₀ h3).mp (hOld.2.1.trans hOld.2.2)
      linarith
    · intro row _ helig
      have h := (div_lt_iff₀ h3).mp
        (row.residual_range (originalAdmission4_geometry _ helig.1) t helig.2).2.2
      unfold ProducerRow.bufferedCandidate
      linarith
  refine ⟨?_, hLower, ?_, (div_le_iff₀ h3).mpr (by linarith)⟩
  · intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
  · have h := producerProfile4_seed_le e originalRows4 originalAdmission4 seed t
    exact div_le_div_of_nonneg_right (sub_le_sub_right h (total t)) h3.le

theorem exists_first1500_actual_refined_residual_bounds (δ : ℝ) (hδ : 0 < δ)
    (e : ℝ) (he : 0 < e) (he0 : e < commonE0 δ)
    (chi : ℝ) (hchi : 0 < chi) (hchie : chi ≤ e / 20) (mMin qMin : ℕ) :
    ∃ q₀ : ℕ, qMin ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      mMin ≤ refinedMesh q ∧ ∀ raw ∈ originalFourthWireRows.take 1500, ∀ t : Point,
      t ∈ trimmedBox raw.toProducerRow δ →
      let seed := exponent e chi (refinedMesh q) (prefix3 t)
      (∀ i, (3 / 200 : ℝ) ≤ t i) ∧ seed ≤ oldCap t ∧
        1 + cubeMargin / 2 ≤ (seed - total t) / t 3 ∧
        (seed - total t) / t 3 ≤
          (producerProfile4 e originalRows4 originalAdmission4 seed t - total t) / t 3 ∧
        (producerProfile4 e originalRows4 originalAdmission4 seed t - total t) / t 3 ≤ 5 := by
  obtain ⟨q₀, hqmin, hq⟩ := exists_first1500_actual_refined_mesh δ hδ e he he0 chi hchi hchie mMin qMin
  refine ⟨q₀, hqmin, fun q hq₀ => ⟨(hq q hq₀).1, ?_⟩⟩
  intro raw hraw t ht
  obtain ⟨_, _, _, _, _, hNear, hSeed, _⟩ := (hq q hq₀).2 raw hraw t ht
  have ha := P1OriginalFourthManifestDirectGeometry.firstManifest_prefix_admitted.2 raw hraw
  have hb := trimmedBox_subset _ hδ.le ht
  have hCube := archived_cube_margin _ ha t hb
  have hSmall := (commonE0_bounds he0).2.1
  have hClose : oldCube.eval t + cubeMargin / 2 ≤ exponent e chi (refinedMesh q) (prefix3 t) := by
    linarith
  obtain ⟨hc, hlo, horder, hhi⟩ := actual_archive_residual_bounds e he.le _ _ ha t hb hSeed hClose
  exact ⟨hc, hSeed, hlo, horder, hhi⟩

end
end ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh
