import ImbalancedChen.P3BActualSmoothReciprocalLogJets
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Uniform Fourier decay for the actual reciprocal-log chart

Transport the chart to the Euclidean plane used by the Fourier transform.
Its common compact support converts the uniform mixed jets to uniform
integral bounds at each order.
-/

namespace ImbalancedChen.P3BActualSmoothReciprocalFourier

noncomputable section
open scoped BigOperators ContDiff FourierTransform Pointwise
open Set MeasureTheory
open P3BActualSmoothReciprocalLogChart P3BActualSmoothReciprocalLogJets

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private abbrev coord := EuclideanSpace.equiv (Fin 2) ℝ

private def euclideanBox : Set Plane := coord.symm '' centeredBox

private theorem isCompact_euclideanBox : IsCompact euclideanBox :=
  isCompact_centeredBox.image coord.symm.continuous

def euclideanProfile (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ) (z : Plane) : ℂ :=
  (centeredReciprocalLogChart b kappa width N j (coord z) : ℂ)

theorem contDiff_euclideanProfile (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ) :
    ContDiff ℝ ∞ (euclideanProfile b kappa width N j) :=
  Complex.ofRealCLM.contDiff.comp
    ((contDiff_centeredReciprocalLogChart b kappa width N j).comp coord.contDiff)

private theorem tsupport_euclideanProfile_subset
    (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ) :
    tsupport (euclideanProfile b kappa width N j) ⊆ euclideanBox := by
  apply closure_minimal _ isCompact_euclideanBox.isClosed
  intro z hz
  have hp : coord z ∈ Function.support (centeredReciprocalLogChart b kappa width N j) := by
    intro hzero
    exact hz (by simp only [euclideanProfile, hzero, Complex.ofReal_zero])
  exact ⟨coord z, tsupport_centeredReciprocalLogChart_subset_centeredBox b kappa width N j
    (subset_closure hp), coord.symm_apply_apply z⟩

theorem hasCompactSupport_euclideanProfile (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ) :
    HasCompactSupport (euclideanProfile b kappa width N j) :=
  isCompact_euclideanBox.of_isClosed_subset isClosed_closure
    (tsupport_euclideanProfile_subset b kappa width N j)

private theorem exists_euclidean_jet_integral_bound
    (k : ℕ) (b kappa width : ℝ) (hwidth : 0 < width) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (j : Fin 2 → ℕ),
      (∀ i, 2 ≤ Real.log ((2 : ℝ) ^ j i)) →
      (∫ z, ‖iteratedFDeriv ℝ k (euclideanProfile b kappa width N j) z‖) ≤ C := by
  obtain ⟨A, hA, hJet⟩ := exists_centeredReciprocalLogChart_mixed_budget k b kappa width hwidth
  let L := coord.toContinuousLinearMap
  let D := A * ‖L‖^k
  have hD : 0 ≤ D := by positivity
  let mu := (volume : Measure Plane)
  refine ⟨(mu euclideanBox).toReal * D, by positivity, fun N hN j hj => ?_⟩
  have hkn := WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤)
  let f := centeredReciprocalLogChart b kappa width N j
  have hf : ContDiff ℝ ∞ f := contDiff_centeredReciprocalLogChart b kappa width N j
  have hL : ContDiff ℝ ∞ (f ∘ L) := hf.comp L.contDiff
  have hNorm (z : Plane) :
      ‖iteratedFDeriv ℝ k (euclideanProfile b kappa width N j) z‖ ≤ D := by
    change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ (f ∘ L)) z‖ ≤ D
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hL.contDiffAt hkn,
      L.iteratedFDeriv_comp_right hf z hkn]
    calc
      _ ≤ ‖iteratedFDeriv ℝ k f (L z)‖ * ∏ _ : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ D := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, D]
        exact mul_le_mul_of_nonneg_right (hJet N hN j hj (L z)) (pow_nonneg (norm_nonneg _) _)
  have hs := isCompact_euclideanBox.measurableSet
  have hInd : Integrable (euclideanBox.indicator (fun _ => D)) mu :=
    (integrable_indicator_iff hs).mpr
      (integrableOn_const isCompact_euclideanBox.measure_lt_top.ne)
  change (∫ z, ‖iteratedFDeriv ℝ k (euclideanProfile b kappa width N j) z‖ ∂mu) ≤ _
  calc
    _ ≤ ∫ z, euclideanBox.indicator (fun _ => D) z ∂mu :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hInd
        (Filter.Eventually.of_forall fun z => by
          by_cases hz : z ∈ euclideanBox
          · simpa only [Set.indicator_of_mem hz] using hNorm z
          · have hz' : z ∉ tsupport (iteratedFDeriv ℝ k (euclideanProfile b kappa width N j)) :=
              fun h => hz (tsupport_euclideanProfile_subset b kappa width N j
                (tsupport_iteratedFDeriv_subset k h))
            simp only [Set.indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz', norm_zero, le_rfl])
    _ = _ := by rw [integral_indicator_const _ hs, smul_eq_mul]; rfl

/-- The Fourier transform of the actual chart with both original group
denominators has uniform polynomial decay of every fixed order. -/
theorem exists_euclideanProfile_fourier_pow_bound
    (n : ℕ) (b kappa width : ℝ) (hwidth : 0 < width) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (j : Fin 2 → ℕ),
      (∀ i, 2 ≤ Real.log ((2 : ℝ) ^ j i)) → ∀ xi : Plane,
        ‖xi‖^n * ‖𝓕 (euclideanProfile b kappa width N j) xi‖ ≤ C := by
  classical
  choose A hA hInt using fun m => exists_euclidean_jet_integral_bound m b kappa width hwidth
  refine ⟨(2 : ℝ)^n * ∑ m ∈ Finset.range (n + 1), A m,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => hA m), fun N hN j hj xi => ?_⟩
  let f := euclideanProfile b kappa width N j
  have hf : ContDiff ℝ ∞ f := contDiff_euclideanProfile b kappa width N j
  have hCompact : HasCompactSupport f := hasCompactSupport_euclideanProfile b kappa width N j
  have hIntegrable (a m : ℕ) (ha : (a : ℕ∞) ≤ 0) (_hm : (m : ℕ∞) ≤ ⊤) :
      Integrable (fun z => ‖z‖^a * ‖iteratedFDeriv ℝ m f z‖) := by
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast ha)
    have hm' := WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)
    simpa only [ha0, pow_zero, one_mul] using
      ((hf.continuous_iteratedFDeriv hm').integrable_of_hasCompactSupport
        (hCompact.iteratedFDeriv (𝕜 := ℝ) m)).norm
  have hFourier := Real.pow_mul_norm_iteratedFDeriv_fourier_le
    (K := 0) (N := ⊤) (k := 0) (n := n) hf hIntegrable (by norm_num) le_top xi
  have hFourier' : ‖xi‖^n * ‖𝓕 f xi‖ ≤ 2^n *
      ∑ m ∈ Finset.range (n + 1), ∫ z, ‖iteratedFDeriv ℝ m f z‖ := by
    simpa only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero,
      zero_add, Finset.range_one, Finset.sum_product, Finset.sum_singleton] using hFourier
  exact hFourier'.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun m _ => hInt m N hN j hj) (by positivity))

theorem exists_euclideanProfile_fourier_decay
    (n : ℕ) (b kappa width : ℝ) (hwidth : 0 < width) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (j : Fin 2 → ℕ),
      (∀ i, 2 ≤ Real.log ((2 : ℝ)^j i)) → ∀ xi : Plane,
        ‖𝓕 (euclideanProfile b kappa width N j) xi‖ ≤ C / (1 + ‖xi‖)^n := by
  obtain ⟨C₀, hC₀, hSmall⟩ := exists_euclideanProfile_fourier_pow_bound 0 b kappa width hwidth
  obtain ⟨Cₙ, hCₙ, hLarge⟩ := exists_euclideanProfile_fourier_pow_bound n b kappa width hwidth
  refine ⟨(2 : ℝ)^n * (C₀ + Cₙ), by positivity, fun N hN j hj xi => ?_⟩
  let A := ‖𝓕 (euclideanProfile b kappa width N j) xi‖
  have hAn : 0 ≤ A := norm_nonneg _
  apply (le_div_iff₀ (pow_pos (by positivity) _)).mpr
  change A * (1 + ‖xi‖)^n ≤ _
  rw [mul_comm A]
  by_cases h : ‖xi‖ ≤ 1
  · have hPow : (1 + ‖xi‖)^n ≤ (2 : ℝ)^n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have hA : A ≤ C₀ := by simpa only [A, pow_zero, one_mul] using hSmall N hN j hj xi
    calc
      _ ≤ (2 : ℝ)^n * C₀ := mul_le_mul hPow hA hAn (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hCₙ) (by positivity)
  · have hPow : (1 + ‖xi‖)^n ≤ (2 * ‖xi‖)^n :=
      pow_le_pow_left₀ (by positivity) (by linarith [lt_of_not_ge h]) n
    calc
      _ ≤ (2 * ‖xi‖)^n * A := mul_le_mul_of_nonneg_right hPow hAn
      _ = (2 : ℝ)^n * (‖xi‖^n * A) := by rw [mul_pow, mul_assoc]
      _ ≤ (2 : ℝ)^n * Cₙ := mul_le_mul_of_nonneg_left (hLarge N hN j hj xi) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hC₀) (by positivity)

/-- A common Fourier integral norm bound for the whole actual family. -/
theorem exists_euclideanProfile_fourier_L1_bound
    (b kappa width : ℝ) (hwidth : 0 < width) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (j : Fin 2 → ℕ),
      (∀ i, 2 ≤ Real.log ((2 : ℝ)^j i)) →
      Integrable (𝓕 (euclideanProfile b kappa width N j)) ∧
        (∫ xi, ‖𝓕 (euclideanProfile b kappa width N j) xi‖) ≤ C := by
  obtain ⟨D, hD, hDecay⟩ := exists_euclideanProfile_fourier_decay 3 b kappa width hwidth
  let g (xi : Plane) : ℝ := (1 + ‖xi‖) ^ (-(3 : ℝ))
  have hg : Integrable g :=
    integrable_one_add_norm (by norm_num [Plane, finrank_euclideanSpace_fin])
  have hgD : Integrable (fun xi => D * g xi) := hg.const_mul D
  have hgi : 0 ≤ ∫ xi, g xi := integral_nonneg fun xi => Real.rpow_nonneg (by positivity) _
  refine ⟨D * (∫ xi, g xi), mul_nonneg hD hgi, fun N hN j hj => ?_⟩
  let f := euclideanProfile b kappa width N j
  have hf : Integrable f :=
    (contDiff_euclideanProfile b kappa width N j).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_euclideanProfile b kappa width N j)
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hBound (xi : Plane) : ‖𝓕 f xi‖ ≤ D * g xi := by
    change ‖𝓕 f xi‖ ≤ D * (1 + ‖xi‖) ^ (-(3 : ℝ))
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
    simpa only [div_eq_mul_inv] using hDecay N hN j hj xi
  have hInt : Integrable (𝓕 f) :=
    hgD.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hBound)
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ xi, D * g xi := integral_mono hInt.norm hgD hBound
    _ = _ := integral_const_mul D g

/-- Uniform quantitative truncation of the actual Fourier integral. -/
theorem exists_euclideanProfile_fourier_tail_bound
    (r : ℕ) (b kappa width : ℝ) (hwidth : 0 < width) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (j : Fin 2 → ℕ),
      (∀ i, 2 ≤ Real.log ((2 : ℝ)^j i)) → ∀ H : ℝ, 1 ≤ H →
        (∫ xi in {xi : Plane | H < ‖xi‖}, ‖𝓕 (euclideanProfile b kappa width N j) xi‖) ≤
          C / H^r := by
  obtain ⟨D, hD, hDecay⟩ := exists_euclideanProfile_fourier_decay (r + 3) b kappa width hwidth
  obtain ⟨_, _, hL1⟩ := exists_euclideanProfile_fourier_L1_bound b kappa width hwidth
  let g (xi : Plane) : ℝ := (1 + ‖xi‖) ^ (-(3 : ℝ))
  have hg : Integrable g :=
    integrable_one_add_norm (by norm_num [Plane, finrank_euclideanSpace_fin])
  have hg0 (xi : Plane) : 0 ≤ g xi := Real.rpow_nonneg (by positivity) _
  refine ⟨D * (∫ xi, g xi), mul_nonneg hD (integral_nonneg hg0), fun N hN j hj H hH => ?_⟩
  let f := euclideanProfile b kappa width N j
  let S := {xi : Plane | H < ‖xi‖}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hInt : Integrable (𝓕 f) := (hL1 N hN j hj).1
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  have hDom : Integrable (fun xi => (D / H^r) * g xi) := hg.const_mul _
  have hBound (xi : Plane) (hxi : xi ∈ S) : ‖𝓕 f xi‖ ≤ (D / H^r) * g xi := by
    have hQ : 0 < 1 + ‖xi‖ := by positivity
    have hQH : H ≤ 1 + ‖xi‖ := by
      change H < ‖xi‖ at hxi
      linarith only [hxi]
    have hPow : H^r ≤ (1 + ‖xi‖)^r := pow_le_pow_left₀ hHpos.le hQH r
    calc
      _ ≤ D / (1 + ‖xi‖)^(r + 3) := hDecay N hN j hj xi
      _ = (D / (1 + ‖xi‖)^r) * g xi := by
        dsimp only [g]
        rw [Real.rpow_neg hQ.le, Real.rpow_ofNat, pow_add]
        field_simp [hQ.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hD (pow_pos hHpos _) hPow) (hg0 xi)
  change (∫ xi in S, ‖𝓕 f xi‖) ≤ _
  calc
    _ ≤ ∫ xi in S, (D / H^r) * g xi :=
      setIntegral_mono_on hInt.norm.integrableOn hDom.integrableOn hS hBound
    _ ≤ ∫ xi, (D / H^r) * g xi :=
      setIntegral_le_integral hDom (Filter.Eventually.of_forall
        fun xi => mul_nonneg (div_nonneg hD (pow_nonneg hHpos.le _)) (hg0 xi))
    _ = _ := by rw [integral_const_mul, div_eq_mul_inv, div_eq_mul_inv]; ring

theorem fourierInv_euclideanProfile_eq
    (b kappa width : ℝ) (hwidth : 0 < width) (N : ℕ) (hN : 2 ≤ N)
    (j : Fin 2 → ℕ) (hj : ∀ i, 2 ≤ Real.log ((2 : ℝ)^j i)) :
    𝓕⁻ (𝓕 (euclideanProfile b kappa width N j)) = euclideanProfile b kappa width N j := by
  obtain ⟨_, _, hL1⟩ := exists_euclideanProfile_fourier_L1_bound b kappa width hwidth
  have hcont := (contDiff_euclideanProfile b kappa width N j).continuous
  exact hcont.fourierInv_fourier_eq
    (hcont.integrable_of_hasCompactSupport (hasCompactSupport_euclideanProfile b kappa width N j))
    (hL1 N hN j hj).1

end
end ImbalancedChen.P3BActualSmoothReciprocalFourier
