import ImbalancedChen.Part3AngularFourierUnitary
import Mathlib.Analysis.Fourier.AddCircle

/-! The original real-line angular Fourier convention and its exact
identification with the archived log-Schwartz incoming wave vector. -/

namespace ImbalancedChen.Part3.HeightMellinUnitary20261026b

noncomputable section
open MeasureTheory FourierTransform
open scoped FourierTransform RealInnerProductSpace SchwartzMap
open AngularFourierUnitary20261026b

/-- The literal angular Fourier integral; no 2*pi is hidden in t. -/
def angularTransform (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ r : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (r : ℂ)) * f r

/-- The inverse uses the literal positive wave and dt/(2*pi). -/
def angularInverse (g : ℝ → ℂ) (r : ℝ) : ℂ :=
  ∫ t, Complex.exp (Complex.I * (t : ℂ) * (r : ℂ)) * g t ∂angularMeasure

theorem angularTransform_eq_fourier (f : ℝ → ℂ) (t : ℝ) :
    angularTransform f t = 𝓕 f (t / (2 * Real.pi)) := by
  rw [angularTransform, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with r
  have harg : ((↑(-2 * Real.pi * inner ℝ r (t / (2 * Real.pi))) : ℂ) * Complex.I) =
      -Complex.I * (t : ℂ) * (r : ℂ) := by
    rw [Real.inner_apply]
    push_cast
    field_simp [Real.pi_ne_zero]
  simp only [harg, smul_eq_mul]

theorem angularInverse_angularTransform_eq_fourierInv (f : ℝ → ℂ) (r : ℝ) :
    angularInverse (angularTransform f) r = 𝓕⁻ (𝓕 f) r := by
  unfold angularInverse
  rw [← angularCoordinate_integral]
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [angularTransform_eq_fourier]
  have hc : (2 * Real.pi * x) / (2 * Real.pi) = x := by
    field_simp [Real.pi_ne_zero]
  rw [hc]
  have harg : Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) * (r : ℂ) =
      ((↑(2 * Real.pi * inner ℝ x r) : ℂ) * Complex.I) := by
    rw [Real.inner_apply]
    push_cast
    ring
  simp only [harg, smul_eq_mul]

/-- Genuine pointwise forward/inverse identity on Schwartz functions. -/
theorem angularInverse_angularTransform_schwartz (f : 𝓢(ℝ, ℂ)) (r : ℝ) :
    angularInverse (angularTransform f) r = f r := by
  rw [angularInverse_angularTransform_eq_fourierInv]
  change 𝓕⁻ (𝓕 (f : ℝ → ℂ)) r = f r
  rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
    fourierInv_fourier_eq]

/-- On the log-Schwartz inputs of the actual continuous analysis, the
angular Hilbert transform is the original negative-phase Fourier integral. -/
theorem angularFourierUnitary_schwartz_ae (f : 𝓢(ℝ, ℂ)) :
    angularFourierUnitary (f.toLp 2) =ᵐ[angularMeasure] angularTransform f := by
  have hFourier := angularCoordinate_symm_measurePreserving.quasiMeasurePreserving.ae_eq_comp
    ((𝓕 f : 𝓢(ℝ, ℂ)).coeFn_toLp 2)
  filter_upwards [angularFourierUnitary_forward_ae (f.toLp 2), hFourier] with t ht hFt
  rw [ht, angularTransform_eq_fourier, SchwartzMap.toLp_fourier_eq]
  simpa only [Function.comp_apply, angularCoordinate_symm_apply, SchwartzMap.fourier_coe] using hFt

end
end ImbalancedChen.Part3.HeightMellinUnitary20261026b
