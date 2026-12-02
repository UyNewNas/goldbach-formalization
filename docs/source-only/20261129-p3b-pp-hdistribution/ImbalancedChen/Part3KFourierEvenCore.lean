import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-! The real Fourier phase of an even complex profile, in Mathlib frequency units. -/
namespace ImbalancedChen.Part3.KFullLineFourierBridgeSourceOnly

noncomputable section

open MeasureTheory FourierTransform
open scoped FourierTransform Real

/-- Pair the Fourier phases at `u` and `-u`. This is the explicit odd-sine
cancellation; the identity is pointwise and does not use a transform theorem. -/
private theorem paired_phase (g : ℝ → ℂ) (heven : ∀ u, g (-u) = g u)
    (ξ u : ℝ) :
    Complex.exp (((-2 * π * (-u) * ξ : ℝ) : ℂ) * Complex.I) * g (-u) +
      Complex.exp (((-2 * π * u * ξ : ℝ) : ℂ) * Complex.I) * g u =
        (2 : ℂ) * (Real.cos (2 * π * u * ξ) : ℂ) * g u := by
  rw [heven u]
  have hplus : ((-2 * π * (-u) * ξ : ℝ) : ℂ) =
      ((2 * π * u * ξ : ℝ) : ℂ) := by
    push_cast
    ring
  have hminus : ((-2 * π * u * ξ : ℝ) : ℂ) =
      -((2 * π * u * ξ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hplus, hminus, Complex.ofReal_cos, Complex.two_cos]
  ring

/-- Fourier transform of any integrable, even, complex-valued function on
the real line, in Mathlib's `exp (-2πiuξ)` convention. -/
theorem fourier_even_eq_cosine (g : ℝ → ℂ) (hg : Integrable g)
    (heven : ∀ u, g (-u) = g u) (ξ : ℝ) :
    𝓕 g ξ = (2 : ℂ) *
      ∫ u in Set.Ioi (0 : ℝ), (Real.cos (2 * π * u * ξ) : ℂ) * g u := by
  let F : ℝ → ℂ := fun u =>
    Complex.exp (((-2 * π * u * ξ : ℝ) : ℂ) * Complex.I) * g u
  have hF : Integrable F := by
    have h := (Real.fourierIntegral_convergent_iff
      (f := g) ξ).2 hg
    simpa [F, Circle.smul_def, Real.fourierChar_apply,
      mul_comm, mul_left_comm, mul_assoc, smul_eq_mul] using h
  have hLeft : IntegrableOn F (Set.Iic (0 : ℝ)) := hF.integrableOn
  have hRight : IntegrableOn F (Set.Ioi (0 : ℝ)) := hF.integrableOn
  have hReflected : IntegrableOn (fun u : ℝ => F (-u)) (Set.Ioi 0) :=
    hF.comp_neg.integrableOn
  have hReflection :
      (∫ u in Set.Iic (0 : ℝ), F u) =
        ∫ u in Set.Ioi (0 : ℝ), F (-u) := by
    simpa only [neg_zero] using
      (integral_comp_neg_Ioi (0 : ℝ) F).symm
  calc
    𝓕 g ξ = ∫ u : ℝ, F u := by
      simpa only [F, smul_eq_mul] using
        (Real.fourier_real_eq_integral_exp_smul g ξ)
    _ = (∫ u in Set.Iic (0 : ℝ), F u) +
          ∫ u in Set.Ioi (0 : ℝ), F u :=
        (intervalIntegral.integral_Iic_add_Ioi hLeft hRight).symm
    _ = (∫ u in Set.Ioi (0 : ℝ), F (-u)) +
          ∫ u in Set.Ioi (0 : ℝ), F u := by rw [hReflection]
    _ = ∫ u in Set.Ioi (0 : ℝ), (F (-u) + F u) :=
        (integral_add hReflected hRight).symm
    _ = ∫ u in Set.Ioi (0 : ℝ),
          (2 : ℂ) * (Real.cos (2 * π * u * ξ) : ℂ) * g u := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      dsimp only [F]
      exact paired_phase g heven ξ u
    _ = (2 : ℂ) *
          ∫ u in Set.Ioi (0 : ℝ), (Real.cos (2 * π * u * ξ) : ℂ) * g u := by
      simp_rw [mul_assoc]
      rw [integral_const_mul]

/-- The same generic identity with the frequency expressed in K-order
units. This is the interface for a packet's actual even Laplace profile. -/
theorem cosine_integral_eq_half_fourier (g : ℝ → ℂ) (hg : Integrable g)
    (heven : ∀ u, g (-u) = g u) (t : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), (Real.cos (2 * t * u) : ℂ) * g u) =
      (1 / 2 : ℂ) * 𝓕 g (t / π) := by
  have hangle (u : ℝ) : 2 * π * u * (t / π) = 2 * t * u := by
    field_simp [Real.pi_ne_zero]
  have h := fourier_even_eq_cosine g hg heven (t / π)
  simp_rw [hangle] at h
  rw [h]
  ring

end

end ImbalancedChen.Part3.KFullLineFourierBridgeSourceOnly
