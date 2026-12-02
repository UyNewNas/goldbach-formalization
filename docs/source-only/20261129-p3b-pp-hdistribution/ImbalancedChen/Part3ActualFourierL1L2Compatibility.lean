import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The archived L¹-intersection compatibility for the actual Mathlib
Fourier Hilbert isometry, needed on the damped horocycle profiles. -/
noncomputable section

namespace ImbalancedChen.Part3.FourierL1L2PlancherelSourceOnly

open MeasureTheory SchwartzMap FourierTransform
open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexInnerProductSpace ContDiff

/-- The Fubini identity with only one Schwartz factor. -/
theorem integral_schwartz_fourier_mul (g : 𝓢(ℝ, ℂ))
    {f : ℝ → ℂ} (hf : Integrable f) :
    (∫ x : ℝ, 𝓕 g x * f x) = ∫ x : ℝ, g x * 𝓕 f x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner
    g.integrable hf

/-- Distributional uniqueness supplies the missing compatibility between
the Bochner-integral Fourier transform and Mathlib's L2 Fourier transform. -/
theorem fourier_toLp_ae_eq {f : ℝ → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2) :
    ((𝓕 (h₂.toLp f) : Lp ℂ 2) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  let F : Lp (α := ℝ) ℂ 2 volume := 𝓕 (h₂.toLp f)
  have hcont : Continuous (𝓕 f) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h₁
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp F).locallyIntegrable (by norm_num)) hcont.locallyIntegrable
  intro g hg hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) :=
    hc.comp_left (show (↑(0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero)
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  let G : 𝓢(ℝ, ℂ) := hc'.toSchwartzMap hg'
  have hdist := congrArg (fun T : 𝓢'(ℝ, ℂ) => T G)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  have hpair : (∫ x : ℝ, G x * F x) = ∫ x : ℝ, 𝓕 G x * f x := by
    calc
      _ = ∫ x : ℝ, 𝓕 G x * h₂.toLp f x := by
        simpa only [TemperedDistribution.fourier_apply,
          Lp.toTemperedDistribution_apply, smul_eq_mul, F] using hdist.symm
      _ = _ := integral_congr_ae (by
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx])
  have hpair' := hpair.trans (integral_schwartz_fourier_mul G h₁)
  simpa [G, Complex.real_smul] using hpair'

end ImbalancedChen.Part3.FourierL1L2PlancherelSourceOnly
