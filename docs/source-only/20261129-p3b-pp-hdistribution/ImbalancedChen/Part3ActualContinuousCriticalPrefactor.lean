import ImbalancedChen.Part3ActualCriticalCuspEvaluation
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! The critical-line norm of the exact Gamma prefactor in the physical
nonzero K Fourier expansion. -/
namespace ImbalancedChen.Part3.ActualContinuousCriticalPrefactor20261202

noncomputable section
open Complex ActualCriticalCuspEvaluation20261110
open scoped ComplexConjugate

/-- The same prefactor multiplies the arithmetic scattering coefficient
at every signed frequency. -/
theorem critical_prefactor_norm_sq (t : ℝ) :
    ‖(Real.pi : ℂ) ^ criticalPoint t / Complex.Gamma (criticalPoint t)‖ ^ 2 =
      Real.cosh (Real.pi * t) := by
  let s := criticalPoint t
  have hre : s.re = 1 / 2 := by simp [s, criticalPoint, Complex.mul_re]
  have hconj : 1 - s = conj s := by
    apply Complex.ext <;> norm_num [s, criticalPoint, Complex.mul_re, Complex.mul_im]
  have hangle : (Real.pi : ℂ) * s =
      (Real.pi : ℂ) / 2 + ((Real.pi * t : ℝ) : ℂ) * I := by
    dsimp [s, criticalPoint]
    push_cast
    ring
  have hsine : sin ((Real.pi : ℂ) * s) = (Real.cosh (Real.pi * t) : ℂ) := by
    have hsin : sin ((Real.pi : ℂ) / 2) = 1 := by exact_mod_cast Real.sin_pi_div_two
    have hcos : cos ((Real.pi : ℂ) / 2) = 0 := by exact_mod_cast Real.cos_pi_div_two
    rw [hangle, sin_add_mul_I, hsin, hcos, one_mul, zero_mul, zero_mul, add_zero,
      Complex.ofReal_cosh]
  have hgam : ‖Gamma s‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
    have h := Gamma_mul_Gamma_one_sub s
    rw [hconj, Gamma_conj, Complex.mul_conj', hsine, ← Complex.ofReal_div] at h
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_pow] using h)
  change ‖(Real.pi : ℂ) ^ s / Gamma s‖ ^ 2 = _
  rw [norm_div, div_pow, norm_cpow_eq_rpow_re_of_pos Real.pi_pos, hre, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt Real.pi_nonneg, hgam]
  field_simp [Real.pi_ne_zero, (Real.cosh_pos _).ne']

end
end ImbalancedChen.Part3.ActualContinuousCriticalPrefactor20261202
