import ImbalancedChen.Part3ActualPrincipalCompletedFourierSeries

/-! Exact conversion of the unrestricted real lattice Fourier coefficients
under the original completion, with the signed multiplicity of two. -/
namespace ImbalancedChen.Part3.CompletedEisensteinReflection20261025a
noncomputable section
open Complex

theorem completedConstant_eq_raw (y : ℝ) (s : ℂ) (hs : s ≠ 1 / 2) :
    completedConstant y s =
      completedRiemannZeta (2 * s) * (y : ℂ) ^ s +
        completedRiemannZeta (2 * s - 1) * (y : ℂ) ^ (1 - s) := by
  simp only [completedConstant, reflectionHeightQuotient_eq_div y s hs,
    completedRiemannZeta_eq, heightDifference, div_eq_mul_inv, one_mul]
  rw [show ((1 : ℂ) - 2 * s)⁻¹ = -(2 * s - 1)⁻¹ by
      rw [show (1 : ℂ) - 2 * s = -(2 * s - 1) by ring, inv_neg],
    show (1 : ℂ) - (2 * s - 1) = 2 * (1 - s) by ring]
  ring

end
end ImbalancedChen.Part3.CompletedEisensteinReflection20261025a

namespace ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a
noncomputable section
open Complex
open CompletedEisensteinReflection20261025a

def completionFactor (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * riemannZeta (2 * s)

private theorem completedZeta_factor {t : ℂ} (ht : 0 < t.re) :
    completedRiemannZeta t =
      (Real.pi : ℂ) ^ (-t / 2) * Complex.Gamma (t / 2) * riemannZeta t := by
  have ht0 : t ≠ 0 := by intro h; subst t; simp at ht
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos ht
  have h := (eq_div_iff hg).mp (riemannZeta_def_of_ne_zero ht0)
  simpa only [Complex.Gammaℝ_def, mul_comm, mul_left_comm, mul_assoc] using h.symm

theorem completionFactor_eq_completedZeta {s : ℂ} (hs : 1 < s.re) :
    completionFactor s = completedRiemannZeta (2 * s) := by
  have ht : 0 < (2 * s).re := by simp; linarith
  rw [completedZeta_factor ht]
  rw [show -(2 * s) / 2 = -s by ring, show (2 * s) / 2 = s by ring]
  rfl

private theorem pi_shift (s : ℂ) :
    (Real.pi : ℂ) ^ (-s) * (Real.sqrt Real.pi : ℂ) =
      (Real.pi : ℂ) ^ (-(s - 1 / 2)) := by
  have hhalf : (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    simpa only [← Real.sqrt_eq_rpow, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using Complex.ofReal_cpow Real.pi_pos.le (1 / 2 : ℝ)
  rw [hhalf, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  congr 1
  ring

/-- The completion scale applied to the literal zero-row coefficient and the
positive Gamma term with its actual sign multiplicity. -/
theorem scaled_real_lattice_constant {s : ℂ} (hs : 1 < s.re) (y : ℝ) :
    ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s / 2) *
      (2 * riemannZeta (2 * s) * (y : ℂ) ^ s +
        2 * (riemannZeta (2 * s - 1) *
          (((Real.sqrt Real.pi : ℂ) * Complex.Gamma (s - 1 / 2) / Complex.Gamma s) *
            (y : ℂ) ^ (1 - s)))) = completedPrincipalCoefficient s y 0 := by
  have hs0 : 0 < s.re := by linarith
  have hhalf : s ≠ 1 / 2 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have ht : 0 < (2 * s - 1).re := by simp; linarith
  have hg := Complex.Gamma_ne_zero_of_re_pos hs0
  simp only [completedPrincipalCoefficient, if_true]
  rw [completedConstant_eq_raw y s hhalf, ← completionFactor_eq_completedZeta hs,
    completedZeta_factor ht, show -(2 * s - 1) / 2 = -(s - 1 / 2) by ring,
    show (2 * s - 1) / 2 = s - 1 / 2 by ring, ← pi_shift]
  unfold completionFactor
  field_simp [hg]

open ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence

/-- For each actual signed nonzero mode the same scale gives exactly the
completed bilateral coefficient. -/
theorem scaled_real_lattice_nonzero {s : ℂ} (hs : 1 < s.re) (y : ℝ)
    (n : ℤ) (hn : n ≠ 0) :
    ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s / 2) *
      (2 * (((2 : ℂ) * (Real.pi : ℂ) ^ s / Complex.Gamma s) *
        (Real.sqrt y : ℂ) * fourierBesselTerm (n.natAbs - 1) s y 0)) =
      completedPrincipalCoefficient s y n := by
  have hg := Complex.Gamma_ne_zero_of_re_pos (show 0 < s.re by linarith)
  have hp : (Real.pi : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [completedPrincipalCoefficient, if_neg hn, Complex.cpow_neg]
  field_simp [hg, hp]

end
end ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a
