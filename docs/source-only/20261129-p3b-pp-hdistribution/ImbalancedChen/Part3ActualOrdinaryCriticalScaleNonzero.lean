import ImbalancedChen.Part3ActualCharacterOrdinaryFactors
import ImbalancedChen.Part3ActualCharacterGaussRows
import ImbalancedChen.Part3ActualYoungOrdinaryParameter
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! Nonvanishing of the original ordinary factor away from the central
spectral parameter, using the same Gamma, Gauss and reciprocal L factors. -/
namespace ImbalancedChen.Part3.ActualCharacterScatteringReflection20261110

noncomputable section
open Complex
open ActualCriticalCuspEvaluation20261110 ActualCharacterCriticalFamily20261110
open ActualCharacterPoissonRows20261110

theorem inverse_primitive {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    (χ⁻¹).IsPrimitive := by
  change (χ⁻¹).conductor = q
  rw [DirichletCharacter.conductor_inv]
  exact hχ

private theorem reciprocal_nonzero {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    (u : ℂ) (hre : 1 ≤ u.re) (hu : u ≠ 1) : reciprocalL η u ≠ 0 := by
  have hL := DirichletCharacter.LFunction_ne_zero_of_one_le_re η (.inr hu) hre
  by_cases e : η = 1
  · subst η
    rw [reciprocalL,if_pos rfl,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hu]
    exact div_ne_zero (sub_ne_zero.mpr hu) (mul_ne_zero (sub_ne_zero.mpr hu) hL)
  · simpa only [reciprocalL,if_neg e] using inv_ne_zero hL

theorem scale_nonzero_off_center {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {t : ℝ} (ht : t ≠ 0) : ordinaryScale χ (criticalPoint t) ≠ 0 := by
  let s := criticalPoint t
  have hs : s.re = 1/2 := by norm_num [s,criticalPoint,Complex.mul_re]
  have h₂ : 1 ≤ (2*s).re := by simp [Complex.mul_re,hs]
  have ht₂ : 2*s ≠ 1 := by
    intro e
    have E := congrArg Complex.im e
    have hi : s.im = t := by simp [s,criticalPoint,Complex.mul_im]
    simp [Complex.mul_im,hi] at E
    exact ht (by linarith)
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [hs]; norm_num)
  have hp : (Real.pi : ℂ)^s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  by_cases e : q = 1
  · simpa only [ordinaryScale,if_pos e,s] using
      mul_ne_zero (div_ne_zero hp hΓ) (reciprocal_nonzero (1 : DirichletCharacter ℂ 1) (2*s) h₂ ht₂)
  · have hq : (q : ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
    simpa only [ordinaryScale,if_neg e,uncompletionFactor,s] using
      mul_ne_zero (div_ne_zero (mul_ne_zero (div_ne_zero hp hq) (gauss_ne_zero hχ)) hΓ)
        (reciprocal_nonzero (χ^2) (2*s) h₂ ht₂)

end
end ImbalancedChen.Part3.ActualCharacterScatteringReflection20261110
