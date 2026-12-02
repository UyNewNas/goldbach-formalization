import ImbalancedChen.Part3ActualCharacterCompletedFamilyEntire
import ImbalancedChen.Part3ActualCompletedPrincipalMeromorphic
import ImbalancedChen.Part3ActualIncomingSpatialContinuity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Parameter differentiability of the original ordinary Young function,
with the pole-removed reciprocal retained at the principal-square center. -/
namespace ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110

noncomputable section
open Complex UpperHalfPlane
open scoped UpperHalfPlane
open ActualCharacterPoissonRows20261110

theorem reciprocalL_differentiableAt {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    (u : ℂ) (hu : 1 ≤ u.re) : DifferentiableAt ℂ (reciprocalL η) u := by
  by_cases hη : η = 1
  · subst η
    have hden : DirichletCharacter.LFunctionTrivChar₁ q u ≠ 0 := by
      by_cases h : u = 1
      · simpa only [h] using DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
      · rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne h]
        exact mul_ne_zero (sub_ne_zero.mpr h)
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inr h) hu)
    unfold reciprocalL
    simp only
    exact (differentiableAt_id.sub_const (1 : ℂ)).div
        (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).differentiableAt hden
  · unfold reciprocalL
    simp only [if_neg hη]
    exact (DirichletCharacter.differentiableAt_LFunction η u (.inr hη)).inv
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re η (.inl hη) hu)

theorem primitiveFamily_differentiableAt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : ℍ) (s : ℂ) (hs : 1/2 ≤ s.re) :
    DifferentiableAt ℂ (fun w => primitiveFamily χ w z) s := by
  have hs0 : 0 < s.re := by linarith
  have hΓ : DifferentiableAt ℂ Complex.Gamma s := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    have h := congrArg Complex.re hm
    simp only [Complex.neg_re,Complex.natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : 1 ≤ (2*s).re := by simp [Complex.mul_re]; linarith
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hπC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact (((((differentiableAt_id.const_cpow (.inl hπC)).div
      (differentiableAt_id.const_cpow (.inl hqC)) (Complex.cpow_ne_zero_iff.mpr (.inl hqC))).mul_const
      (gauss χ)).div hΓ (Complex.Gamma_ne_zero_of_re_pos hs0)).mul
      ((reciprocalL_differentiableAt (χ^2) (2*s) h2).comp s (differentiableAt_id.const_mul 2))).mul
      (completedFamily_entire χ z).differentiableAt

end
end ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110

namespace ImbalancedChen.Part3.ActualYoungCriticalD20261110

noncomputable section
open Complex UpperHalfPlane
open scoped UpperHalfPlane
open ActualCharacterCriticalFamily20261110 CompletedActualEisensteinIdentity20261025a

theorem ordinary_differentiable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (z : ℍ) (s : ℂ) (hs : 1/2 ≤ s.re) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (fun w => ordinary χ w z) s := by
  by_cases hq : q = 1
  · simp only [ordinary,if_pos hq,principalOrdinary]
    have hp : (0 : ℝ) < s.re := by linarith
    have h0 : s ≠ 0 := by intro he; simp [he] at hp
    have hG : DifferentiableAt ℂ Complex.Gamma s := by
      apply Complex.differentiableAt_Gamma
      intro n he
      have hr := congrArg Complex.re he
      simp only [Complex.neg_re,Complex.natCast_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h₂ : 1 ≤ (2*s).re := by simp [Complex.mul_re]; linarith
    have hE := (completedActualEisenstein_analyticOnNhd z s (by simpa using And.intro h0 h1)).differentiableAt
    exact (((differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).div
      hG (Complex.Gamma_ne_zero_of_re_pos hp)).mul
        ((reciprocalL_differentiableAt _ _ h₂).comp s (differentiableAt_id.const_mul 2))).mul hE
  · simpa only [ordinary,if_neg hq] using primitiveFamily_differentiableAt χ z s hs

end
end ImbalancedChen.Part3.ActualYoungCriticalD20261110
