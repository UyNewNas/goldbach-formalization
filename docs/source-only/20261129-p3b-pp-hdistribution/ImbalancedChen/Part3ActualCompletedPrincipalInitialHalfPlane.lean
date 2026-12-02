import ImbalancedChen.Part3ActualCompletedPrincipalInitial
import ImbalancedChen.Part3ActualPrimitiveEisensteinHolomorphic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! The full original initial complex half-plane follows from the real
pointwise identity and holomorphy of the original two families. -/
namespace ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a

noncomputable section
open Set Filter Complex
open scoped Topology UpperHalfPlane
open PrimitiveEisensteinParameterAnalytic

private theorem completionFactor_analyticOnNhd :
    AnalyticOnNhd ℂ completionFactor {s : ℂ | 1 < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  have hs' : 1 < s.re := hs
  have hp : Differentiable ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-w)) :=
    differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hG : DifferentiableAt ℂ Complex.Gamma s := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    have hr := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hz : 2 * s ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num [Complex.mul_re] at hr
    linarith
  have hζ : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (2 * w)) s :=
    (differentiableAt_riemannZeta hz).comp s ((differentiable_id.const_mul (2 : ℂ)).differentiableAt)
  exact ((hp.differentiableAt.mul hG).mul hζ).differentiableWithinAt

/-- The completed Fourier expression is the literal original completion
of the primitive series throughout Re(s)>1. -/
theorem completedActualEisenstein_eq_initial (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    completedActualEisenstein s z = completionFactor s * primitiveComplexEisenstein s z := by
  let U : Set ℂ := {w | 1 < w.re}
  have h₁ : AnalyticOnNhd ℂ (fun w => completedActualEisenstein w z) U := by
    apply (completedActualEisenstein_analyticOnNhd z).mono
    intro w hw
    have hw' : 1 < w.re := hw
    have hw₀ : w ≠ 0 := by intro hw₀; norm_num [hw₀] at hw'
    have hw₁ : w ≠ 1 := by intro hw₁; norm_num [hw₁] at hw'
    simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using And.intro hw₀ hw₁
  have h₂ : AnalyticOnNhd ℂ
      (fun w => completionFactor w * primitiveComplexEisenstein w z) U :=
    completionFactor_analyticOnNhd.mul (primitiveComplexEisenstein_analyticOnNhd z)
  have hU : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear (1 : ℝ)).isPreconnected
  have htwo : (2 : ℂ) ∈ U := by norm_num [U]
  have ht : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[Ioi (2 : ℝ)] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
    have hc : ContinuousWithinAt (Complex.ofReal : ℝ → ℂ) (Ioi (2 : ℝ)) 2 :=
      Complex.continuous_ofReal.continuousWithinAt
    have hmaps : MapsTo (Complex.ofReal : ℝ → ℂ) (Ioi (2 : ℝ)) ({(2 : ℂ)} : Set ℂ)ᶜ := by
      intro r hr
      have hne : r ≠ (2 : ℝ) := (mem_Ioi.mp hr).ne'
      have hC : (r : ℂ) ≠ 2 := by exact_mod_cast hne
      simpa only [mem_compl_iff, mem_singleton_iff] using hC
    simpa only [Complex.ofReal_ofNat] using hc.tendsto_nhdsWithin hmaps
  have he : ∀ᶠ r : ℝ in 𝓝[Ioi (2 : ℝ)] (2 : ℝ),
      completedActualEisenstein (r : ℂ) z =
        completionFactor (r : ℂ) * primitiveComplexEisenstein (r : ℂ) z := principalInitialRealRay z
  exact (h₁.eqOn_of_preconnected_of_frequently_eq h₂ hU htwo (ht.frequently he.frequently)) hs

end
end ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a

namespace ImbalancedChen.Part3.ActualYoungCriticalD20261110
noncomputable section
open scoped UpperHalfPlane
open ActualCharacterCriticalFamily20261110 CompletedActualEisensteinIdentity20261025a
open PrimitiveEisensteinParameterAnalytic

/-- The principal ordinary family on the original initial half-plane.
The exact cancelled reciprocal L-factor is the one used in the actual modes. -/
theorem principalOrdinary_eq_initial (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    principalOrdinary s z = primitiveComplexEisenstein s z := by
  have h₂ : 1 < (2*s).re := by simp [Complex.mul_re]; linarith
  have hn : 2*s ≠ 1 := by intro he; simp [he] at h₂
  have hz : riemannZeta (2*s) ≠ 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ 1) (.inr hn) h₂.le
  have hΓ := Complex.Gamma_ne_zero_of_re_pos (by linarith : 0 < s.re)
  have hπ : (Real.pi : ℂ)^s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [principalOrdinary, completedActualEisenstein_eq_initial s hs, completionFactor, Complex.cpow_neg,
    reciprocalL, if_pos rfl, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hn]
  change _*((2*s-1)/((2*s-1)*(1 : DirichletCharacter ℂ 1).LFunction (2*s)))*_ = _
  rw [DirichletCharacter.LFunction_modOne_eq]
  field_simp [hπ,hΓ,hz,sub_ne_zero.mpr hn]

end
end ImbalancedChen.Part3.ActualYoungCriticalD20261110
