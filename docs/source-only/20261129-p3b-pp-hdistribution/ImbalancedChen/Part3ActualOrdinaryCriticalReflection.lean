import ImbalancedChen.Part3ActualOrdinaryCriticalScaleNonzero
import ImbalancedChen.Part3ActualCharacterCompletedReflection
import ImbalancedChen.Part3ActualCompletedPrincipalReflection

/-! Genuine primitive reflection for the same ordinary continued family
at each noncentral real spectral parameter. -/
namespace ImbalancedChen.Part3.ActualCharacterScatteringReflection20261110

noncomputable section
open Complex UpperHalfPlane
open scoped UpperHalfPlane
open ActualCriticalCuspEvaluation20261110 ActualYoungCriticalD20261110
open PrimeCompletedChannelReflection20261026b CompletedActualEisensteinIdentity20261025a

private theorem reflected_part {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (h0 : s ≠ 0)
    (h1 : s ≠ 1) (z : ℍ) : completedPart χ⁻¹ (1-s) z = completedPart χ s z := by
  by_cases h : q = 1
  · simpa only [completedPart,if_pos h] using completedActual_reflection s h0 h1 z
  · simpa only [completedPart,if_neg h] using completed_character_reflection χ s z

/-- The scalar is fixed for every point and every oldform dilation in the
primitive character block. Its denominator is licensed at t ≠ 0 from the
actual Γ, Gauss and L factors. -/
theorem ordinary_critical_reflection {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {t : ℝ} (ht : t ≠ 0) (z : ℍ) :
    ordinary χ (criticalPoint t) z =
      (ordinaryScale χ (criticalPoint t)/ordinaryScale χ⁻¹ (criticalPoint (-t)))*
        ordinary χ⁻¹ (criticalPoint (-t)) z := by
  let s := criticalPoint t
  have h0 : s ≠ 0 := by
    intro e
    have H := congrArg Complex.re e
    norm_num [s,criticalPoint,Complex.mul_re] at H
  have h1 : s ≠ 1 := by
    intro e
    have H := congrArg Complex.re e
    norm_num [s,criticalPoint,Complex.mul_re] at H
  have hs : criticalPoint (-t) = 1-s := by dsimp [s,criticalPoint]; push_cast; ring
  have hr : completedPart χ⁻¹ (criticalPoint (-t)) z = completedPart χ s z := by
    rw [hs,reflected_part χ s h0 h1]
  have hnon := scale_nonzero_off_center χ⁻¹ (inverse_primitive χ hχ) (neg_ne_zero.mpr ht)
  rw [ordinary_factors,ordinary_factors,hr]
  dsimp only [s]
  field_simp [hnon]

end
end ImbalancedChen.Part3.ActualCharacterScatteringReflection20261110
