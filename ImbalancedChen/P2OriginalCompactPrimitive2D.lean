import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! Two inner-integral identities needed for the original compact third
integral, after choosing an affine minorant of the original cap. No
new sieve-function or numerical-bound hypothesis is introduced. -/

namespace ImbalancedChen.P2OriginalCompactPrimitive2D

open Set MeasureTheory

theorem compact_inner_reciprocal_substitution
    (f : ℝ → ℝ) (hf : Continuous f)
    {l h : ℝ} (hl : 0 < l) (hlh : l ≤ h) (A C : ℝ) :
    (∫ z in l..h, f (A / z + C) / z^2) =
      ∫ r in h⁻¹..l⁻¹, f (A * r + C) := by
  have hne : ∀ z ∈ uIcc l h, z ≠ 0 := by
    intro z hz
    rw [uIcc_of_le hlh] at hz
    exact ne_of_gt (hl.trans_le hz.1)
  have hd : ∀ z ∈ uIcc l h,
      HasDerivAt (fun r : ℝ => r⁻¹) (-(z^2)⁻¹) z := by
    intro z hz
    exact hasDerivAt_inv (hne z hz)
  have hc : ContinuousOn (fun z : ℝ => -(z^2)⁻¹) (uIcc l h) :=
    ((continuous_id.pow 2).continuousOn.inv₀
      (fun z hz => pow_ne_zero 2 (hne z hz))).neg
  have hg : Continuous (fun r : ℝ => f (A*r+C)) :=
    hf.comp ((continuous_const.mul continuous_id).add continuous_const)
  have hh := intervalIntegral.integral_comp_mul_deriv hd hc hg
  have he : -(∫ z in l..h, f (A / z + C) / z^2) =
      ∫ r in l⁻¹..h⁻¹, f (A*r+C) := by
    simpa only [Function.comp_apply, mul_neg, ← div_eq_mul_inv,
      intervalIntegral.integral_neg] using hh
  calc
    _ = -(∫ r in l⁻¹..h⁻¹, f (A*r+C)) := neg_eq_iff_eq_neg.mp he
    _ = _ := (intervalIntegral.integral_symm (μ := volume) (f := fun r => f (A*r+C)) l⁻¹ h⁻¹).symm

theorem compact_inner_affine_primitive
    (f : ℝ → ℝ) (hf : Continuous f) (l h A C : ℝ) (hA : A ≠ 0) :
    (∫ r in l..h, f (A*r+C)) =
      ((∫ s in 2..(A*h+C), f s) - (∫ s in 2..(A*l+C), f s)) / A := by
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 2 (A*l+C))
    (hf.intervalIntegrable (μ := volume) (A*l+C) (A*h+C))
  rw [intervalIntegral.integral_comp_mul_add f hA]
  rw [show (∫ s in A*l+C..A*h+C, f s) =
      (∫ s in 2..A*h+C, f s) - (∫ s in 2..A*l+C, f s) by linarith only [ha]]
  simp [div_eq_mul_inv, mul_comm]

end ImbalancedChen.P2OriginalCompactPrimitive2D

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2D.compact_inner_reciprocal_substitution
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2D.compact_inner_affine_primitive
