import ImbalancedChen.Part3RealEisensteinSeedConvergence
import ImbalancedChen.Part3ActualInitialPrincipalAutomorphy

/-! The literal complex primitive lattice seed and its absolute real
majorant on the original initial contour. -/

namespace ImbalancedChen.Part3.PrimitiveEisensteinParameterAnalytic

noncomputable section
open Complex UpperHalfPlane EisensteinSeries
open scoped UpperHalfPlane
open ImbalancedChen.Part3.RealEisensteinSeedConvergence

private theorem primitive_real_pair_nonzero (v : PrimitivePair) :
    (fun i : Fin 2 => (v.1 i : ℝ)) ≠ 0 := by
  intro h
  have h0r : (v.1 0 : ℝ) = 0 := congrFun h 0
  have h1r : (v.1 1 : ℝ) = 0 := congrFun h 1
  have h0 : v.1 0 = 0 := by exact_mod_cast h0r
  have h1 : v.1 1 = 0 := by exact_mod_cast h1r
  have hg : (v.1 0).gcd (v.1 1) = 1 := v.2.2
  simp [h0, h1] at hg

theorem positiveBase_pos (z : ℍ) (v : PrimitivePair) : 0 < positiveBase z v := by
  have hlin : (v.1 0 : ℂ) * (z : ℂ) + (v.1 1 : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_intCast] using
      UpperHalfPlane.linear_ne_zero z (primitive_real_pair_nonzero v)
  exact div_pos z.im_pos (sq_pos_of_pos (norm_pos_iff.mpr hlin))

/-- Exact bridge to the existing actual real seed, not a majorant-only
surrogate. -/
theorem positiveBase_rpow_eq_seed (t : ℝ) (z : ℍ) (v : PrimitivePair) :
    positiveBase z v ^ t = seed t z v.1 := by
  unfold positiveBase
  rw [Real.div_rpow z.im_pos.le (sq_nonneg _) t]
  have hpow : (‖(v.1 0 : ℂ) * (z : ℂ) + (v.1 1 : ℂ)‖ ^ 2) ^ t =
      ‖(v.1 0 : ℂ) * (z : ℂ) + (v.1 1 : ℂ)‖ ^ (2 * t) := by
    rw [← Real.rpow_natCast _ 2]
    exact (Real.rpow_mul (norm_nonneg ((v.1 0 : ℂ) * (z : ℂ) + (v.1 1 : ℂ))) 2 t).symm
  rw [hpow]
  exact (seed_eq_quotient t z v.1).symm

theorem norm_complexSeed (z : ℍ) (v : PrimitivePair) (s : ℂ) :
    ‖complexSeed z v s‖ = positiveBase z v ^ s.re := by
  rw [complexSeed, Complex.norm_exp, Real.rpow_def_of_pos (positiveBase_pos z v)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  congr 1
  ring

theorem complexSeed_ofReal (z : ℍ) (v : PrimitivePair) (t : ℝ) :
    complexSeed z v (t : ℂ) = (seed t z v.1 : ℂ) := by
  rw [← positiveBase_rpow_eq_seed t z v, Real.rpow_def_of_pos (positiveBase_pos z v)]
  simp only [complexSeed, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 2
  ring

/-- Absolute convergence of the actual complex seed at every Re(s)>1. -/
theorem complexSeed_summable (z : ℍ) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun v : PrimitivePair => complexSeed z v s) := by
  apply Summable.of_norm_bounded (primitiveSeed_summable s.re hs z)
  intro v
  exact ((norm_complexSeed z v s).trans (positiveBase_rpow_eq_seed s.re z v)).le

end
end ImbalancedChen.Part3.PrimitiveEisensteinParameterAnalytic
