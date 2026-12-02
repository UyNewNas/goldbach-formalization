import ImbalancedChen.Part3PrimitiveEisensteinInitialSeed
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Holomorphy of the original primitive sum on the initial half-plane,
using the actual real summability at two neighboring real exponents. -/
namespace ImbalancedChen.Part3.PrimitiveEisensteinParameterAnalytic
noncomputable section
open Complex Metric Set
open scoped UpperHalfPlane Topology
open RealEisensteinSeedConvergence

/-- The literal original primitive series is holomorphic on Re(s)>1. -/
theorem primitiveComplexEisenstein_analyticOnNhd (z : ℍ) :
    AnalyticOnNhd ℂ (fun s => primitiveComplexEisenstein s z) {s : ℂ | 1 < s.re} := by
  intro s hs
  have hs' : 1 < s.re := hs
  let r := (s.re - 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have ha : 1 < s.re - r := by dsimp [r]; linarith
  have hb : 1 < s.re + r := by dsimp [r]; linarith
  let u := fun v : PrimitivePair => seed (s.re - r) z v.1 + seed (s.re + r) z v.1
  have hu : Summable u := (primitiveSeed_summable _ ha z).add (primitiveSeed_summable _ hb z)
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' v : PrimitivePair, complexSeed z v w) (ball s r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu ?_ isOpen_ball ?_
    · intro v
      unfold complexSeed
      exact ((differentiable_id.mul_const (Real.log (positiveBase z v) : ℂ)).cexp).differentiableOn
    · intro v w hw
      have hnorm : ‖w - s‖ < r := by simpa only [mem_ball, dist_eq_norm] using hw
      have hre : |w.re - s.re| < r :=
        (by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w - s) :
          |w.re - s.re| ≤ ‖w - s‖).trans_lt hnorm
      have hlo : s.re - r ≤ w.re := by linarith [(abs_lt.mp hre).1]
      have hhi : w.re ≤ s.re + r := by linarith [(abs_lt.mp hre).2]
      rw [norm_complexSeed]
      dsimp [u]
      rw [← positiveBase_rpow_eq_seed, ← positiveBase_rpow_eq_seed]
      by_cases hl : positiveBase z v ≤ 1
      · exact (Real.rpow_le_rpow_of_exponent_ge (positiveBase_pos z v) hl hlo).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg (positiveBase_pos z v).le _))
      · exact (Real.rpow_le_rpow_of_exponent_le (lt_of_not_ge hl).le hhi).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg (positiveBase_pos z v).le _))
  exact (hd.const_mul (1 / 2 : ℂ)).analyticAt (ball_mem_nhds s hr)

end
end ImbalancedChen.Part3.PrimitiveEisensteinParameterAnalytic
