import ImbalancedChen.Part3ActualOppositeKZeroTilt
import ImbalancedChen.Part3ActualOppositeKPhase
import ImbalancedChen.Part3ActualKUnequalHyperbolicDistance
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The original oscillatory K product for the opposite-sign Bruhat orbit. -/
namespace ImbalancedChen.Part3.ActualOppositeKProduct20261112
noncomputable section
open Set Filter MeasureTheory Complex
open ComplexOrderKBridgeSourceOnly ComplexOrderKPositiveLaplace20261025a
open ActualKUnequalHyperbolicDistance20261026b

private theorem tilted_zero_osc {a : ℝ} (ha : 0<a) (b : ℝ) :
    (∫ v : ℝ, exp ((-a*Real.cosh v : ℝ) : ℂ)*oscillation b v) =
      2*complexOrderK 0 (Real.sqrt (a^2+b^2)) := by
  simpa only [oscillation] using (tilted_zero ha b)

private def joint (ν : ℂ) (c b : ℝ) (v r : ℝ) : ℂ :=
  oscillation b v*tiltedDensity (2*ν) (c*Real.cosh v) r

private theorem joint_integrable (ν : ℂ) {c : ℝ} (hc : 0<c) (b : ℝ) :
    Integrable (Function.uncurry (joint ν c b)) ((volume : Measure ℝ).prod volume) := by
  have h := (RealOrderKPositiveLaplace.tiltedCoshDensity_integrable 0 (half_pos hc)).mul_prod
    (RealOrderKPositiveLaplace.tiltedCoshDensity_integrable (2*ν.re) (half_pos hc))
  apply h.mono' (by
    have : Continuous (Function.uncurry (joint ν c b)) := by
      unfold Function.uncurry joint oscillation tiltedDensity
      fun_prop
    exact this.aestronglyMeasurable)
  apply ae_of_all
  rintro ⟨v,r⟩
  have hν : (2*ν).re = 2*ν.re := by norm_num [Complex.mul_re]
  simp only [Function.uncurry,joint,norm_mul,norm_oscillation,one_mul,tiltedDensity,Complex.norm_exp,
    Complex.add_re,Complex.ofReal_re,hν,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,
    zero_mul,RealOrderKPositiveLaplace.tiltedCoshDensity,
    add_zero,← Real.exp_add,Real.exp_le_exp]
  have V := Real.one_le_cosh v
  have W := Real.one_le_cosh r
  nlinarith [mul_nonneg hc.le (mul_nonneg (sub_nonneg.mpr V) (Real.cosh_pos r).le),
    mul_nonneg hc.le (mul_nonneg (sub_nonneg.mpr W) (Real.cosh_pos v).le)]

/-- The sign comes from the conjugation in the original N,M pairing.
No spectral growth bound or unspecified oscillatory integral enters. -/
theorem opposite_product (ν : ℂ) {A B : ℝ} (hA : 0<A) (hB : 0<B) :
    let c := 2*Real.sqrt (A*B)
    let f := fun v : ℝ => oscillation (A-B) v * complexOrderK (2*ν) (c*Real.cosh v)
    Integrable f ∧ (∫ v : ℝ,f v)=complexOrderK ν A*complexOrderK ν B := by
  let c := 2*Real.sqrt (A*B)
  have hc : 0<c := by dsimp [c]; positivity
  let J := joint ν c (A-B)
  have hJ := joint_integrable ν hc (A-B)
  have L (v : ℝ) : (∫ r : ℝ,J v r)=2*(oscillation (A-B) v*complexOrderK (2*ν) (c*Real.cosh v)) := by
    dsimp only [J,joint]
    rw [integral_const_mul,tiltedDensity_integral _ (mul_pos hc (Real.cosh_pos v))]
    ring
  have c2 : c^2=4*(A*B) := by
    dsimp only [c]
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hA.le hB.le)]
    ring
  have d (r : ℝ) : Real.sqrt ((c*Real.cosh r)^2+(A-B)^2)=hyperbolicDistance A B (-2*r) := by
    unfold hyperbolicDistance
    rw [show -2*r= -(2*r) by ring,Real.cosh_neg,Real.cosh_two_mul,mul_pow,c2]
    congr 1
    linear_combination 2*A*B*(Real.cosh_sq_sub_sinh_sq r)
  have R (r : ℝ) : (∫ v : ℝ,J v r)=2*weightedDistanceKernel ν A B (-2*r) := by
    have sep (v : ℝ) : J v r = exp ((2*ν)*(r : ℂ))*
        (exp ((-(c*Real.cosh r)*Real.cosh v : ℝ) : ℂ)*oscillation (A-B) v) := by
      simp only [J,joint,tiltedDensity,oscillation,← exp_add,Complex.ofReal_mul,Complex.ofReal_neg]
      congr 1
      ring
    simp_rw [sep]
    rw [integral_const_mul,tilted_zero_osc (mul_pos hc (Real.cosh_pos r)),d,weightedDistanceKernel]
    push_cast
    rw [show -ν*(-2*(r : ℂ))=(2*ν)*(r : ℂ) by ring]
    ring
  let f := fun v : ℝ => oscillation (A-B) v*complexOrderK (2*ν) (c*Real.cosh v)
  have hx : Integrable (fun v => 2*f v) := by
    simpa only [Function.uncurry,L,f,J] using hJ.integral_prod_left
  have I : Integrable f := by
    simpa only [show ∀ v,(2:ℂ)⁻¹*(2*f v)=f v by intro v; ring] using hx.const_mul ((2:ℂ)⁻¹)
  refine ⟨I,?_⟩
  have H := integral_integral_swap (f := J) hJ
  simp_rw [L,R] at H
  rw [integral_const_mul,integral_const_mul,Measure.integral_comp_mul_left (weightedDistanceKernel ν A B) (-2)]
    at H
  rw [actual_K_unequal_distance_full_line ν hA hB]
  norm_num [Complex.real_smul] at H
  change (∫ v : ℝ, f v) = (1/2 : ℂ) * ∫ v : ℝ, weightedDistanceKernel ν A B v
  exact H

end
end ImbalancedChen.Part3.ActualOppositeKProduct20261112
