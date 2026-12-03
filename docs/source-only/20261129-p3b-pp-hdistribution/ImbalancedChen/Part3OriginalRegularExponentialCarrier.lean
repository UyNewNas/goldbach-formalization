import ImbalancedChen.Part3ActualPhysicalKNonzeroAnchor
import ImbalancedChen.Part3RealOrderKPositiveLaplace
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The half-order carrier of the actual regular pre-Kuznetsov test. -/
noncomputable section
namespace ImbalancedChen.Part3.ActualHalfOrderKWronskianSourceOnly
open Set MeasureTheory Filter
open scoped Topology
open _root_.ImbalancedChen.Part3.RealOrderKExceptionalSourceOnly

def halfKChange (u : ℝ) : ℝ := Real.sinh (u / 2)

theorem halfKChange_hasDerivAt (u : ℝ) :
    HasDerivAt halfKChange (Real.cosh (u / 2) / 2) u := by
  have h := (Real.hasDerivAt_sinh (u / 2)).comp u ((hasDerivAt_id u).div_const 2)
  change HasDerivAt (fun x : ℝ => Real.sinh (x / 2)) _ _
  simpa [Function.comp_def, div_eq_mul_inv] using h

theorem halfKChange_injOn : Set.InjOn halfKChange (Ioi (0 : ℝ)) := by
  intro x _hx y _hy hxy
  dsimp [halfKChange] at hxy
  have hdiv : x / 2 = y / 2 := Real.sinh_injective hxy
  linarith only [hdiv]

theorem halfKChange_image : halfKChange '' Ioi (0 : ℝ) = Ioi 0 := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact Real.sinh_pos_iff.mpr (div_pos hu (by norm_num))
  · intro hv
    refine ⟨2 * Real.arsinh v, mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr hv), ?_⟩
    simp [halfKChange]

def halfKGaussian (q v : ℝ) : ℝ :=
  2 * Real.exp (-q) * Real.exp (-(2 * q) * v ^ 2)

theorem cosh_eq_one_add_two_sinh_half_sq (u : ℝ) :
    Real.cosh u = 1 + 2 * Real.sinh (u / 2) ^ 2 := by
  have h := Real.cosh_two_mul (u / 2)
  rw [Real.cosh_sq] at h
  have heq : 2 * (u / 2) = u := by ring
  rw [heq] at h
  linarith only [h]

/-- The actual integrand is exactly the Gaussian pullback times its Jacobian. -/
theorem realOrderIntegrand_half_eq_jacobian (q u : ℝ) :
    realOrderIntegrand (1 / 2 : ℝ) q u =
      |Real.cosh (u / 2) / 2| • halfKGaussian q (halfKChange u) := by
  have hhalf : (1 / 2 : ℝ) * u = u / 2 := by ring
  have hexponent : -q * (1 + 2 * Real.sinh (u / 2) ^ 2) =
      -q + -(2 * q) * Real.sinh (u / 2) ^ 2 := by ring
  rw [realOrderIntegrand, _root_.RealOrderKExceptionalSourceOnly.realOrderIntegrand, hhalf, cosh_eq_one_add_two_sinh_half_sq, hexponent, Real.exp_add]
  simp only [halfKGaussian, halfKChange, smul_eq_mul,
    abs_of_pos (div_pos (Real.cosh_pos _) (by norm_num : (0 : ℝ) < 2))]
  ring

theorem halfKGaussian_integrable {q : ℝ} (hq : 0 < q) :
    IntegrableOn (halfKGaussian q) (Ioi (0 : ℝ)) := by
  exact ((integrable_exp_neg_mul_sq (mul_pos (by norm_num) hq)).const_mul
    (2 * Real.exp (-q))).integrableOn

/-- The half-order actual K integrand is integrable, even though this
order lies outside the earlier exceptional interval [−7/32,7/32]. -/
theorem realOrderIntegrand_half_integrable {q : ℝ} (hq : 0 < q) :
    IntegrableOn (realOrderIntegrand (1 / 2 : ℝ) q) (Ioi (0 : ℝ)) := by
  have hg : IntegrableOn (halfKGaussian q) (halfKChange '' Ioi (0 : ℝ)) := by
    rw [halfKChange_image]
    exact halfKGaussian_integrable hq
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _hu => (halfKChange_hasDerivAt u).hasDerivWithinAt)
    halfKChange_injOn (halfKGaussian q)).mp hg
  have heq : realOrderIntegrand (1 / 2 : ℝ) q =
      fun u => |Real.cosh (u / 2) / 2| • halfKGaussian q (halfKChange u) :=
    funext (realOrderIntegrand_half_eq_jacobian q)
  rw [heq]
  exact h

/-- Exact evaluation of the existing actual integral by a genuine
change of variables followed by the Gaussian half-line theorem. -/
theorem realOrderK_half_eq_gaussian_closedForm {q : ℝ} (_hq : 0 < q) :
    realOrderK (1 / 2 : ℝ) q = Real.sqrt (Real.pi / (2 * q)) * Real.exp (-q) := by
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _hu => (halfKChange_hasDerivAt u).hasDerivWithinAt)
    halfKChange_injOn (halfKGaussian q)
  rw [halfKChange_image] at hsub
  calc
    realOrderK (1 / 2 : ℝ) q =
        ∫ u in Ioi (0 : ℝ), |Real.cosh (u / 2) / 2| •
          halfKGaussian q (halfKChange u) := by
      unfold realOrderK
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (realOrderIntegrand_half_eq_jacobian q)
    _ = ∫ v in Ioi (0 : ℝ), halfKGaussian q v := hsub.symm
    _ = 2 * Real.exp (-q) * (Real.sqrt (Real.pi / (2 * q)) / 2) := by
      unfold halfKGaussian
      rw [integral_const_mul, integral_gaussian_Ioi]
    _ = Real.sqrt (Real.pi / (2 * q)) * Real.exp (-q) := by ring

def halfKNormalization : ℝ := Real.sqrt (Real.pi / 2)

theorem sqrt_halfK_scale_eq_rpow {q : ℝ} (hq : 0 < q) :
    Real.sqrt (Real.pi / (2 * q)) = halfKNormalization * q ^ (-1 / 2 : ℝ) := by
  have hr : q ^ (-1 / 2 : ℝ) = (Real.sqrt q)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hq.le,
      ← Real.sqrt_eq_rpow]
  rw [hr]
  have hdiv : Real.pi / (2 * q) = (Real.pi / 2) / q := by ring
  rw [hdiv, Real.sqrt_div (div_nonneg Real.pi_pos.le (by norm_num))]
  simp only [halfKNormalization, div_eq_mul_inv]

theorem realOrderK_half_eq_rpow {q : ℝ} (hq : 0 < q) :
    realOrderK (1 / 2 : ℝ) q = halfKNormalization * q ^ (-1 / 2 : ℝ) * Real.exp (-q) := by
  rw [realOrderK_half_eq_gaussian_closedForm hq, sqrt_halfK_scale_eq_rpow hq]

end ImbalancedChen.Part3.ActualHalfOrderKWronskianSourceOnly
end
