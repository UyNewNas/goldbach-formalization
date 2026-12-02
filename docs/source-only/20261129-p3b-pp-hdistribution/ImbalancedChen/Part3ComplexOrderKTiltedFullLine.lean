import ImbalancedChen.Part3ComplexOrderKPositiveFloor
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The original full-line tilted K representation used in the unequal
argument product. -/

noncomputable section
open Set MeasureTheory Filter

namespace RealOrderKPositiveLaplace

def tiltedCoshDensity (α q u : ℝ) : ℝ := Real.exp (-q * Real.cosh u + α * u)

private theorem cosh_quadratic (u : ℝ) : u ^ 2 / 8 ≤ Real.cosh u := by
  have hu : 0 ≤ |u| := abs_nonneg u
  have he := Real.add_one_le_exp (|u| / 2)
  have hs : (|u| / 2 + 1) ^ 2 ≤ (Real.exp (|u| / 2)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he)
      (add_nonneg (Real.exp_nonneg (|u| / 2)) (by linarith : 0 ≤ |u| / 2 + 1))]
  have hexp : Real.exp |u| = (Real.exp (|u| / 2)) ^ 2 := by
    calc
      Real.exp |u| = Real.exp (|u| / 2 + |u| / 2) := by congr 1; ring
      _ = Real.exp (|u| / 2) * Real.exp (|u| / 2) := Real.exp_add _ _
      _ = _ := by ring
  have hcosh : |u| ^ 2 / 8 ≤ Real.cosh |u| := by
    rw [Real.cosh_eq, hexp]
    nlinarith [Real.exp_pos (-|u|)]
  simpa only [sq_abs, Real.cosh_abs] using hcosh

theorem tiltedCoshDensity_integrable (α : ℝ) {q : ℝ} (hq : 0 < q) :
    Integrable (tiltedCoshDensity α q) := by
  have hgC := integrable_cexp_quadratic
    (b := ((q / 8 : ℝ) : ℂ))
    (by simpa only [Complex.ofReal_re] using (div_pos hq (by norm_num : (0 : ℝ) < 8)))
    (α : ℂ) 0
  have hg : Integrable (fun u : ℝ => Real.exp (-(q / 8) * u ^ 2 + α * u)) := by
    convert hgC.re using 1
    funext u
    have h : -((q / 8 : ℝ) : ℂ) * (u : ℂ)^2 + (α : ℂ) * (u : ℂ) + 0 =
        ((-(q / 8) * u^2 + α * u : ℝ) : ℂ) := by push_cast; ring
    rw [h, ← Complex.ofReal_exp]
    rfl
  have hc : Continuous (tiltedCoshDensity α q) := by
    unfold tiltedCoshDensity
    fun_prop
  apply hg.mono' hc.aestronglyMeasurable
  filter_upwards [] with u
  change ‖Real.exp (-q * Real.cosh u + α * u)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_left (cosh_quadratic u) hq.le
  nlinarith only [hmul]

end RealOrderKPositiveLaplace

namespace ImbalancedChen.Part3.ComplexOrderKPositiveLaplace20261025a
open ComplexOrderKBridgeSourceOnly

def tiltedDensity (ν : ℂ) (q u : ℝ) : ℂ :=
  Complex.exp ((-q * Real.cosh u : ℝ) + ν * (u : ℂ))

theorem tiltedDensity_integrable (ν : ℂ) {q : ℝ} (hq : 0 < q) :
    Integrable (tiltedDensity ν q) := by
  have hc : Continuous (tiltedDensity ν q) := by unfold tiltedDensity; fun_prop
  apply (RealOrderKPositiveLaplace.tiltedCoshDensity_integrable ν.re hq).mono'
    hc.aestronglyMeasurable
  exact Eventually.of_forall (fun u => by
    simp [tiltedDensity, Complex.norm_exp, RealOrderKPositiveLaplace.tiltedCoshDensity])

theorem tiltedDensity_reflect (ν : ℂ) (q u : ℝ) :
    tiltedDensity ν q (-u) = tiltedDensity (-ν) q u := by
  unfold tiltedDensity
  rw [Real.cosh_neg, Complex.ofReal_neg]
  congr 1
  ring

theorem tiltedDensity_pair (ν : ℂ) (q u : ℝ) :
    tiltedDensity (-ν) q u + tiltedDensity ν q u = 2 * complexOrderIntegrand ν q u := by
  unfold tiltedDensity complexOrderIntegrand
  simp only [Complex.exp_add, ← Complex.ofReal_exp]
  rw [Complex.cosh]
  have hneg : -ν * (u : ℂ) = -(ν * (u : ℂ)) := by ring
  rw [hneg]
  ring

theorem tiltedDensity_integral (ν : ℂ) {q : ℝ} (hq : 0 < q) :
    (∫ u : ℝ, tiltedDensity ν q u) = 2 * complexOrderK ν q := by
  have hf := tiltedDensity_integrable ν hq
  have hn := tiltedDensity_integrable (-ν) hq
  calc
    _ = (∫ u in Iic (0 : ℝ), tiltedDensity ν q u) +
        ∫ u in Ioi (0 : ℝ), tiltedDensity ν q u :=
      (intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn).symm
    _ = (∫ u in Ioi (0 : ℝ), tiltedDensity (-ν) q u) +
        ∫ u in Ioi (0 : ℝ), tiltedDensity ν q u := by
      congr 1
      simpa only [neg_zero, tiltedDensity_reflect] using
        (integral_comp_neg_Ioi (0 : ℝ) (tiltedDensity ν q)).symm
    _ = ∫ u in Ioi (0 : ℝ), (tiltedDensity (-ν) q u + tiltedDensity ν q u) :=
      (integral_add hn.integrableOn hf.integrableOn).symm
    _ = _ := by
      simp_rw [tiltedDensity_pair]
      rw [integral_const_mul]
      rfl

theorem complexOrderK_even (ν : ℂ) (q : ℝ) : complexOrderK (-ν) q = complexOrderK ν q := by
  simp only [complexOrderK, complexOrderIntegrand, neg_mul, Complex.cosh_neg]

end ImbalancedChen.Part3.ComplexOrderKPositiveLaplace20261025a
end
