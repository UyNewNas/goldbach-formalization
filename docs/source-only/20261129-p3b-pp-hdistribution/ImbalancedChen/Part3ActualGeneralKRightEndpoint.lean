import ImbalancedChen.Part3RealOrderKPositiveLaplace
import Mathlib.MeasureTheory.Function.L2Space

/-!
The right-endpoint inputs for the literal real-order K selection. The
positive-axis integral and logarithmic pullback are those used by the
native Maaß coefficient classification.
-/

noncomputable section
open Set MeasureTheory

namespace RealOrderKExceptionalSourceOnly

/-- The real-order realization of the original positive-axis integral. -/
def realOrderK (α q : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), realOrderIntegrand α q u

end RealOrderKExceptionalSourceOnly

namespace ComplexOrderKBridgeSourceOnly

open RealOrderKExceptionalSourceOnly

private theorem complexOrderIntegrand_real (α q u : ℝ) :
    complexOrderIntegrand (α : ℂ) q u = (realOrderIntegrand α q u : ℂ) := by
  simp only [complexOrderIntegrand, realOrderIntegrand, Complex.ofReal_mul,
    Complex.ofReal_cosh]

-- Reuse complexOrderK_real from the positive Laplace module. Its
-- namespaced realOrderK is definitionally the same integral as the
-- root realization above, so the original endpoint statements stay intact.

theorem realOrderIntegrand_integrable (α : ℝ) {q : ℝ} (hq : 0 < q) :
    IntegrableOn (realOrderIntegrand α q) (Ioi (0 : ℝ)) := by
  have h : Integrable (complexOrderIntegrand (α : ℂ) q)
      ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) := by
    simpa only [IntegrableOn, pow_zero, one_mul] using
      ImbalancedChen.Part3.ComplexOrderKEntire20261025a.complexOrderMoment_integrable
        0 (α : ℂ) hq
  refine h.re.congr (Filter.Eventually.of_forall fun u => ?_)
  change (complexOrderIntegrand (α : ℂ) q u).re = realOrderIntegrand α q u
  rw [complexOrderIntegrand_real, Complex.ofReal_re]

end ComplexOrderKBridgeSourceOnly

namespace ImbalancedChen.Part3.ComplexOrderKRadialRegularitySourceOnly

open ComplexOrderKBridgeSourceOnly

/-- The original K mode in logarithmic coordinates. -/
def radialK (nu : ℂ) (r : ℝ) : ℂ := complexOrderK nu (Real.exp r)

end ImbalancedChen.Part3.ComplexOrderKRadialRegularitySourceOnly

namespace ImbalancedChen.Part3.GeneralKRightEndpoint20261025a

open ComplexOrderKBridgeSourceOnly _root_.RealOrderKExceptionalSourceOnly
open ComplexOrderKRadialRegularitySourceOnly

theorem actualRealOrderK_pos (α : ℝ) {q : ℝ} (hq : 0 < q) : 0 < realOrderK α q := by
  have hc : Continuous (realOrderIntegrand α q) := by
    unfold realOrderIntegrand
    fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] realOrderIntegrand α q :=
    ae_of_all _ (fun u => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn
    (realOrderIntegrand_integrable α hq)).2
  have hopen : IsOpen (Function.support (realOrderIntegrand α q) ∩ Ioi (0 : ℝ)) :=
    hc.isOpen_support.inter isOpen_Ioi
  have hmem : (1 : ℝ) ∈ Function.support (realOrderIntegrand α q) ∩ Ioi 0 := by
    constructor
    · change realOrderIntegrand α q 1 ≠ 0
      exact (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).ne'
    · norm_num
  exact IsOpen.measure_pos volume hopen ⟨1, hmem⟩

theorem radialK_real_re_pos (α r : ℝ) : 0 < (radialK (α : ℂ) r).re := by
  simpa only [radialK, complexOrderK_real, Complex.ofReal_re,
    _root_.RealOrderKExceptionalSourceOnly.realOrderK,
    ImbalancedChen.Part3.RealOrderKExceptionalSourceOnly.realOrderK] using
    actualRealOrderK_pos α (Real.exp_pos r)

theorem radialK_real_im_zero (α r : ℝ) : (radialK (α : ℂ) r).im = 0 := by
  simp only [radialK, complexOrderK_real, Complex.ofReal_im]

/-- Actual (K_\nu(e^r)) belongs to the logarithmic right-tail (L^2)
space for every complex order. -/
theorem radialK_memLp_two_Ioi (ν : ℂ) :
    MemLp (radialK ν) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  let C := Real.exp (2 * (|ν.re| + 1) ^ 2 / ((1 : ℝ) / 2))
  have hm : Measurable (radialK ν) := (k_measurable ν).comp Real.continuous_exp.measurable
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  have he : IntegrableOn (fun r : ℝ => C ^ 2 * Real.exp (-r)) (Ioi 0) := by
    simpa only [IntegrableOn, neg_one_mul] using
      (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).const_mul (C ^ 2)
  apply he.mono' (hm.norm.pow_const (2 : ℕ)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hq : 1 ≤ Real.exp r := by simpa using Real.exp_le_exp.mpr hr.le
  have hb : ‖radialK ν r‖ ≤ C * Real.exp (-(r / 2)) := by
    apply (norm_complexOrderK_le_exp_neg_half ν (δ := 1) (by norm_num) hq).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp r])
  have hsq := pow_le_pow_left₀ (norm_nonneg (radialK ν r)) hb 2
  have hexp : (Real.exp (-(r / 2))) ^ 2 = Real.exp (-r) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [mul_pow, hexp] at hsq
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖radialK ν r‖)] using hsq

end ImbalancedChen.Part3.GeneralKRightEndpoint20261025a
