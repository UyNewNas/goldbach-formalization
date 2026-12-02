import ImbalancedChen.Part3ActualKAbelSmallArgumentBound
import ImbalancedChen.Part3ComplexOrderKTiltedFullLine

/-! The original exceptional power-log budget on the literal complex K
used by the opposite-sign Bessel transform. -/

namespace ImbalancedChen.Part3.ActualExceptionalLiteralK20261202
noncomputable section
open Set MeasureTheory
open RealOrderKExceptionalSourceOnly ComplexOrderKBridgeSourceOnly
open ComplexOrderKEntire20261025a ActualKAbelSmallArgumentBound20261026b

def theta : ℝ := 7 / 32

def logBudget (q : ℝ) : ℝ := 1 + Real.log 2 + max 0 (-Real.log q)

def kernelBudget (q alpha : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ theta * logBudget q * (1 + 1 / q) ^ |alpha| / (1 + q)

theorem logBudget_pos (q : ℝ) : 0 < logBudget q := by
  have hlog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  unfold logBudget
  linarith [le_max_left (0 : ℝ) (-Real.log q)]

theorem kernelBudget_nonneg {q : ℝ} (hq : 0 < q) (alpha : ℝ) :
    0 ≤ kernelBudget q alpha := by
  unfold kernelBudget
  exact div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (by norm_num) _)) (logBudget_pos q).le)
      (Real.rpow_nonneg (by positivity) _)) (by positivity)

private theorem abs_order (a q : ℝ) :
    complexOrderK ((|a| : ℝ) : ℂ) q = complexOrderK (a : ℂ) q := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha]
  · rw [abs_of_neg (lt_of_not_ge ha), Complex.ofReal_neg, ComplexOrderKPositiveLaplace20261025a.complexOrderK_even]

/-- The small-argument estimate includes `a = 0` with the original
logarithmic majorant. -/
theorem literalK_small_argument {a q : ℝ}
    (hq : 0 < q) (hqu : q ≤ 1) (ha : |a| ≤ theta) :
    ‖complexOrderK (a : ℂ) q‖ ≤ (2 / q) ^ |a| * (1 - Real.log (q / 2)) := by
  have ha1 : |a| ≤ (1 : ℝ) := by unfold theta at ha; linarith
  have hb := actual_normalized_K_small_argument_bound
    (ν := ((|a| : ℝ) : ℂ)) (abs_nonneg a) ha1 hq hqu
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (half_pos hq),
    Complex.ofReal_re, abs_order] at hb
  have hinverse : (2 / q) ^ |a| * (q / 2) ^ |a| = 1 := by
    rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 / q)
      (half_pos hq).le]
    have hc : (2 / q) * (q / 2) = 1 := by field_simp [hq.ne']
    rw [hc, Real.one_rpow]
  calc
    ‖complexOrderK (a : ℂ) q‖ =
        ((2 / q) ^ |a| * (q / 2) ^ |a|) * ‖complexOrderK (a : ℂ) q‖ := by
      rw [hinverse, one_mul]
    _ = (2 / q) ^ |a| * ((q / 2) ^ |a| * ‖complexOrderK (a : ℂ) q‖) := by ring
    _ ≤ (2 / q) ^ |a| * (1 - Real.log (q / 2)) :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (by positivity) _)

private theorem norm_eq_real_integral (a q : ℝ) :
    ‖complexOrderK (a : ℂ) q‖ = ∫ u in Ioi (0 : ℝ), realOrderIntegrand a q u := by
  have he : complexOrderIntegrand (a : ℂ) q = fun u => (realOrderIntegrand a q u : ℂ) := by
    funext u
    simp only [complexOrderIntegrand, realOrderIntegrand, Complex.ofReal_mul, Complex.ofReal_cosh]
  rw [complexOrderK, he]
  change ‖∫ u in Ioi (0 : ℝ), (realOrderIntegrand a q u : ℂ)‖ = _
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (integral_nonneg (fun _ =>
    mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le))

private theorem realKernel_integrable (a : ℝ) {q : ℝ} (hq : 0 < q) :
    IntegrableOn (realOrderIntegrand a q) (Ioi (0 : ℝ)) := by
  have hi : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi (0 : ℝ)) := by
    simpa only [neg_one_mul] using (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0)
  apply (hi.const_mul (Real.exp (2 * (|a| + 1) ^ 2 / q))).mono'
  · have h : Continuous (realOrderIntegrand a q) := by unfold realOrderIntegrand; fun_prop
    exact h.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    rw [realOrderIntegrand, Real.norm_of_nonneg (by positivity)]
    exact real_cosh_strip_envelope hq le_rfl le_rfl hu'.le

/-- The exact right-endpoint exponential shift at unit argument for a
real-order kernel. -/
theorem literalK_large_argument {a q : ℝ} (hq : 1 ≤ q) :
    ‖complexOrderK (a : ℂ) q‖ ≤ Real.exp (1 - q) * ‖complexOrderK (a : ℂ) 1‖ := by
  simp_rw [norm_eq_real_integral]
  rw [← integral_const_mul]
  apply integral_mono_ae (realKernel_integrable a (zero_lt_one.trans_le hq))
    ((realKernel_integrable a zero_lt_one).const_mul _)
  filter_upwards with u
  unfold realOrderIntegrand
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.cosh_pos _).le
  nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr (Real.one_le_cosh u))]

theorem exp_decay_le_two_div {q : ℝ} (hq : 1 ≤ q) :
    Real.exp (1 - q) ≤ 2 / (1 + q) := by
  have hlin : q ≤ Real.exp (q - 1) := by
    have h := Real.add_one_le_exp (q - 1)
    linarith
  have hprod : q * Real.exp (1 - q) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (1 - q)).le
    have he : Real.exp (q - 1) * Real.exp (1 - q) = 1 := by
      rw [← Real.exp_add, show q - 1 + (1 - q) = 0 by ring, Real.exp_zero]
    simpa only [he] using h
  have hsmall : Real.exp (1 - q) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  apply (le_div_iff₀ (by linarith : 0 < 1 + q)).mpr
  nlinarith only [hprod, hsmall]

theorem logBudget_of_small {q : ℝ} (hq : 0 < q) (hqu : q ≤ 1) :
    1 - Real.log (q / 2) = logBudget q := by
  have hl : Real.log q ≤ 0 := Real.log_nonpos hq.le hqu
  rw [Real.log_div hq.ne' (by norm_num), logBudget,
    max_eq_right (neg_nonneg.mpr hl)]
  ring

theorem logBudget_of_large {q : ℝ} (hq : 1 ≤ q) :
    logBudget q = 1 + Real.log 2 := by
  rw [logBudget, max_eq_left (neg_nonpos.mpr (Real.log_nonneg hq)), add_zero]

/-- One bound for every positive q. Its only q-growth at zero is the
actual order |alpha|, with a logarithmic factor uniform through alpha=0. -/
theorem literalK_global_budget {alpha q : ℝ}
    (hq : 0 < q) (halpha : |alpha| ≤ theta) :
    ‖complexOrderK (alpha : ℂ) q‖ ≤ kernelBudget q alpha := by
  have htwo : 0 ≤ (2 : ℝ) ^ theta := Real.rpow_nonneg (by norm_num) _
  have hlog : 0 ≤ logBudget q := (logBudget_pos q).le
  have hp : 0 ≤ (1 + 1 / q) ^ |alpha| := Real.rpow_nonneg (by positivity) _
  have hden : 0 < 1 + q := by positivity
  by_cases hqu : q ≤ 1
  · have hpower : (2 / q) ^ |alpha| ≤
        (2 : ℝ) ^ theta * (1 + 1 / q) ^ |alpha| := by
      calc
        (2 / q) ^ |alpha| ≤ (2 * (1 + 1 / q)) ^ |alpha| :=
          Real.rpow_le_rpow (by positivity) (by
            have hp : 0 ≤ 1 / q := by positivity
            rw [show 2 / q = 2 * (1 / q) by ring]
            linarith only [hp]) (abs_nonneg _)
        _ = (2 : ℝ) ^ |alpha| * (1 + 1 / q) ^ |alpha| :=
          Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ (2 : ℝ) ^ theta * (1 + 1 / q) ^ |alpha| :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) halpha) hp
    have hb : ‖complexOrderK (alpha : ℂ) q‖ ≤
        (2 : ℝ) ^ theta * logBudget q * (1 + 1 / q) ^ |alpha| := by
      calc
        _ ≤ (2 / q) ^ |alpha| * logBudget q := by
          simpa only [logBudget_of_small hq hqu] using
            literalK_small_argument hq hqu halpha
        _ ≤ ((2 : ℝ) ^ theta * (1 + 1 / q) ^ |alpha|) * logBudget q :=
          mul_le_mul_of_nonneg_right hpower hlog
        _ = _ := by ring
    apply hb.trans
    unfold kernelBudget
    apply (le_div_iff₀ hden).mpr
    have hn : 0 ≤ (2 : ℝ) ^ theta * logBudget q * (1 + 1 / q) ^ |alpha| :=
      mul_nonneg (mul_nonneg htwo hlog) hp
    nlinarith only [mul_le_mul_of_nonneg_left hqu hn]
  · have hq1 : 1 ≤ q := (lt_of_not_ge hqu).le
    have hb1 : ‖complexOrderK (alpha : ℂ) 1‖ ≤ (2 : ℝ) ^ theta * (1 + Real.log 2) := by
      have hb := literalK_small_argument (q := (1 : ℝ)) (by norm_num) le_rfl halpha
      have hl : 1 - Real.log ((1 : ℝ) / 2) = 1 + Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
        ring
      rw [hl, div_one] at hb
      exact hb.trans
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) halpha)
          (by have h := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith))
    have hp1 : 1 ≤ (1 + 1 / q) ^ |alpha| :=
      Real.one_le_rpow (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ 1 / q))
        (abs_nonneg _)
    calc
      ‖complexOrderK (alpha : ℂ) q‖ ≤ Real.exp (1 - q) * ‖complexOrderK (alpha : ℂ) 1‖ :=
        literalK_large_argument hq1
      _ ≤ Real.exp (1 - q) * ((2 : ℝ) ^ theta * (1 + Real.log 2)) :=
        mul_le_mul_of_nonneg_left hb1 (Real.exp_pos _).le
      _ ≤ (2 / (1 + q)) * ((2 : ℝ) ^ theta * (1 + Real.log 2)) :=
        mul_le_mul_of_nonneg_right (exp_decay_le_two_div hq1)
          (by rw [← logBudget_of_large hq1]; exact mul_nonneg htwo hlog)
      _ = 2 * (2 : ℝ) ^ theta * logBudget q / (1 + q) := by
        rw [logBudget_of_large hq1]
        ring
      _ ≤ kernelBudget q alpha := by
        unfold kernelBudget
        apply div_le_div_of_nonneg_right _ hden.le
        have hh := mul_le_mul_of_nonneg_left hp1
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) htwo) hlog)
        simpa only [mul_one] using hh

theorem logBudget_antitone {a q : ℝ} (ha : 0 < a) (haq : a ≤ q) :
    logBudget q ≤ logBudget a := by
  unfold logBudget
  exact add_le_add le_rfl (max_le_max le_rfl (neg_le_neg (Real.log_le_log ha haq)))

theorem kernelBudget_antitone {a q : ℝ} (ha : 0 < a) (haq : a ≤ q)
    (alpha : ℝ) : kernelBudget q alpha ≤ kernelBudget a alpha := by
  have hq := ha.trans_le haq
  have hl := logBudget_antitone ha haq
  have hp : (1 + 1 / q) ^ |alpha| ≤ (1 + 1 / a) ^ |alpha| := by
    apply Real.rpow_le_rpow (by positivity) _ (abs_nonneg _)
    have hh : 1 / q ≤ 1 / a := one_div_le_one_div_of_le ha haq
    linarith
  have hn : 2 * (2 : ℝ) ^ theta * logBudget q * (1 + 1 / q) ^ |alpha| ≤
      2 * (2 : ℝ) ^ theta * logBudget a * (1 + 1 / a) ^ |alpha| := by
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hl (by positivity)) hp (by positivity)
      (by have h := logBudget_pos a; positivity)
  unfold kernelBudget
  calc
    _ ≤ (2 * (2 : ℝ) ^ theta * logBudget a * (1 + 1 / a) ^ |alpha|) / (1 + q) :=
      div_le_div_of_nonneg_right hn (by positivity)
    _ ≤ _ := by
      have h := logBudget_pos a
      gcongr

end
end ImbalancedChen.Part3.ActualExceptionalLiteralK20261202
