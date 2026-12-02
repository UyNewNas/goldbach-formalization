import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The literal complex-order K integral and the positive-argument
envelope needed to exchange the prescribed opposite-sign orbit series. -/
noncomputable section
open Set Filter MeasureTheory

namespace RealOrderKExceptionalSourceOnly

def realOrderIntegrand (α q u : ℝ) : ℝ :=
  Real.exp (-q * Real.cosh u) * Real.cosh (α * u)

end RealOrderKExceptionalSourceOnly

namespace ComplexOrderKBridgeSourceOnly
open RealOrderKExceptionalSourceOnly
def complexOrderIntegrand (ν : ℂ) (q u : ℝ) : ℂ :=
  (Real.exp (-q * Real.cosh u) : ℂ) * Complex.cosh (ν * (u : ℂ))

def complexOrderK (ν : ℂ) (q : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), complexOrderIntegrand ν q u

/-- A direct consequence of the exponential definition of complex cosh. -/
theorem norm_complex_cosh_le_real_cosh (z : ℂ) :
    ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  have ht : 2 * ‖Complex.cosh z‖ ≤
      Real.exp z.re + Real.exp (-z.re) := by
    calc
      2 * ‖Complex.cosh z‖ = ‖(2 : ℂ) * Complex.cosh z‖ := by simp
      _ = ‖Complex.exp z + Complex.exp (-z)‖ := by rw [Complex.two_cosh]
      _ ≤ ‖Complex.exp z‖ + ‖Complex.exp (-z)‖ := norm_add_le _ _
      _ = Real.exp z.re + Real.exp (-z.re) := by
        simp only [Complex.norm_exp, Complex.neg_re]
  rw [Real.cosh_eq]
  linarith

theorem complexOrderIntegrand_norm_le_real (ν : ℂ) (q u : ℝ) :
    ‖complexOrderIntegrand ν q u‖ ≤
      realOrderIntegrand ν.re q u := by
  have hcosh : ‖Complex.cosh (ν * (u : ℂ))‖ ≤
      Real.cosh (ν.re * u) := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] using
      norm_complex_cosh_le_real_cosh (ν * (u : ℂ))
  calc
    ‖complexOrderIntegrand ν q u‖ =
        Real.exp (-q * Real.cosh u) * ‖Complex.cosh (ν * (u : ℂ))‖ := by
      simp only [complexOrderIntegrand, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-q * Real.cosh u) * Real.cosh (ν.re * u) :=
      mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
    _ = realOrderIntegrand ν.re q u := rfl

end ComplexOrderKBridgeSourceOnly

namespace ImbalancedChen.Part3.ComplexOrderKEntire20261025a

private theorem quadratic_cosh_lower {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / 8 ≤ Real.cosh u := by
  have he := Real.add_one_le_exp (u / 2)
  have hb : 0 ≤ u / 2 + 1 := by linarith only [hu]
  have hs : (u / 2 + 1) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he)
      (add_nonneg (Real.exp_nonneg (u / 2)) hb)]
  have hexp : Real.exp u = (Real.exp (u / 2)) ^ 2 := by
    calc
      Real.exp u = Real.exp (u / 2 + u / 2) := by congr 1; ring
      _ = Real.exp (u / 2) * Real.exp (u / 2) := Real.exp_add _ _
      _ = (Real.exp (u / 2)) ^ 2 := by ring
  rw [Real.cosh_eq, hexp]
  nlinarith [Real.exp_pos (-u)]

/-- The order-strip growth is absorbed by the quadratic Laplace exponent. -/
theorem real_cosh_strip_envelope {a q R x u : ℝ}
    (ha : 0 < a) (hq : a ≤ q) (hx : |x| ≤ R) (hu : 0 ≤ u) :
    Real.exp (-q * Real.cosh u) * Real.cosh (x * u) ≤
      Real.exp (2 * (R + 1) ^ 2 / a) * Real.exp (-u) := by
  have hxP : x ≤ R := (le_abs_self x).trans hx
  have hxN : -x ≤ R := (neg_le_abs x).trans hx
  have hcosh : Real.cosh (x * u) ≤ Real.exp (R * u) := by
    have hp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxP hu)
    have hn : Real.exp (-(x * u)) ≤ Real.exp (R * u) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hxN hu]
    rw [Real.cosh_eq]
    linarith only [hp, hn]
  have hc := quadratic_cosh_lower hu
  have hqcosh := mul_le_mul_of_nonneg_right hq (Real.cosh_pos u).le
  have hcancel : a * (2 * (R + 1) ^ 2 / a) = 2 * (R + 1) ^ 2 := by
    field_simp [ha.ne']
  have hsq := sq_nonneg (a * u - 4 * (R + 1))
  have hcs : 0 ≤ a ^ 2 * (Real.cosh u - u ^ 2 / 8) :=
    mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hc)
  have hlinear : (R + 1) * u - 2 * (R + 1) ^ 2 / a ≤ a * Real.cosh u := by
    have hmul : 0 ≤ a * (a * Real.cosh u - (R + 1) * u +
        2 * (R + 1) ^ 2 / a) := by
      nlinarith only [hcs, hsq, hcancel]
    nlinarith only [hmul, ha]
  calc
    Real.exp (-q * Real.cosh u) * Real.cosh (x * u) ≤
        Real.exp (-q * Real.cosh u) * Real.exp (R * u) :=
      mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
    _ = Real.exp (-q * Real.cosh u + R * u) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 * (R + 1) ^ 2 / a - u) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hlinear, hqcosh]
    _ = Real.exp (2 * (R + 1) ^ 2 / a) * Real.exp (-u) := by
      rw [← Real.exp_add]
      congr 1

end ImbalancedChen.Part3.ComplexOrderKEntire20261025a

namespace ComplexOrderKBridgeSourceOnly
open RealOrderKExceptionalSourceOnly
open ImbalancedChen.Part3.ComplexOrderKEntire20261025a

theorem k_measurable (ν : ℂ) : Measurable (complexOrderK ν) := by
  have h : Continuous (Function.uncurry (complexOrderIntegrand ν)) := by
    unfold Function.uncurry complexOrderIntegrand
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right (ν := (volume : Measure ℝ).restrict (Ioi 0))).measurable

/-- The exact K integral has uniform exponential decay above a fixed
positive cutoff, for each complex order. -/
theorem norm_complexOrderK_le_exp_neg_half (ν : ℂ) {δ q : ℝ}
    (hδ : 0 < δ) (hq : δ ≤ q) :
    ‖complexOrderK ν q‖ ≤ Real.exp (2 * (|ν.re| + 1) ^ 2 / (δ / 2)) * Real.exp (-q / 2) := by
  let E := Real.exp (2 * (|ν.re| + 1) ^ 2 / (δ / 2))
  let D := E * Real.exp (-q / 2)
  have hexp : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi (0 : ℝ)) := by
    simpa only [neg_one_mul] using (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0)
  have hD : IntegrableOn (fun u : ℝ => D * Real.exp (-u)) (Ioi (0 : ℝ)) := hexp.const_mul D
  have hdom (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      ‖complexOrderIntegrand ν q u‖ ≤ D * Real.exp (-u) := by
    have hu0 : 0 < u := hu
    have hhalf := real_cosh_strip_envelope (a := δ / 2) (q := q / 2) (R := |ν.re|)
      (x := ν.re) (by positivity) (div_le_div_of_nonneg_right hq (by norm_num)) le_rfl hu0.le
    have hcosh : Real.exp (-(q / 2) * Real.cosh u) ≤ Real.exp (-q / 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [Real.one_le_cosh u, hδ, hq, mul_nonneg (show 0 ≤ q by linarith)
        (sub_nonneg.mpr (Real.one_le_cosh u))]
    calc
      _ ≤ realOrderIntegrand ν.re q u := complexOrderIntegrand_norm_le_real ν q u
      _ = Real.exp (-(q/2) * Real.cosh u) *
          (Real.exp (-(q/2) * Real.cosh u) * Real.cosh (ν.re * u)) := by
        unfold realOrderIntegrand
        rw [show -q * Real.cosh u = -(q/2) * Real.cosh u + -(q/2) * Real.cosh u by ring,
          Real.exp_add, mul_assoc]
      _ ≤ Real.exp (-q/2) * (E * Real.exp (-u)) :=
        mul_le_mul hcosh hhalf (by positivity) (Real.exp_pos _).le
      _ = _ := by dsimp [D]; ring
  have hc : Continuous (complexOrderIntegrand ν q) := by
    unfold complexOrderIntegrand
    fun_prop
  have hi : IntegrableOn (complexOrderIntegrand ν q) (Ioi (0 : ℝ)) :=
    hD.mono' hc.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono hdom)
  unfold complexOrderK
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono_ae hi.norm hD ((ae_restrict_mem measurableSet_Ioi).mono hdom)).trans_eq ?_
  rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

end ComplexOrderKBridgeSourceOnly

end
