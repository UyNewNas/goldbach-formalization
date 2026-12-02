import ImbalancedChen.Part3ComplexOrderKPositiveFloor

/-! The original positive-axis cosine-Laplace K kernel, at order 2it. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace ImbalancedChen.Part3.ImaginaryOrderKBesselSourceOnly

def kIntegrand (t q u : ℝ) : ℝ :=
  Real.exp (-q * Real.cosh u) * Real.cos (2*t*u)

/-- The integral realization of K_{2it}(q), used only for q>0. -/
def imaginaryOrderK (t q : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), kIntegrand t q u

lemma half_le_cosh (u : ℝ) : u/2 ≤ Real.cosh u := by
  rw [Real.cosh_eq]
  have h := Real.add_one_le_exp u
  have hp := Real.exp_pos (-u)
  linarith

/-- One majorant is valid for ALL real t and ALL q>=a>0. -/
lemma kIntegrand_norm_le {a q : ℝ} (ha : 0<a) (hq : a≤q)
    (t u : ℝ) :
    ‖kIntegrand t q u‖ ≤ Real.exp (-(a/2)*u) := by
  have h1 : a * Real.cosh u ≤ q * Real.cosh u :=
    mul_le_mul_of_nonneg_right hq (Real.cosh_pos u).le
  have h2 : a * (u/2) ≤ a * Real.cosh u :=
    mul_le_mul_of_nonneg_left (half_le_cosh u) ha.le
  calc
    ‖kIntegrand t q u‖ =
        Real.exp (-q * Real.cosh u) * |Real.cos (2*t*u)| := by
      simp only [kIntegrand, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-q * Real.cosh u) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ ≤ Real.exp (-(a/2)*u) := by
      rw [mul_one]
      apply Real.exp_le_exp.mpr
      nlinarith

lemma exponential_majorant_integrable {a : ℝ} (ha : 0<a) :
    IntegrableOn (fun u : ℝ => Real.exp (-(a/2)*u)) (Ioi 0) := by
  exact integrableOn_exp_mul_Ioi (by linarith : -(a/2)<0) 0

end ImbalancedChen.Part3.ImaginaryOrderKBesselSourceOnly

namespace ComplexOrderKBridgeSourceOnly

open ImbalancedChen.Part3.ImaginaryOrderKBesselSourceOnly

/-- Imaginary order `ν=2it` gives exactly the previously defined
`K_{2it}` cosine-Laplace integral. -/
theorem complexOrderK_imaginary (t q : ℝ) :
    complexOrderK (((2*t : ℝ) : ℂ) * Complex.I) q =
      (imaginaryOrderK t q : ℂ) := by
  have hpoint (u : ℝ) :
      complexOrderIntegrand (((2*t : ℝ) : ℂ) * Complex.I) q u =
        (kIntegrand t q u : ℂ) := by
    have hm : ((((2*t : ℝ) : ℂ) * Complex.I) * (u : ℂ)) =
        (((2*t*u : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    unfold complexOrderIntegrand kIntegrand
    rw [hm, Complex.cosh_mul_I, ← Complex.ofReal_cos]
    push_cast
    ring
  calc
    complexOrderK (((2*t : ℝ) : ℂ) * Complex.I) q =
        ∫ u in Ioi (0 : ℝ), (kIntegrand t q u : ℂ) := by
      unfold complexOrderK
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = (imaginaryOrderK t q : ℂ) := by
      rw [integral_complex_ofReal]
      rfl

end ComplexOrderKBridgeSourceOnly

namespace ImbalancedChen.Part3.ImaginaryOrderKExplicitMajorantSourceOnly

open ImaginaryOrderKBesselSourceOnly

/-- Evaluate the actual exponential majorant, rather than assuming its integral. -/
lemma exponential_majorant_integral {q : ℝ} (hq : 0 < q) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-(q/2)*u)) = 2/q := by
  rw [integral_exp_mul_Ioi (by linarith : -(q/2) < 0) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hq.ne']

/-- Uniform in all real t, including t=0, for all positive q. -/
theorem imaginaryOrderK_abs_le (t : ℝ) {q : ℝ} (hq : 0 < q) :
    |imaginaryOrderK t q| ≤ 2/q := by
  calc
    |imaginaryOrderK t q| =
        ‖∫ u in Ioi (0 : ℝ), kIntegrand t q u‖ := by
      rw [Real.norm_eq_abs]
      rfl
    _ ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-(q/2)*u) :=
      norm_integral_le_of_norm_le (exponential_majorant_integrable hq)
        (Filter.Eventually.of_forall (fun u => kIntegrand_norm_le hq le_rfl t u))
    _ = 2/q := exponential_majorant_integral hq

end ImbalancedChen.Part3.ImaginaryOrderKExplicitMajorantSourceOnly
end
