import ImbalancedChen.Part3ImaginaryKContourRectangle
import ImbalancedChen.Part3ComplexOrderKPositiveFloor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The original contour shift and the zero-order tilted identity needed by
the actual opposite-sign K product. -/
namespace ImbalancedChen.Part3.ImaginaryKExponentialOrderBound20261025a

noncomputable section
open Complex Set MeasureTheory Filter
open scoped Topology
open ImaginaryKContourRectangle20261025a
open ComplexOrderKBridgeSourceOnly ComplexOrderKEntire20261025a

private theorem integrable_exp_neg_abs : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_Iic 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos hx, neg_neg]
  · refine (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]

theorem horizontal_integrable {q : ℝ} (hq : 0 < q) (tau height : ℝ)
    (hheight : |height| < Real.pi / 2) : Integrable (horizontal q tau height) := by
  have hc : 0 < q * Real.cos height := mul_pos hq (Real.cos_pos_of_mem_Ioo (abs_lt.mp hheight))
  let C := Real.exp (-tau * height) * Real.exp (2 * (0 + 1) ^ 2 / (q * Real.cos height))
  have hcont : Continuous (horizontal q tau height) := by
    unfold horizontal contourKernel
    fun_prop
  refine (integrable_exp_neg_abs.const_mul C).mono' hcont.aestronglyMeasurable (ae_of_all _ ?_)
  intro x
  rw [norm_horizontal, sub_eq_add_neg, Real.exp_add, ← neg_mul]
  have h := real_cosh_strip_envelope
    (a := q * Real.cos height) (q := q * Real.cos height) (R := 0) (x := 0)
    hc le_rfl (by simp) (abs_nonneg x)
  simp only [zero_mul, Real.cosh_zero, mul_one, Real.cosh_abs] at h
  have e : -q * Real.cosh x * Real.cos height = -(q * Real.cos height) * Real.cosh x := by ring
  rw [e]
  calc
    _ ≤ (Real.exp (2 * (0 + 1) ^ 2 / (q * Real.cos height)) * Real.exp (-|x|)) *
        Real.exp (-tau * height) := mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    _ = C * Real.exp (-|x|) := by dsimp [C]; ring

/-- The whole-line contour shift follows from the actual finite rectangle
and both vanishing vertical edges, with no shift-identity premise. -/
theorem horizontal_integral_eq_shift {q : ℝ} (hq : 0 < q) (tau height : ℝ)
    (hheight : |height| < Real.pi / 2) :
    (∫ x : ℝ, horizontal q tau 0 x) = ∫ x : ℝ, horizontal q tau height x := by
  have hbase := horizontal_integrable hq tau 0 (by simpa using half_pos Real.pi_pos)
  have hshift := horizontal_integrable hq tau height hheight
  have h0 := intervalIntegral_tendsto_integral hbase tendsto_neg_atTop_atBot tendsto_id
  have hh := intervalIntegral_tendsto_integral hshift tendsto_neg_atTop_atBot tendsto_id
  have hr := (tendsto_right_verticalEdge_zero hq tau height hheight).const_mul I
  have hl := (tendsto_left_verticalEdge_zero hq tau height hheight).const_mul I
  have hlim := ((h0.sub hh).add hr).sub hl
  have hz : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop
      (𝓝 ((∫ x : ℝ, horizontal q tau 0 x) - ∫ x : ℝ, horizontal q tau height x)) := by
    simpa only [id_eq, finite_rectangle_identity, mul_zero, add_zero, sub_zero] using hlim
  exact sub_eq_zero.mp (tendsto_nhds_unique hz tendsto_const_nhds)

/-- At order zero, the two halves of the unshifted contour give two
copies of the literal positive-axis K integral. -/
theorem horizontal_zero_order_integral {q : ℝ} (hq : 0 < q) :
    (∫ x : ℝ, horizontal q 0 0 x) = 2 * complexOrderK 0 q := by
  have hF := horizontal_integrable hq 0 0 (by simpa using half_pos Real.pi_pos)
  have evenF (x : ℝ) : horizontal q 0 0 (-x) = horizontal q 0 0 x := by
    simp [horizontal, contourKernel, Complex.cosh_neg]
  have hpos : (∫ x in Ioi (0 : ℝ), horizontal q 0 0 x) = complexOrderK 0 q := by
    unfold complexOrderK
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp [horizontal, contourKernel, complexOrderIntegrand, ← Complex.ofReal_cosh, Complex.ofReal_mul]
  calc
    _ = (∫ x in Iic (0 : ℝ), horizontal q 0 0 x) +
        ∫ x in Ioi (0 : ℝ), horizontal q 0 0 x :=
      (intervalIntegral.integral_Iic_add_Ioi hF.integrableOn hF.integrableOn).symm
    _ = (∫ x in Ioi (0 : ℝ), horizontal q 0 0 x) +
        ∫ x in Ioi (0 : ℝ), horizontal q 0 0 x := by
      congr 1
      simpa only [neg_zero, evenF] using (integral_comp_neg_Ioi (0 : ℝ) (horizontal q 0 0)).symm
    _ = _ := by rw [hpos, two_mul]

end
end ImbalancedChen.Part3.ImaginaryKExponentialOrderBound20261025a

namespace ImbalancedChen.Part3.ActualOppositeKProduct20261112

noncomputable section
open Complex MeasureTheory
open ComplexOrderKBridgeSourceOnly
open ImaginaryKContourRectangle20261025a ImaginaryKExponentialOrderBound20261025a

/-- The original oscillatory contour evaluation, written with its
positive imaginary phase expanded. -/
theorem tilted_zero {a : ℝ} (ha : 0<a) (b : ℝ) :
    (∫ v : ℝ, exp ((-a*Real.cosh v : ℝ) : ℂ)*Complex.exp (I * ((b * Real.sinh v : ℝ) : ℂ))) =
      2*complexOrderK 0 (Real.sqrt (a^2+b^2)) := by
  let R := Real.sqrt (a^2+b^2)
  let θ := Real.arctan (-b/a)
  have hR : 0<R := by dsimp [R]; positivity
  have hθ : |θ|<Real.pi/2 := abs_lt.mpr (Real.arctan_mem_Ioo _)
  have root : Real.sqrt (1+(-b/a)^2)=R/a := by
    have R2 : R^2=a^2+b^2 := Real.sq_sqrt (by positivity)
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg hR.le ha.le)).mp
    rw [Real.sq_sqrt (by positivity)]
    simp only [div_pow, R2]
    field_simp [ha.ne'] <;> ring
  have c : R*Real.cos θ=a := by
    rw [Real.cos_arctan,root]
    field_simp [ha.ne',hR.ne'] <;> ring
  have s : R*Real.sin θ= -b := by
    rw [Real.sin_arctan,root]
    field_simp [ha.ne',hR.ne'] <;> ring
  have eqn (v : ℝ) : exp ((-a*Real.cosh v : ℝ) : ℂ)*Complex.exp (I * ((b * Real.sinh v : ℝ) : ℂ)) = horizontal R 0 θ v := by
    rw [← exp_add]
    simp only [horizontal,contourKernel,Complex.ofReal_zero,zero_mul,add_zero,Complex.cosh_add,
      Complex.cosh_mul_I,Complex.sinh_mul_I,← Complex.ofReal_cosh,← Complex.ofReal_sinh,
      ← Complex.ofReal_cos,← Complex.ofReal_sin]
    have hc := congrArg (fun x : ℝ => (x : ℂ)) c
    have hs := congrArg (fun x : ℝ => (x : ℂ)) s
    push_cast at hc hs ⊢
    congr 1
    linear_combination hc * Complex.cosh (v : ℂ) + hs * Complex.sinh (v : ℂ) * I
  simp_rw [eqn]
  rw [← horizontal_integral_eq_shift hR 0 θ hθ,horizontal_zero_order_integral hR]

end
end ImbalancedChen.Part3.ActualOppositeKProduct20261112
