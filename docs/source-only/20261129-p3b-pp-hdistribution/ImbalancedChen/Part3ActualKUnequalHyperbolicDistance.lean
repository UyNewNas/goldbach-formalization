import ImbalancedChen.Part3ComplexOrderKTiltedFullLine
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-! The original unequal-argument K product on the full line. The
two tilted K integrals are sheared by a translation in the second
coordinate. -/
namespace ImbalancedChen.Part3.ActualKUnequalHyperbolicDistance20261026b
noncomputable section
open Set MeasureTheory Filter
open ComplexOrderKBridgeSourceOnly ComplexOrderKPositiveLaplace20261025a

def hyperbolicDistance (x y v : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cosh v)

theorem hyperbolicDistance_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (v : ℝ) :
    0 < hyperbolicDistance x y v := by
  unfold hyperbolicDistance
  exact Real.sqrt_pos.mpr (by positivity)

theorem hyperbolicDistance_neg (x y v : ℝ) :
    hyperbolicDistance x y (-v) = hyperbolicDistance x y v := by
  simp only [hyperbolicDistance, Real.cosh_neg]

def weightedDistanceKernel (ν : ℂ) (x y v : ℝ) : ℂ :=
  Complex.exp (-ν * (v : ℂ)) * complexOrderK 0 (hyperbolicDistance x y v)

private def shearedDensity (ν : ℂ) (x y u v : ℝ) : ℂ :=
  tiltedDensity ν x u * tiltedDensity (-ν) y (u+v)

private theorem cosh_translation {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (v : ℝ) :
    ∃ c : ℝ, ∀ u : ℝ, x * Real.cosh u + y * Real.cosh (u+v) =
      hyperbolicDistance x y v * Real.cosh (c+u) := by
  let P := x + y * Real.exp v
  let Q := x + y * Real.exp (-v)
  let R := hyperbolicDistance x y v
  have hP : 0 < P := by dsimp [P]; positivity
  have hR : 0 < R := hyperbolicDistance_pos hx hy v
  have hR2 : R^2 = P*Q := by
    unfold R hyperbolicDistance
    rw [Real.sq_sqrt (by positivity), Real.cosh_eq]
    have h := Real.exp_add v (-v)
    rw [add_neg_cancel, Real.exp_zero] at h
    dsimp [P,Q]
    linear_combination y^2 * h
  refine ⟨Real.log (P/R), ?_⟩
  have he : Real.exp (Real.log (P/R)) = P/R := Real.exp_log (div_pos hP hR)
  have hplus : R * Real.exp (Real.log (P/R)) = P := by rw [he]; field_simp
  have hminus : R * Real.exp (-Real.log (P/R)) = Q := by
    rw [Real.exp_neg, he]
    field_simp
    exact hR2
  intro u
  simp only [Real.cosh_eq, Real.exp_add, neg_add_rev]
  dsimp [P,Q] at hplus hminus
  linear_combination -(Real.exp u / 2)*hplus - (Real.exp (-u) / 2)*hminus

private theorem sheared_integrable (ν : ℂ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Integrable (Function.uncurry (shearedDensity ν x y))
      ((volume : Measure ℝ).prod volume) := by
  have X := tiltedDensity_integrable ν hx
  have Y := tiltedDensity_integrable (-ν) hy
  have hM : Measurable (Function.uncurry (shearedDensity ν x y)) := by
    unfold Function.uncurry shearedDensity tiltedDensity
    fun_prop
  refine (integrable_prod_iff hM.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact ae_of_all _ (fun u => by
      have J := Y.comp_add_left u
      exact J.const_mul (tiltedDensity ν x u))
  · apply (X.norm.mul_const (∫ v : ℝ, ‖tiltedDensity (-ν) y v‖)).congr
    filter_upwards with u
    simp only [Function.uncurry, shearedDensity, norm_mul, integral_const_mul]
    rw [integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (f := fun v : ℝ => ‖tiltedDensity (-ν) y v‖) u]

private theorem sheared_slice (ν : ℂ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (v : ℝ) :
    (∫ u : ℝ, shearedDensity ν x y u v) = 2 * weightedDistanceKernel ν x y v := by
  obtain ⟨c,hc⟩ := cosh_translation hx hy v
  have F (u : ℝ) : shearedDensity ν x y u v =
      Complex.exp (-ν * (v : ℂ)) * tiltedDensity 0 (hyperbolicDistance x y v) (c+u) := by
    simp only [shearedDensity, tiltedDensity, zero_mul, add_zero, ← Complex.exp_add]
    congr 1
    have h := congrArg (fun a : ℝ => (a : ℂ)) (hc u)
    push_cast at h ⊢
    linear_combination -h
  simp_rw [F]
  rw [integral_const_mul, integral_add_left_eq_self,
    tiltedDensity_integral 0 (hyperbolicDistance_pos hx hy v), weightedDistanceKernel]
  ring

theorem weightedDistanceKernel_integrable (ν : ℂ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    Integrable (weightedDistanceKernel ν x y) := by
  have H := (sheared_integrable ν hx hy).integral_prod_right
  refine (H.const_mul ((2:ℂ)⁻¹)).congr (ae_of_all _ (fun v => ?_))
  change (2:ℂ)⁻¹ * (∫ u : ℝ,shearedDensity ν x y u v) = _
  rw [sheared_slice ν hx hy]
  ring

theorem actual_K_unequal_distance_full_line (ν : ℂ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    complexOrderK ν x * complexOrderK ν y =
      (1 / 2 : ℂ) * ∫ v : ℝ, weightedDistanceKernel ν x y v := by
  have H := integral_integral_swap (sheared_integrable ν hx hy)
  have A : (∫ u : ℝ, ∫ v : ℝ, shearedDensity ν x y u v) =
      (∫ u : ℝ, tiltedDensity ν x u) * (∫ v : ℝ, tiltedDensity (-ν) y v) := by
    simp only [shearedDensity]
    simp_rw [integral_const_mul, integral_add_left_eq_self]
    rw [integral_mul_const]
  rw [A, tiltedDensity_integral ν hx, tiltedDensity_integral (-ν) hy,
    complexOrderK_even] at H
  simp_rw [sheared_slice ν hx hy] at H
  rw [integral_const_mul] at H
  linear_combination H / 4

end
end ImbalancedChen.Part3.ActualKUnequalHyperbolicDistance20261026b
