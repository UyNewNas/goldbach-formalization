import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! F041.M.pde: second-order real chain rule on the complex chart.
The outer function is real-C², NOT assumed holomorphic. The inner
coordinate change is complex analytic. The two second-direction terms
of the inner map cancel, and its derivative rotates/scales the real
Hessian trace. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set Filter Complex
open scoped Topology Laplacian
open InnerProductSpace

private theorem v4_hessian_trace_complex_mul
    (H : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℂ) (a : ℂ) :
    H a a + H (a * I) (a * I) =
      ‖a‖^2 • (H 1 1 + H I I) := by
  have ha : a = a.re • (1 : ℂ) + a.im • I := by
    apply Complex.ext
    · simp [Complex.real_smul]
    · simp [Complex.real_smul]
  have hai : a * I = (-a.im) • (1 : ℂ) + a.re • I := by
    apply Complex.ext
    · simp [Complex.real_smul]
    · simp [Complex.real_smul]
  conv_lhs =>
    rw [hai]
    lhs
    rw [ha]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_add, smul_smul]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

private theorem v4_second_direction_comp
    {f g : ℂ → ℂ} {S T : Set ℂ} {z : ℂ}
    (hS : IsOpen S) (hT : IsOpen T) (hz : z ∈ S)
    (hgT : MapsTo g S T)
    (hf : ContDiffOn ℝ 2 f T) (hg : ContDiffOn ℝ 2 g S)
    (v : ℂ) :
    bilinearIteratedFDerivTwo ℝ (f ∘ g) z v v =
      bilinearIteratedFDerivTwo ℝ f (g z) (fderiv ℝ g z v) (fderiv ℝ g z v) +
        fderiv ℝ f (g z) (bilinearIteratedFDerivTwo ℝ g z v v) := by
  have hf1 : DifferentiableOn ℝ f T := hf.differentiableOn (by norm_num)
  have hg1 : DifferentiableOn ℝ g S := hg.differentiableOn (by norm_num)
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) (g z) :=
    ((hf.fderiv_of_isOpen hT (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hT.mem_nhds (hgT hz))
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_of_isOpen hS (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hS.mem_nhds hz)
  have hgz := hg1.differentiableAt (hS.mem_nhds hz)
  have hnear : (fun w => fderiv ℝ (f ∘ g) w v) =ᶠ[𝓝 z]
      (fun w => fderiv ℝ f (g w) (fderiv ℝ g w v)) := by
    filter_upwards [hS.mem_nhds hz] with w hw
    rw [fderiv_comp w (hf1.differentiableAt (hT.mem_nhds (hgT hw)))
      (hg1.differentiableAt (hS.mem_nhds hw))]
    rfl
  have A := hf2.hasFDerivAt.comp z hgz.hasFDerivAt
  have B := hg2.hasFDerivAt.clm_apply
    (hasFDerivAt_const (x := z) v)
  have C := (A.clm_apply B).congr_of_eventuallyEq hnear
  have D := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) C.fderiv
  have hleft : fderiv ℝ (fun w => fderiv ℝ (f ∘ g) w v) z v =
      bilinearIteratedFDerivTwo ℝ (f ∘ g) z v v := by
    have hD : DifferentiableAt ℝ (fderiv ℝ (f ∘ g)) z :=
      (((hf.comp hg hgT).fderiv_of_isOpen hS (m := 1) (by norm_num)).differentiableOn
        (by norm_num)).differentiableAt (hS.mem_nhds hz)
    rw [fderiv_clm_apply hD (differentiableAt_const v)]
    simp [bilinearIteratedFDerivTwo]
  rw [hleft] at D
  simpa [bilinearIteratedFDerivTwo, add_comm] using D

/-- Conformal Laplacian identity for the actual analytic coordinate change,
with no holomorphicity requirement on the Maass eigenfunction. -/
theorem v4_real_laplacian_comp_analytic
    {f g : ℂ → ℂ} {S T : Set ℂ} {z : ℂ}
    (hS : IsOpen S) (hT : IsOpen T) (hz : z ∈ S) (hgT : MapsTo g S T)
    (hf : ContDiffOn ℝ 2 f T) (hg : ContDiffOn ℂ 2 g S) :
    Δ (f ∘ g) z = ‖deriv g z‖^2 • Δ f (g z) := by
  have hgR : ContDiffOn ℝ 2 g S := hg.restrict_scalars ℝ
  have hd := (hg.differentiableOn (by norm_num)).differentiableAt
    (hS.mem_nhds hz)
  have hderiv (v : ℂ) : fderiv ℝ g z v = deriv g z * v := by
    rw [hd.hasDerivAt.hasFDerivAt.restrictScalars (𝕜 := ℝ) |>.fderiv]
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  have hh := ((hg z hz).contDiffAt (hS.mem_nhds hz)).harmonicAt
  have hzero : Δ g z = 0 := hh.2.self_of_nhds
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,
    ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv] at hzero ⊢
  rw [v4_second_direction_comp hS hT hz hgT hf hgR 1,
    v4_second_direction_comp hS hT hz hgT hf hgR I,
    hderiv, hderiv, mul_one]
  rw [add_add_add_comm, ← map_add, hzero, map_zero, add_zero]
  exact v4_hessian_trace_complex_mul (bilinearIteratedFDerivTwo ℝ f (g z)) (deriv g z)

/-- The hyperbolic Maass operator is preserved by a holomorphic chart change
whose imaginary height scales by the modulus of its complex derivative. -/
theorem v4_hyperbolic_laplacian_comp_analytic
    {f g : ℂ → ℂ} {S T : Set ℂ} {z : ℂ} {lambda : ℂ}
    (hS : IsOpen S) (hT : IsOpen T) (hz : z ∈ S)
    (hgT : MapsTo g S T)
    (hf : ContDiffOn ℝ 2 f T) (hg : ContDiffOn ℂ 2 g S)
    (hheight : (g z).im = z.im * ‖deriv g z‖)
    (hPDE : ∀ w ∈ T, -((w.im : ℂ)^2) * Δ f w = lambda * f w) :
    -((z.im : ℂ)^2) * Δ (f ∘ g) z = lambda * (f ∘ g) z := by
  have hlap := v4_real_laplacian_comp_analytic hS hT hz hgT hf hg
  have hPDE' := hPDE (g z) (hgT hz)
  have hscale :
      (z.im : ℂ)^2 * (‖deriv g z‖^2 • Δ f (g z)) =
        ((g z).im : ℂ)^2 * Δ f (g z) := by
    rw [Complex.real_smul]
    simp only [← Complex.ofReal_pow]
    calc
      _ = ((z.im^2 : ℝ) : ℂ) * ((‖deriv g z‖^2 : ℝ) : ℂ) * Δ f (g z) := by ring
      _ = ((z.im^2 * ‖deriv g z‖^2 : ℝ) : ℂ) * Δ f (g z) := by
        rw [← Complex.ofReal_mul]
      _ = ((g z).im^2 : ℝ) * Δ f (g z) := by
        have hreal : z.im^2 * ‖deriv g z‖^2 = (g z).im^2 := by
          rw [hheight]
          ring
        exact congrArg (fun r : ℝ => (r : ℂ) * Δ f (g z)) hreal
  calc
    -((z.im : ℂ)^2) * Δ (f ∘ g) z =
        -((z.im : ℂ)^2) * (‖deriv g z‖^2 • Δ f (g z)) := by rw [hlap]
    _ = -((z.im : ℂ)^2 * (‖deriv g z‖^2 • Δ f (g z))) := by ring
    _ = -(((g z).im : ℂ)^2 * Δ f (g z)) := by rw [hscale]
    _ = lambda * f (g z) := by simpa only [neg_mul] using hPDE'
    _ = lambda * (f ∘ g) z := by rfl

#print axioms v4_real_laplacian_comp_analytic
#print axioms v4_hyperbolic_laplacian_comp_analytic
end
end ImbalancedChen.Part3.M001
