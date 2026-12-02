import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The directional derivatives along the two real coordinates, used for
the mixed derivatives of the original log tiles. -/
namespace ImbalancedChen.Part3.ProductConvolutionSecondDerivatives20261026a
noncomputable section
open scoped ContDiff

abbrev Plane := ℝ × ℝ
def xDirection : Plane := (1, 0)
def yDirection : Plane := (0, 1)

def directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Plane) (f : Plane → F) (p : Plane) : F := fderiv ℝ f p v

theorem directional_cinfty {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → F} (hf : ContDiff ℝ ∞ f) (v : Plane) :
    ContDiff ℝ ∞ (directional v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem directional_x_eq_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → F} (hf : ContDiff ℝ ∞ f) (p : Plane) :
    directional xDirection f p = deriv (fun t : ℝ => f (t, p.2)) p.1 := by
  have h := ((hf.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  simpa only [directional, xDirection, Function.comp_def, id_eq] using h.deriv.symm

theorem directional_y_eq_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → F} (hf : ContDiff ℝ ∞ f) (p : Plane) :
    directional yDirection f p = deriv (fun t : ℝ => f (p.1, t)) p.2 := by
  have h := ((hf.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  simpa only [directional, yDirection, Function.comp_def, id_eq] using h.deriv.symm

theorem second_x_eq_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Plane → F} (hf : ContDiff ℝ ∞ f) (p : Plane) :
    directional xDirection (directional xDirection f) p =
      deriv (deriv (fun t : ℝ => f (t, p.2))) p.1 := by
  have hfun : deriv (fun t : ℝ => f (t, p.2)) =
      fun t => directional xDirection f (t, p.2) := by
    funext t
    exact (directional_x_eq_slice hf (t, p.2)).symm
  rw [hfun]
  exact directional_x_eq_slice (directional_cinfty hf xDirection) p

end
end ImbalancedChen.Part3.ProductConvolutionSecondDerivatives20261026a
