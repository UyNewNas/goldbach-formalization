import ImbalancedChen.Part3Gamma0GeneralCuspUnitPeriod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! F041.M.pde: the exact complex derivative of the original
determinant-one normalized cusp map and its hyperbolic height factor.
This is the geometric factor of the conformal Laplacian calculation,
not yet the second-order chain rule for a nonholomorphic Maass function. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Matrix Matrix.SpecialLinearGroup Complex UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
open Gamma0GeneralCuspUnitPeriod20261025a

set_option backward.isDefEq.respectTransparency false in
theorem v4_normalizedScaling_mobius_deriv
    (N : ℕ) (hN : 0 < N) (g : SL(2,ℤ)) (z : ℍ) :
    let A := Matrix.SpecialLinearGroup.mapGL ℝ (normalizedScaling N hN g)
    HasDerivAt (fun w : ℂ => UpperHalfPlane.num A w / UpperHalfPlane.denom A w)
      (1 / (UpperHalfPlane.denom A z)^2) (z : ℂ) := by
  dsimp only
  let A := Matrix.SpecialLinearGroup.mapGL ℝ (normalizedScaling N hN g)
  change HasDerivAt (fun w : ℂ => UpperHalfPlane.num A w / UpperHalfPlane.denom A w)
    (1 / (UpperHalfPlane.denom A z)^2) (z : ℂ)
  have hn : HasDerivAt (UpperHalfPlane.num A) (A 0 0 : ℂ) (z : ℂ) := by
    unfold UpperHalfPlane.num
    have H := (((hasDerivAt_id (z : ℂ)).const_mul (A 0 0 : ℂ)).add_const
      (A 0 1 : ℂ))
    rw [mul_one] at H
    exact H
  have hd : HasDerivAt (UpperHalfPlane.denom A) (A 1 0 : ℂ) (z : ℂ) := by
    unfold UpperHalfPlane.denom
    have H := (((hasDerivAt_id (z : ℂ)).const_mul (A 1 0 : ℂ)).add_const
      (A 1 1 : ℂ))
    rw [mul_one] at H
    exact H
  have hdet : (A.det.val : ℝ) = 1 := by simp [A]
  have hdet' : (A 0 0 : ℂ) * (A 1 1 : ℂ) -
      (A 0 1 : ℂ) * (A 1 0 : ℂ) = 1 := by
    have h := hdet
    rw [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at h
    exact_mod_cast h
  have hnum : (A 0 0 : ℂ) * UpperHalfPlane.denom A z -
      UpperHalfPlane.num A z * (A 1 0 : ℂ) = 1 := by
    unfold UpperHalfPlane.num UpperHalfPlane.denom
    linear_combination hdet'
  have H := hn.div hd (UpperHalfPlane.denom_ne_zero A z)
  rw [hnum] at H
  exact H

theorem v4_normalizedScaling_height_deriv_norm
    (N : ℕ) (hN : 0 < N) (g : SL(2,ℤ)) (z : ℍ) :
    let A := Matrix.SpecialLinearGroup.mapGL ℝ (normalizedScaling N hN g)
    (normalizedScaling N hN g • z).im =
      z.im * ‖1 / (UpperHalfPlane.denom A z)^2‖ := by
  dsimp only
  let A := Matrix.SpecialLinearGroup.mapGL ℝ (normalizedScaling N hN g)
  change (A • z).im = z.im * ‖1 / (UpperHalfPlane.denom A z)^2‖
  have hdet : (A.det.val : ℝ) = 1 := by simp [A]
  rw [UpperHalfPlane.im_smul_eq_div_normSq, hdet, abs_one, one_mul,
    norm_div, norm_one, norm_pow, Complex.normSq_eq_norm_sq]
  ring

#print axioms v4_normalizedScaling_mobius_deriv
#print axioms v4_normalizedScaling_height_deriv_norm
end
end ImbalancedChen.Part3.M001
