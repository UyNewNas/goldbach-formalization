import ImbalancedChen.Part3Gamma0ActualCusps
import Mathlib.NumberTheory.Modular
import Mathlib.Tactic

/-! The oriented integral bottom-row classification used in cusp arithmetic. -/

namespace ImbalancedChen.Part3.Gamma0ParabolicBottomRow20261025a

noncomputable section

open Matrix Matrix.SpecialLinearGroup MatrixGroups
open scoped MatrixGroups ModularGroup UpperHalfPlane
open ImbalancedChen.Part3.Gamma0ActualCuspsSourceOnly

/-- The literal oriented bottom row of an actual integral SL2 matrix. -/
def bottomRow (g : SL(2, ℤ)) : Fin 2 → ℤ := fun j => g 1 j

/-- The determinant supplies an explicit primitive-row Bezout certificate. -/
theorem bottomRow_bezout (g : SL(2, ℤ)) :
    ∃ u v : ℤ, u * bottomRow g 0 + v * bottomRow g 1 = 1 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.det_coe
  refine ⟨-(g 0 1), g 0 0, ?_⟩
  change -(g 0 1) * g 1 0 + g 0 0 * g 1 1 = 1
  linear_combination hdet

theorem bottomRow_left_translation (k : ℤ) (g : SL(2, ℤ)) :
    bottomRow (ModularGroup.T ^ k * g) = bottomRow g := by
  funext j
  fin_cases j <;> simp [bottomRow]

theorem bottomRow_neg (g : SL(2, ℤ)) : bottomRow (-g) = -bottomRow g := by
  funext j
  simp [bottomRow]

/-- Exact oriented-row classification. The translation parameter is the
upper-right entry of the actual relative matrix h*g^-1. -/
theorem bottomRow_eq_iff_left_translation (g h : SL(2, ℤ)) :
    bottomRow h = bottomRow g ↔
      ∃ k : ℤ, h = ModularGroup.T ^ k * g := by
  constructor
  · intro hrow
    have hc : h 1 0 = g 1 0 := congrFun hrow 0
    have hd : h 1 1 = g 1 1 := congrFun hrow 1
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using g.det_coe
    let a : SL(2, ℤ) := h * g⁻¹
    have hi00 : (g⁻¹) 0 0 = g 1 1 := by
      rw [SL2_inv_expl]
      rfl
    have hi10 : (g⁻¹) 1 0 = -g 1 0 := by
      rw [SL2_inv_expl]
      rfl
    have hi01 : (g⁻¹) 0 1 = -g 0 1 := by
      rw [SL2_inv_expl]
      rfl
    have hi11 : (g⁻¹) 1 1 = g 0 0 := by
      rw [SL2_inv_expl]
      rfl
    have ha10 : a 1 0 = 0 := by
      change ((h.1 * (g⁻¹).1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = 0
      rw [(Matrix.two_mul_expl h.1 (g⁻¹).1).2.2.1]
      change h 1 0 * (g⁻¹) 0 0 + h 1 1 * (g⁻¹) 1 0 = 0
      rw [hi00, hi10, hc, hd]
      ring
    have ha11 : a 1 1 = 1 := by
      change ((h.1 * (g⁻¹).1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = 1
      rw [(Matrix.two_mul_expl h.1 (g⁻¹).1).2.2.2]
      change h 1 0 * (g⁻¹) 0 1 + h 1 1 * (g⁻¹) 1 1 = 1
      rw [hi01, hi11, hc, hd]
      linear_combination hdet
    have ha00 : a 0 0 = 1 := by
      have hda := a.det_coe
      simpa only [Matrix.det_fin_two, ha10, ha11, mul_one,
        mul_zero, sub_zero] using hda
    have ha : a = ModularGroup.T ^ (a 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ModularGroup.coe_T_zpow, ha00, ha10, ha11]
    refine ⟨a 0 1, ?_⟩
    calc
      h = (h * g⁻¹) * g := by group
      _ = a * g := rfl
      _ = ModularGroup.T ^ (a 0 1) * g := congrArg (fun m : SL(2, ℤ) => m * g) ha
  · rintro ⟨k, rfl⟩
    exact bottomRow_left_translation k g

end
end ImbalancedChen.Part3.Gamma0ParabolicBottomRow20261025a
