import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Arithmetic-only validation for the F029 extraction.
This file does not import or certify the archived rows, their whole-box
bounds, the actual policy, or the production module's dependency closure.
The variables stand for the original gap, residual bounds and coordinate
products; all inequalities needed from those suppliers stay explicit.
-/
namespace F029PointwiseArithmeticCheck

theorem row_bound_le_pointwise
    (d Ro Rn P Pbox : ℝ)
    (hRo : 0 < Ro) (hRn : 0 < Rn) (hP : 0 < P) (hPbox : P ≤ Pbox) :
    (4 / (Ro * Rn * Pbox)) * max 0 d ≤
      4 * max 0 d / (Ro * Rn * P) := by
  have hden : Ro * Rn * P ≤ Ro * Rn * Pbox :=
    mul_le_mul_of_nonneg_left hPbox (mul_pos hRo hRn).le
  have hnum : 0 ≤ 4 * max 0 d :=
    mul_nonneg (by norm_num) (le_max_left _ _)
  calc
    _ = 4 * max 0 d / (Ro * Rn * Pbox) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left hnum (mul_pos (mul_pos hRo hRn) hP) hden

theorem pointwise_le_actual
    (U5 M L S6 Ro Rn P : ℝ)
    (hstrict : U5 < M) (hparent : L ≤ U5) (hres : 0 < L - S6)
    (hRo : U5 - S6 ≤ Ro) (hRn : M - S6 ≤ Rn) (hP : 0 < P) :
    4 * max 0 (M - U5) / (Ro * Rn * P) ≤
      4 * (M - L) / ((L - S6) * (M - S6) * P) := by
  have ho : L - S6 ≤ Ro := (sub_le_sub_right hparent S6).trans hRo
  have hr : 0 < M - S6 :=
    hres.trans_le (sub_le_sub_right (hparent.trans hstrict.le) S6)
  have hden : (L - S6) * (M - S6) * P ≤ Ro * Rn * P :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul ho hRn hr.le (hres.le.trans ho)) hP.le
  have hd0 := mul_pos (mul_pos hres hr) hP
  have hnum : 0 ≤ 4 * (M - U5) := by linarith
  calc
    _ = 4 * (M - U5) / (Ro * Rn * P) := by
      simp only [max_eq_right (sub_nonneg.mpr hstrict.le)]
    _ ≤ 4 * (M - U5) / ((L - S6) * (M - S6) * P) :=
      div_le_div_of_nonneg_left hnum hd0 hden
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hd0.le

/-- Check the unchanged consumer's two comparisons compose. -/
example
    (U5 M L S6 Ro Rn P Pbox : ℝ)
    (hstrict : U5 < M) (hparent : L ≤ U5) (hres : 0 < L - S6)
    (hRo : U5 - S6 ≤ Ro) (hRn : M - S6 ≤ Rn)
    (hP : 0 < P) (hPbox : P ≤ Pbox) :
    (4 / (Ro * Rn * Pbox)) * max 0 (M - U5) ≤
      4 * (M - L) / ((L - S6) * (M - S6) * P) := by
  have ho : 0 < Ro :=
    hres.trans_le ((sub_le_sub_right hparent S6).trans hRo)
  have hn : 0 < Rn :=
    (hres.trans_le (sub_le_sub_right (hparent.trans hstrict.le) S6)).trans_le hRn
  exact (row_bound_le_pointwise (M - U5) Ro Rn P Pbox ho hn hP hPbox).trans
    (pointwise_le_actual U5 M L S6 Ro Rn P hstrict hparent hres hRo hRn hP)

end F029PointwiseArithmeticCheck

#print axioms F029PointwiseArithmeticCheck.row_bound_le_pointwise
#print axioms F029PointwiseArithmeticCheck.pointwise_le_actual
