import ImbalancedChen.CurrentChenP5U6CausalLevelGeometry
import ImbalancedChen.P2ContinuousSieveRational

/-! Directed lower bound for the nonenhanced ordinary kernel in F084. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

open OriginalU2CoupledRecurrenceSourceOnly
open P2ContinuousSieveRational (logLower log_bounds)

/-- On the nonenhanced branch the admitted ordinary numerator is in the
first logarithmic strip at the original physical residual. -/
theorem nonEnhanced_ordinary_numerator_eq_log {x : Point}
    (hx : x ∈ currentChenUpsilon6LogRectangle) (ht : VariableEnvelope.mu ≤ x 1)
    (hs : 2 ≤ argument x) : L (argument x) = Real.log (argument x - 1) := by
  apply L_eq_log hs
  have hu := (mem_currentChenUpsilon6LogRectangle.mp hx).1
  unfold argument
  rw [div_le_iff₀ (by norm_num [a] : 0 < a), residual_nonEnhanced ht]
  dsimp [VariableEnvelope.mu] at ht
  dsimp [a]
  linarith only [hu, ht]

/-- A lower profile corner and upper product-denominator corners bound
the actual ordinary contribution on a nonenhanced F084 cell. -/
theorem nonEnhanced_ordinary_kernel_ge {x : Point}
    (hx : x ∈ currentChenUpsilon6LogRectangle) (ht : VariableEnvelope.mu ≤ x 1)
    (hs : 2 ≤ argument x) (n : ℕ) {q : ℚ} (hq : 2 ≤ q)
    (hqle : (q : ℝ) ≤ argument x) {rHi uHi tHi : ℝ}
    (hrHi : residual x ≤ rHi) (huHi : x 0 ≤ uHi) (htHi : x 1 ≤ tHi) :
    4 * (logLower n q : ℝ) / (rHi * uHi * tHi) ≤
      4 * L (argument x) / (residual x * x 0 * x 1) := by
  have hlog := (log_bounds n q hq).1.trans
    (Real.log_le_log (by exact_mod_cast (show (0 : ℚ) < q - 1 by linarith only [hq]))
      (sub_le_sub_right hqle 1))
  rw [nonEnhanced_ordinary_numerator_eq_log hx ht hs]
  have ha : 0 < a := by norm_num [a]
  have hr : 0 < residual x := (mul_pos (by norm_num) ha).trans_le ((le_div_iff₀ ha).mp hs)
  have coords := mem_currentChenUpsilon6LogRectangle.mp hx
  have hu : 0 < x 0 := lt_of_lt_of_le (by norm_num) coords.1
  have ht' : 0 < x 1 := lt_of_lt_of_le (by norm_num) coords.2.2.1
  have hden := mul_pos (mul_pos hr hu) ht'
  have hdenLe : residual x * x 0 * x 1 ≤ rHi * uHi * tHi :=
    mul_le_mul (mul_le_mul hrHi huHi hu.le (hr.trans_le hrHi).le) htHi ht'.le
      (mul_nonneg (hr.trans_le hrHi).le (hu.trans_le huHi).le)
  have hsign : 0 ≤ 4 * Real.log (argument x - 1) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hs]))
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num))
    (hden.trans_le hdenLe).le).trans (div_le_div_of_nonneg_left hsign hden hdenLe)

end ImbalancedChen.P5U6CausalLevelGeometry
