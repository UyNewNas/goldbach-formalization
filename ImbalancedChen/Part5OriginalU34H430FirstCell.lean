import ImbalancedChen.Part5OriginalU34H430AffinePrimitive
import ImbalancedChen.Part5OriginalU34H430LogInterval
import ImbalancedChen.Part5AdoptedUpperTableData
import Mathlib.Tactic

/-! First actual positive U3 A-branch cell of the manuscript H248-H430 gain.
This proves the strict contribution of a single cell only, and does not
credit the full 219-cell ledger or any selected-history count. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace ImbalancedChen.Part5UpperTables.OriginalU34

theorem first_U3_A_cell_ratio :
    (((21167 : ℝ) / 125000) *
      ((1 / 2 : ℝ) + (-1 / 2 : ℝ) * (83 / 500))) /
      ((83 / 500 : ℝ) *
        ((1 / 2 : ℝ) + (-1 / 2 : ℝ) * (21167 / 125000))) =
      (21167 : ℝ) / 20667 := by
  norm_num

theorem first_U3_A_cell_weight_integral :
    (∫ t in (83 / 500 : ℝ)..(21167 / 125000 : ℝ),
      4 / (((1 / 2 : ℝ) + (-1 / 2 : ℝ) * t) * t)) =
      8 * Real.log ((21167 : ℝ) / 20667) := by
  have h := affine_weight_interval_integral_log_ratio
      (α := (1 / 2 : ℝ)) (β := (-1 / 2 : ℝ))
      (l := (83 / 500 : ℝ)) (u := (21167 / 125000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [first_U3_A_cell_ratio] at h
  convert h using 1; norm_num

/-- Exact literal H430-H248 difference at the terminal U3-A cell. -/
theorem H430_minus_H248_cell199 :
    (ImbalancedChen.Part5UpperTables.H430Numerators (199 : Fin 200) -
      ImbalancedChen.Part5UpperTables.H248Numerators (199 : Fin 200)) =
      (6618607124443893 : ℤ) := by
  decide

/-- The original first nonzero U3-A cell alone pays > 10^-9
of the literal *integral* table-gain budget. No AP/Chen count is asserted. -/
theorem first_U3_A_cell_weighted_gain_gt :
    ((6618607124443893 : ℝ) / (2 ^ 80 : ℝ)) *
      (∫ t in (83 / 500 : ℝ)..(21167 / 125000 : ℝ),
        4 / (((1 / 2 : ℝ) + (-1 / 2 : ℝ) * t) * t)) >
      (1 / 1000000000 : ℝ) := by
  rw [first_U3_A_cell_weight_integral]
  have hx : (0 : ℝ) ≤ 250 / 20917 := by norm_num
  have hlt : (250 / 20917 : ℝ) < 1 := by norm_num
  have hs := Real.sum_range_le_log_div hx hlt 1
  have hratio : (((1 + (250 / 20917 : ℝ)) / (1 - (250 / 20917 : ℝ)))) =
      (21167 : ℝ) / 20667 := by norm_num
  rw [hratio] at hs
  have hsum : (∑ i ∈ Finset.range 1,
      ((250 / 20917 : ℝ) ^ (2 * i + 1)) / (2 * ↑i + 1)) = 250 / 20917 := by norm_num
  rw [hsum] at hs
  have hlog : (500 / 20917 : ℝ) ≤ Real.log ((21167 : ℝ) / 20667) := by
    linarith only [hs]
  have hfac : 0 ≤ ((6618607124443893 : ℝ) / (2 ^ 80 : ℝ)) * 8 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlog hfac
  nlinarith only [hmul]
end ImbalancedChen.Part5UpperTables.OriginalU34

