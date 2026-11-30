import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! The rational arctanh-series log enclosure used by the original
H248-to-H430 finite table certificate. No numerical data or AP/count
soundness is assumed here. -/

namespace ImbalancedChen.Part5UpperTables.OriginalU34

private noncomputable def logSeriesX (R : ℝ) : ℝ := (R - 1) / (R + 1)

/-- Exact log ratio form needed by the finite certificate. -/
private theorem logSeriesX_ratio {R : ℝ} (hR : 1 < R) :
    (1 + logSeriesX R) / (1 - logSeriesX R) = R := by
  have hpos : 0 < R + 1 := by linarith
  have hp : R + 1 ≠ 0 := ne_of_gt hpos
  have hx : logSeriesX R < 1 := by
    dsimp [logSeriesX]
    apply (div_lt_iff₀ hpos).mpr
    linarith
  have hd : 1 - logSeriesX R ≠ 0 := ne_of_gt (sub_pos.mpr hx)
  dsimp [logSeriesX] at *
  field_simp [hp, hd]; ring

/-- A *proved* two-sided rational-series interval for log R, R>1. -/
theorem log_enclosed_by_odd_series {R : ℝ} (hR : 1 < R) (n : ℕ) :
    let x := logSeriesX R
    2 * (∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1)) ≤
      Real.log R ∧
    Real.log R ≤
      2 * ((∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1)) +
        x ^ (2 * n + 1) / (1 - x ^ 2)) := by
  dsimp
  have hpos : 0 < R + 1 := by linarith
  have hnonneg : 0 ≤ logSeriesX R := by
    dsimp [logSeriesX]
    exact div_nonneg (by linarith) hpos.le
  have hlt : logSeriesX R < 1 := by
    dsimp [logSeriesX]
    exact (div_lt_iff₀ hpos).mpr (by linarith)
  have hlo := Real.sum_range_le_log_div hnonneg hlt n
  have hhi := Real.log_div_le_sum_range_add hnonneg hlt n
  rw [logSeriesX_ratio hR] at hlo hhi
  constructor
  · linarith only [hlo]
  · linarith only [hhi]

end ImbalancedChen.Part5UpperTables.OriginalU34

