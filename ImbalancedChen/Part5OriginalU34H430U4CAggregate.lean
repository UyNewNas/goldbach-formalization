import ImbalancedChen.Part5OriginalU34H430U3CAggregate
import ImbalancedChen.Part5OriginalU34H430U4CLastUnique

/-! Kernel aggregation of the original U4-C band, reusing the literal
61-cell common prefix and adding its one genuine final partial cell. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
noncomputable section
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem U4C_full_branch_gain_lower :
    ((109171097299715740613475508159012987334 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (25/128 : ℝ)..(59/250 : ℝ), branchTableGain mainResidual t) := by
  have hlast :
      ((3871489715871090072343103637822615233 : ℝ) / (10 ^ 45 : ℝ)) <
        (∫ t in (588717/2500000 : ℝ)..(59/250 : ℝ), branchTableGain mainResidual t) := by
    exact U4C_cell130_nine_term_gt
  have hsplit :
      (∫ t in (25/128 : ℝ)..(588717/2500000 : ℝ), branchTableGain mainResidual t) +
        (∫ t in (588717/2500000 : ℝ)..(59/250 : ℝ), branchTableGain mainResidual t) =
      (∫ t in (25/128 : ℝ)..(59/250 : ℝ), branchTableGain mainResidual t) :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_main_table_gain_exact
          (25/128) (588717/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
      (intervalIntegrable_main_table_gain_exact
          (588717/2500000) (59/250) (by norm_num [a]) (by norm_num) (by norm_num))
  rw [← hsplit]
  linarith only [U3C_shared_prefix_branch_gain_lower, hlast]

theorem U4C_full_U4_gain_lower :
    ((109171097299715740613475508159012987334 : ℝ) / (10 ^ 45 : ℝ)) <
      (∫ t in (25/128 : ℝ)..(59/250 : ℝ), U4H430TableGain t) := by
  simpa [U4H430TableGain] using U4C_full_branch_gain_lower

end
end ImbalancedChen.Part5UpperTables.OriginalU34
