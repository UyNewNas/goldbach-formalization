import Mathlib

/-!
Focused declaration-subset overlay for the actual Phase-I upper terminal.
Original source: ImbalancedChen/Part3RoughAuxiliarySWChartBudget.lean
Original commit: f63b9a65f0367cf8cd999dab720a8f8ba22c5611
Original Git blob: b5ccf10630fbe8550bbd8303e524e53b2a9afd78
The retained declarations below are copied byte-for-byte with unchanged
fully qualified names, types and bodies. Omitted declarations of the full
parent module, including its analytic SW results, are not supplied or
claimed verified by this focused module. New mathematics: 0.
-/

namespace ImbalancedChen.Part3

noncomputable section

open Filter Finset
open scoped BigOperators

/-- The cutoff fixed on the original chart before selecting the medium slot. -/
def roughChartCutoff (kStar : ℕ) (Xplus : ℝ) : ℝ :=
  let v := (2 : ℝ) ^ (6 * kStar + 2) * Xplus
  v ^ (1 / (Real.log (Real.log v)) ^ 3)

end
end ImbalancedChen.Part3
