import ImbalancedChen.CurrentNumericalTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ImbalancedChen
noncomputable section

/-- The missing November 6 endpoint at b = 3/4, with its literal 0.0165 bound. -/
theorem short_1106_gap_075 :
    (165 : ℝ) / 10000 < currentC - currentK * Real.log (4 / 3) := by
  have h := Real.log_div_le_sum_range_add
    (x := (1 : ℝ) / 7) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h
  dsimp [currentC, currentK]
  nlinarith only [h]

/-- Conditional 1106 transfer; analytic lower and upper suppliers remain explicit. -/
theorem short_1106_eventually_RealDb_075_of_count_bounds
    (hLower : ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ N in Filter.atTop, Even N →
        (currentC - epsilon) * singularNormalization N ≤ (D12 N : ℝ))
    (hUpper : ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ N in Filter.atTop, Even N →
        (B 3 4 N : ℝ) ≤
          (currentK * Real.log (4 / 3) + epsilon) * singularNormalization N) :
    ∀ᶠ N in Filter.atTop, Even N →
      (165 / 10000 : ℝ) * singularNormalization N ≤ (RealDb (3 / 4 : ℝ) N : ℝ) := by
  have hTransfer := eventually_transfer_of_bounds
    (eventually_singularNormalization_pos.mono (fun _ hN _ => hN))
    hLower hUpper short_1106_gap_075
  refine hTransfer.mono ?_
  intro N hN hEven
  have hCount : Db 3 4 N = RealDb (3 / 4 : ℝ) N := Db_eq_RealDb (by norm_num)
  calc
    (165 / 10000 : ℝ) * singularNormalization N ≤ (Db 3 4 N : ℝ) := hN hEven
    _ = (RealDb (3 / 4 : ℝ) N : ℝ) := by rw [hCount]

#print axioms short_1106_gap_075
#print axioms short_1106_eventually_RealDb_075_of_count_bounds
end
end ImbalancedChen
