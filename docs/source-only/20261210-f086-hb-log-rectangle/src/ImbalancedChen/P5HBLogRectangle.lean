import ImbalancedChen.P5HBGroupLogMap
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace ImbalancedChen.P5Z.HBLogRectangle
noncomputable section
open Classical
open scoped BigOperators ContDiff
open HBLogFourierSlots

theorem logPoint_norm {m : ℕ} (U : Fin m → ℝ) (p : Fin m → ℕ)
    (hU : ∀ b, 0 < U b)
    (hrect : ∀ b, U b ≤ (p b : ℝ) ∧ (p b : ℝ) ≤ 2 * U b) :
    ‖logPoint U p‖ ≤ (m : ℝ) + 1 := by
  have hcoord (b : Fin m) : ‖(logPoint U p) b‖ ≤ 1 := by
    change |Real.log ((p b : ℝ) / U b)| ≤ 1
    have hlow : 1 ≤ (p b : ℝ) / U b := (le_div_iff₀ (hU b)).2 (by simpa using (hrect b).1)
    have hhigh : (p b : ℝ) / U b ≤ 2 := (div_le_iff₀ (hU b)).2 (hrect b).2
    rw [abs_of_nonneg (Real.log_nonneg hlow)]
    exact (Real.log_le_log (zero_lt_one.trans_le hlow) hhigh).trans
      (by have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith)
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _b : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun b _ =>
      (pow_le_pow_left₀ (norm_nonneg _) (hcoord b) 2).trans_eq (one_pow 2))
    _ = (m : ℝ) := by simp
    _ ≤ ((m : ℝ) + 1)^2 := by nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]

/-- Fixed cutoff, independent of arithmetic scales, equals one on the
entire retained occurrence rectangle. -/
def rectangleBump (m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
  ⟨(m : ℝ)+1,(m : ℝ)+2,by positivity,by linarith⟩

theorem rectangleBump_logPoint {m : ℕ} (U : Fin m → ℝ) (p : Fin m → ℕ)
    (hU : ∀ b, 0 < U b)
    (hrect : ∀ b, U b ≤ (p b : ℝ) ∧ (p b : ℝ) ≤ 2 * U b) :
    rectangleBump m (logPoint U p) = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  change dist (logPoint U p) 0 ≤ (m : ℝ)+1
  rw [dist_zero_right]
  exact logPoint_norm U p hU hrect

end
end ImbalancedChen.P5Z.HBLogRectangle
