import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecificLimits.Basic

/-! The archived cutoff used on the logarithmic heights of the original
sharp zero mode. -/
namespace ImbalancedChen.Part3.RadialWeightedCutoffDensity20261025a

noncomputable section
open Filter Set
open scoped ContDiff

def baseBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def cutoffRadius (n : ℕ) : ℝ := (n : ℝ) + 1

theorem cutoffRadius_pos (n : ℕ) : 0 < cutoffRadius n := by
  dsimp [cutoffRadius]
  positivity

def cutoff (n : ℕ) (r : ℝ) : ℝ := baseBump (r / cutoffRadius n)

theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) :=
  baseBump.contDiff.comp (contDiff_id.div_const _)

theorem cutoff_range (n : ℕ) (r : ℝ) : 0 ≤ cutoff n r ∧ cutoff n r ≤ 1 :=
  ⟨baseBump.nonneg, baseBump.le_one⟩

theorem cutoff_eq_one (n : ℕ) (r : ℝ) (hr : |r| ≤ cutoffRadius n) :
    cutoff n r = 1 := by
  apply baseBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div,
    abs_of_pos (cutoffRadius_pos n)]
  exact (div_le_one (cutoffRadius_pos n)).2 hr

theorem cutoff_compact (n : ℕ) : HasCompactSupport (cutoff n) := by
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact
    (Icc (-2 * cutoffRadius n) (2 * cutoffRadius n)))
  intro r hr
  apply baseBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (cutoffRadius_pos n)]
  apply (le_div_iff₀ (cutoffRadius_pos n)).2
  have hnot : ¬(-2 * cutoffRadius n ≤ r ∧ r ≤ 2 * cutoffRadius n) := hr
  have habs := abs_le (a := r) (b := 2 * cutoffRadius n)
  have hlt : 2 * cutoffRadius n < |r| := by
    apply lt_of_not_ge
    intro h
    exact hnot (by simpa only [neg_mul] using habs.mp h)
  exact hlt.le

theorem eventually_cutoff_eq_one (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, cutoff n r = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt |r|
  filter_upwards [eventually_ge_atTop N] with n hn
  apply cutoff_eq_one
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  dsimp [cutoffRadius]
  linarith

theorem tendsto_cutoff (r : ℝ) :
    Tendsto (fun n : ℕ => cutoff n r) atTop (nhds 1) := by
  have h : (fun n : ℕ => cutoff n r) =ᶠ[atTop] (fun _ => 1) :=
    eventually_cutoff_eq_one r
  exact tendsto_const_nhds.congr' h.symm

end
end ImbalancedChen.Part3.RadialWeightedCutoffDensity20261025a
