import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! The original logarithmic window of the actual unit-band height seed. -/
namespace ImbalancedChen.Part3.ActualUnitBandHeightSeeds20261112

noncomputable section
open Filter
open scoped Topology

def window (k : ℕ) (u : ℝ) : ℝ :=
  Real.smoothTransition ((k:ℝ)+1-u)*Real.smoothTransition ((k:ℝ)+1+u)

theorem window_bounds (k : ℕ) (u : ℝ) : 0≤window k u ∧ window k u≤1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

theorem window_eventually (u : ℝ) : ∀ᶠ k : ℕ in atTop, window k u=1 := by
  obtain ⟨n,hn⟩ := exists_nat_ge |u|
  filter_upwards [eventually_ge_atTop n] with k hk
  have e : |u|≤(k:ℝ) := hn.trans (by exact_mod_cast hk)
  rw [window,Real.smoothTransition.one_of_one_le (by linarith [(abs_le.mp e).2]),
    Real.smoothTransition.one_of_one_le (by linarith [(abs_le.mp e).1]),one_mul]

end
end ImbalancedChen.Part3.ActualUnitBandHeightSeeds20261112
