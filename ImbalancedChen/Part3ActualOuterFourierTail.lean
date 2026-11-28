import ImbalancedChen.Part3ActualModeUniformTail

/-!
# Finite outer Fourier weighted-error bridge

This finite inequality is the bookkeeping layer between the accepted
single-mode hard-tail theorem and the original ℓ¹ Fourier coefficient bound.
It does not assume convergence of the original coefficient series, nor does it
identify the original supported row. Those remain separate obligations.
-/

namespace ImbalancedChen.Part3.ActualOuterFourierTail20261129

noncomputable section
open Finset

/-- The half-sum of two complex errors satisfies the same uniform norm bound.
This is the exact two-branch normalization used by the original real row. -/
theorem two_branch_half_norm_le
    (z₀ z₁ : ℂ) (T : ℝ)
    (h₀ : ‖z₀‖ ≤ T) (h₁ : ‖z₁‖ ≤ T) :
    ‖(z₀ + z₁) / 2‖ ≤ T := by
  have hadd : ‖z₀ + z₁‖ ≤ ‖z₀‖ + ‖z₁‖ := norm_add_le _ _
  have hnorm : ‖(z₀ + z₁) / 2‖ = ‖z₀ + z₁‖ / 2 := by
    simp [norm_div]
  rw [hnorm]
  linarith

/-- Finite Fourier truncations cost the coefficient mass only once.
The finiteness hypothesis concerns a concrete finite subset of ℤ²; the
original absolute summability and full tsum bound are not claimed here. -/
theorem finite_weighted_two_branch_tail
    (s : Finset (ℤ × ℤ)) (a : (ℤ × ℤ) → ℝ)
    (E₀ E₁ : (ℤ × ℤ) → ℂ) (T : ℝ)
    (ha : ∀ ν ∈ s, 0 ≤ a ν)
    (h₀ : ∀ ν ∈ s, ‖E₀ ν‖ ≤ T)
    (h₁ : ∀ ν ∈ s, ‖E₁ ν‖ ≤ T) :
    (∑ ν ∈ s, a ν * ‖(E₀ ν + E₁ ν) / 2‖) ≤
      T * (∑ ν ∈ s, a ν) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ν hν
  exact mul_le_mul_of_nonneg_left
    (two_branch_half_norm_le (E₀ ν) (E₁ ν) T (h₀ ν hν) (h₁ ν hν))
    (ha ν hν)

end
end ImbalancedChen.Part3.ActualOuterFourierTail20261129
