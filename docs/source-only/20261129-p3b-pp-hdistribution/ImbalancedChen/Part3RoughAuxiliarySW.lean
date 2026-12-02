import Mathlib
import ImbalancedChen.Part3DistributionTargets

/-!
Focused declaration-subset overlay for the actual rough Heath-Brown slots.
Original source: ImbalancedChen/Part3RoughAuxiliarySW.lean
Original commit: f63b9a65f0367cf8cd999dab720a8f8ba22c5611
Original Git blob: 40f6c79970ff344ac1876bd0e0c2099843827a92
The two literal slot definitions and their two norm bounds below are
copied byte-for-byte with their original namespace, types and bodies.
The original light DistributionTargets import edge is retained. No SW
bound, auxiliary-error estimate, or omitted parent declaration is supplied
or claimed verified by this focused subset. New mathematics and F roots: 0.
-/

namespace ImbalancedChen.Part3

noncomputable section

open Classical Finset
open scoped BigOperators

/-- The literal rough integer slot. -/
def roughOneSlot (z : ℝ) (n : ℕ) : ℂ := by
  classical
  exact if ∀ p : ℕ, p.Prime → p ∣ n → z < (p : ℝ) then 1 else 0

/-- The literal rough Möbius slot, with its sign retained. -/
def roughMoebiusSlot (z : ℝ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius n : ℤ) : ℂ) * roughOneSlot z n

theorem roughOneSlot_norm_le (z : ℝ) (n : ℕ) : ‖roughOneSlot z n‖ ≤ 1 := by
  unfold roughOneSlot
  split_ifs <;> norm_num

theorem roughMoebiusSlot_norm_le (z : ℝ) (n : ℕ) : ‖roughMoebiusSlot z n‖ ≤ 1 := by
  have hmu : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  unfold roughMoebiusSlot
  rw [norm_mul]
  simpa only [one_mul] using
    mul_le_mul hmu (roughOneSlot_norm_le z n) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

end

end ImbalancedChen.Part3
