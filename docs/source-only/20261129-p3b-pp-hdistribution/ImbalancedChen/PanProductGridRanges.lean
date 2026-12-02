import Mathlib

/-!
Focused declaration-subset overlay restoring the original elementary
real-power absorption helper to the Phase-I actual upper import closure.
Original source: ImbalancedChen/PanProductGridRanges.lean
Original commit: f63b9a65f0367cf8cd999dab720a8f8ba22c5611
Original Git blob: bce980ed180c04f7e173093c2ef27266b61bd58e
The retained declaration, including its namespace context, type and proof,
is copied byte-for-byte from the original source. The other declarations
and full Pan product-grid module are not supplied or claimed verified by
this focused subset. New mathematics and new F roots: 0.
-/

namespace ImbalancedChen

noncomputable section

open Filter

/-- A fixed multiplicative constant is absorbed by any positive real-power
gap.  This elementary asymptotic form keeps all later endpoint constants
visible instead of hiding them in an `O`-term. -/
theorem eventually_const_mul_rpow_le_rpow (C : ℝ) {alpha beta : ℝ}
    (hgap : alpha < beta) :
    ∀ᶠ N : ℕ in atTop,
      C * (N : ℝ) ^ alpha ≤ (N : ℝ) ^ beta := by
  have hpower : Tendsto (fun N : ℕ => (N : ℝ) ^ (beta - alpha))
      atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [hpower.eventually (eventually_ge_atTop C),
    eventually_ge_atTop (1 : ℕ)] with N hC hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  calc
    C * (N : ℝ) ^ alpha ≤
        (N : ℝ) ^ (beta - alpha) * (N : ℝ) ^ alpha :=
      mul_le_mul_of_nonneg_right hC
        (Real.rpow_nonneg (Nat.cast_nonneg N) alpha)
    _ = (N : ℝ) ^ beta := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring

end

end ImbalancedChen
