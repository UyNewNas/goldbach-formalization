import Mathlib

/-! F041.S07: the real-scale DFT period and the remaining scalar logarithmic
payment. This file is a candidate until strict compiler and kernel replay. -/
namespace ImbalancedChen.Part3.V4S07Scalar

theorem period_bounds {L : ℝ} (hL : 1/2 ≤ L) :
    let M : ℕ := ⌊4*L⌋₊ + 1
    2 ≤ M ∧ (4*L < (M : ℝ)) ∧ (M : ℝ) ≤ 6*L ∧
      ∀ n : ℕ, (n : ℝ) ∈ Set.Ioc L (2*L) → n < M := by
  dsimp only
  have h4 : 0 ≤ 4*L := by linarith
  have hfloor := Nat.floor_le h4
  have hlt := Nat.lt_floor_add_one (4*L)
  have htwo : 2 ≤ ⌊4*L⌋₊ := Nat.le_floor (by push_cast; linarith)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · push_cast
    exact hlt
  · push_cast
    linarith
  · intro n hn
    have hnM : (n : ℝ) < (⌊4*L⌋₊ : ℝ)+1 := by
      linarith [hn.2]
    exact_mod_cast hnM

theorem threshold_weight_compare {T U τ : ℝ}
    (hT : 0 ≤ T) (hU : 0 < U) (hTU : T ≤ 6*U)
    (hτ : 0 ≤ τ) (hτmax : τ ≤ 7/32) :
    T^τ ≤ (6 : ℝ)^(7/32 : ℝ) * U^τ := by
  calc
    T^τ ≤ (6*U)^τ := Real.rpow_le_rpow hT hTU hτ
    _ = (6 : ℝ)^τ * U^τ := Real.mul_rpow (by norm_num) hU.le
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hτmax)
      (Real.rpow_nonneg hU.le _)

/-- The DFT logarithmic square is paid by the other half of the original
arbitrarily small exponent, not discarded or charged twice. -/
theorem log_sq_half_delta {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 < δ) :
    (2+Real.log M)^2 ≤ (2+4/δ)^2 * M^(δ/2) := by
  let a := δ/4
  have ha : 0 < a := by dsimp [a]; positivity
  have hMp : 0 < M := by linarith
  have hp : 0 < M^a := Real.rpow_pos_of_pos hMp _
  have hp1 : 1 ≤ M^a := Real.one_le_rpow hM ha.le
  have hl := Real.log_le_sub_one_of_pos hp
  rw [Real.log_rpow hMp] at hl
  have hlog : Real.log M ≤ M^a/a := by
    apply (le_div_iff₀ ha).mpr
    nlinarith only [hl]
  have hlin : 2+Real.log M ≤ (2+1/a)*M^a := by
    calc
      2+Real.log M ≤ 2+M^a/a := by linarith only [hlog]
      _ ≤ 2*M^a+M^a/a := by linarith
      _ = _ := by ring
  have hleft : 0 ≤ 2+Real.log M := by linarith [Real.log_nonneg hM]
  have hsq := pow_le_pow_left₀ hleft hlin 2
  have hpow : (M^a)^2 = M^(δ/2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMp.le]
    congr 1
    dsimp [a]
    norm_num
    ring
  have hc : 1/a = 4/δ := by dsimp [a]; field_simp
  rw [mul_pow, hpow, hc] at hsq
  exact hsq

#print axioms period_bounds
#print axioms threshold_weight_compare
#print axioms log_sq_half_delta
end ImbalancedChen.Part3.V4S07Scalar
