import ImbalancedChen.P5OriginalCoefficientArithmetic
import ImbalancedChen.CurrentMainTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The unpaired S1 baseline in Chen-quarter units, with the sixth root
credit exposed and both original baseline reserves paid. -/

namespace ImbalancedChen.P5OriginalCoefficientArithmetic

noncomputable section

def s1BaselineWithSixth (sixth : ℝ) : ℝ :=
  root savedL1 savedL2 savedL5 sixth savedU3 savedU4 savedU7 savedU8 savedU9 savedU1011 +
    (ordinaryStartChange - removedH248 + 3 / 32 + slantedRestoration) / 4 -
    2 * baselineReserve

theorem s1BaselineWithSixth_floor :
    s1BaselineWithSixth (30193 / 10000) =
      5338343873005115758217118463356263710275424013 /
        2742952509978644604793778369418231808000000000 := by
  norm_num [s1BaselineWithSixth, root, savedL1, savedL2, savedL5, savedU3, savedU4,
    savedU7, savedU8, savedU9, savedU1011, ordinaryStartChange, removedH248,
    slantedRestoration, baselineReserve]

theorem s1BaselineWithSixth_gt_of_floor {sixth : ℝ} (hsixth : 30193 / 10000 ≤ sixth) :
    (973 : ℝ) / 500 < s1BaselineWithSixth sixth := by
  have hstrict : (973 : ℝ) / 500 < s1BaselineWithSixth (30193 / 10000) := by
    rw [s1BaselineWithSixth_floor]
    norm_num
  have hmono : s1BaselineWithSixth (30193 / 10000) ≤ s1BaselineWithSixth sixth := by
    dsimp only [s1BaselineWithSixth, root]
    linarith only [hsixth]
  exact hstrict.trans_le hmono

/-- The calibrated S1 lower and upper coefficients leave the stated positive
margin at the first-stage exponent `3 / 4`. -/
theorem s1_transfer_gap_three_quarters :
    (789811390349 : ℝ) / 1037664180000000 ≤
      973 / 500 - (3380883 / 500000) * Real.log (1 / (3 / 4)) := by
  have hseries := Real.log_div_le_sum_range_add
    (show (0 : ℝ) ≤ 1 / 7 by norm_num) (show (1 : ℝ) / 7 < 1 by norm_num) 6
  have hlog : Real.log (1 / (3 / 4 : ℝ)) ≤ 1791104291 / 6225985080 := by
    norm_num [Finset.sum_range_succ] at hseries ⊢
    linarith only [hseries]
  linarith only [hlog]

/-- The first-stage count consumes the eight-group D12 bound and the
calibrated real bad-receiver bound. Half the certified gap remains as a
uniform positive count, yielding a literal representation. -/
theorem eventually_S1_count_and_representation
    (hLower : ∀ᶠ N : ℕ in Filter.atTop, Even N →
      (973 / 500 : ℝ) * singularNormalization N ≤ (D12 N : ℝ))
    (hUpper : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ N : ℕ in Filter.atTop, Even N →
      (RealB (3 / 4 : ℝ) N : ℝ) ≤
        ((3380883 / 500000) * Real.log (1 / (3 / 4)) + epsilon) * singularNormalization N) :
    ∀ᶠ N : ℕ in Filter.atTop, Even N →
      ((789811390349 : ℝ) / 2075328360000000) * singularNormalization N ≤
        (RealDb (3 / 4 : ℝ) N : ℝ) ∧
      ∃ p r q : ℕ, Nat.Prime p ∧ (r = 1 ∨ Nat.Prime r) ∧ Nat.Prime q ∧
        N = p + r * q ∧ (r : ℝ) ≤ (q : ℝ) ^ (3 / 4 : ℝ) := by
  have hLower' (epsilon : ℝ) (hepsilon : 0 < epsilon) :
      ∀ᶠ N : ℕ in Filter.atTop, Even N →
        (973 / 500 - epsilon) * singularNormalization N ≤ (D12 N : ℝ) := by
    filter_upwards [hLower, eventually_singularNormalization_pos] with N hN hPos
    intro hEven
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ hepsilon.le) hPos.le).trans (hN hEven)
  have hgap : (789811390349 : ℝ) / 2075328360000000 <
      973 / 500 - (3380883 / 500000) * Real.log (1 / (3 / 4)) :=
    (by norm_num : (789811390349 : ℝ) / 2075328360000000 <
      (789811390349 : ℝ) / 1037664180000000).trans_le s1_transfer_gap_three_quarters
  have hcount := eventually_real_transfer_of_bounds
    (eventually_singularNormalization_pos.mono (fun _ hN _ => hN)) hLower' hUpper hgap
  filter_upwards [hcount, eventually_singularNormalization_pos] with N hN hPos
  intro hEven
  have hcountN := hN hEven
  have hNat : 0 < RealDb (3 / 4 : ℝ) N := by
    exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 789811390349 / 2075328360000000)
      hPos).trans_le hcountN
  change 0 < (realImbalancedPrimes (3 / 4 : ℝ) N).card at hNat
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hNat
  obtain ⟨r, q, hpPrime, hr, hq, hEq, hPower⟩ :=
    exists_representation_of_mem_realImbalancedPrimes (by norm_num : (0 : ℝ) ≤ 3 / 4) hp
  exact ⟨hcountN, p, r, q, hpPrime, hr, hq, hEq, hPower⟩

end

end ImbalancedChen.P5OriginalCoefficientArithmetic
