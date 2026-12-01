import ImbalancedChen.P3BM001PrincipalVariance
import ImbalancedChen.P3BM001ActualBlockGeometry

/-!
# The actual preliminary Cauchy multiplier

The beta coefficients are the original divisor-bounded coefficients. Their
literal second moment is paid by the already verified ordinary divisor mean.
Every d in the original dyadic block is included in the same Cauchy sum.
The result is the explicit manuscript multiplier V*Y times a fixed logarithm,
where Y=Q1*2^j; no separately assumed beta normalization budget is used.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

theorem factorCarrier_subset_Icc {Q : ℝ} (hQ : 1 ≤ Q) :
    factorCarrier Q ⊆ Icc 1 (Nat.floor (2 * Q)) := by
  intro q hq
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hq
  have hceil : 1 ≤ Nat.ceil Q := by
    exact_mod_cast hQ.trans (Nat.le_ceil Q)
  exact mem_Icc.mpr ⟨hceil.trans hlo, hhi⟩

theorem factorCarrier_card_le_two_mul {Q : ℝ} (hQ : 1 ≤ Q) :
    ((factorCarrier Q).card : ℝ) ≤ 2 * Q := by
  calc
    _ ≤ ((Icc 1 (Nat.floor (2 * Q))).card : ℝ) := by
      exact_mod_cast card_le_card (factorCarrier_subset_Icc hQ)
    _ = (Nat.floor (2 * Q) : ℝ) := by simp
    _ ≤ _ := Nat.floor_le (by linarith)

theorem dyadicCarrier_card_eq (j : ℕ) : (dyadicCarrier j).card = 2 ^ j := by
  rw [dyadicCarrier, Nat.card_Ico, pow_succ]
  omega

/-- The original beta moment, with the fixed divisor exponent displayed. -/
theorem betaSecondMoment_le_divisorMean (a : MediumAtom) (B : ℕ)
    (hV : 1 ≤ a.V)
    (hbeta : ∀ m ∈ a.betaCarrier, ‖a.beta m‖ ≤ (m.divisors.card : ℝ) ^ B) :
    (∑ m ∈ a.betaCarrier, ‖a.beta m‖ ^ 2) ≤
      2 * a.V * (1 + Real.log (2 * a.V)) ^ (2 ^ (2 * B) - 1) := by
  calc
    _ ≤ ∑ m ∈ a.betaCarrier, (m.divisors.card : ℝ) ^ (2 * B) := by
      apply sum_le_sum
      intro m hm
      have h := pow_le_pow_left₀ (norm_nonneg (a.beta m)) (hbeta m hm) 2
      simpa only [← pow_mul, Nat.mul_comm B 2] using h
    _ ≤ _ := principalVariance_rough_divisor_mean a.betaCarrier hV
      (factorCarrier_subset_Icc hV) (2 * B)

/-- The complete q,d,beta outer weight costs at most 4*V*Y times a
fixed logarithmic power. The exponent depends only on the original B. -/
theorem cauchyMultiplier_le_VY (a : MediumAtom) (B j : ℕ)
    (hQ : 1 ≤ a.Q1) (hV : 1 ≤ a.V)
    (hbeta : ∀ m ∈ a.betaCarrier, ‖a.beta m‖ ≤ (m.divisors.card : ℝ) ^ B) :
    ((factorCarrier a.Q1).card : ℝ) * ((dyadicCarrier j).card : ℝ) *
        (∑ m ∈ a.betaCarrier, ‖a.beta m‖ ^ 2) ≤
      4 * a.V * (a.Q1 * (2 : ℝ) ^ j) *
        (1 + Real.log (2 * a.V)) ^ (2 ^ (2 * B) - 1) := by
  rw [dyadicCarrier_card_eq, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (2 * a.Q1) * (2 : ℝ) ^ j *
        (2 * a.V * (1 + Real.log (2 * a.V)) ^ (2 ^ (2 * B) - 1)) := by
      apply mul_le_mul
        (mul_le_mul_of_nonneg_right (factorCarrier_card_le_two_mul hQ) (by positivity))
        (betaSecondMoment_le_divisorMean a B hV hbeta)
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

end

end ImbalancedChen.Part3.M001
