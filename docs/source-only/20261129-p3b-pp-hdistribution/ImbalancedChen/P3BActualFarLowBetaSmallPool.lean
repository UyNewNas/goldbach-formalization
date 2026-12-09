import ImbalancedChen.P3BActualFarLowBetaSmallDivisor

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators

private theorem divisor_totient_moment (Q k : ℕ) (hQ : 1 ≤ Q) :
    (∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ)^k / (q.totient : ℝ)) ≤
      (1 + Real.log (Q:ℝ))^(2^(k+1):ℕ) := by
  have hI : Icc 1 Q = Ioc 0 Q := by ext n; simp only [mem_Icc,mem_Ioc]; omega
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (fouvryTau (2^(k+1)) q:ℝ)/(q:ℝ) := by
      apply sum_le_sum
      intro q hq
      have hq0 := (mem_Icc.mp hq).1
      have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
      have hqr : 0 < (q:ℝ) := by exact_mod_cast hq0
      have ht : (q:ℝ) ≤ (q.totient:ℝ)*(q.divisors.card:ℝ) := by
        exact_mod_cast (by simpa only [fouvryTau_two] using le_totient_mul_fouvryTau_two q)
      have hrec : 1/(q.totient:ℝ) ≤ (q.divisors.card:ℝ)/(q:ℝ) := by
        apply (div_le_div_iff₀ hp hqr).mpr
        simpa only [one_mul,mul_one,mul_comm] using ht
      have hpow : (q.divisors.card:ℝ)^(k+1) ≤ (fouvryTau (2^(k+1)) q:ℝ) := by
        exact_mod_cast (by simpa only [fouvryTau_two] using fouvryTau_pow_le 2 (k+1) (n:=q) (by omega))
      calc
        _ = (q.divisors.card:ℝ)^k*(1/(q.totient:ℝ)) := by ring
        _ ≤ (q.divisors.card:ℝ)^k*((q.divisors.card:ℝ)/(q:ℝ)) :=
          mul_le_mul_of_nonneg_left hrec (by positivity)
        _ = (q.divisors.card:ℝ)^(k+1)/(q:ℝ) := by rw [pow_succ]; ring
        _ ≤ _ := div_le_div_of_nonneg_right hpow hqr.le
    _ ≤ _ := by
      rw [hI]
      simpa only [Nat.floor_natCast] using
        sum_fouvryTau_div_le_real (2^(k+1)) (x:=(Q:ℝ)) (by exact_mod_cast hQ)

/-- The small-e contribution on the complete physical pool. The two
divisor/totient moments are paid independently, not by bounding q pointwise. -/
theorem lowBetaFarSmallDivisor_pool_le
    (R S N Q W : ℕ) (d : MediumAtom) (T E : ℝ) (hQ : 1 ≤ Q) (hE : 0 ≤ E)
    (hSW : ∀ q ∈ Icc 1 Q, ∀ e : ℕ, 0 < e → e ∣ q → e ≤ S →
      ∀ a : ℕ, a.Coprime e → ‖d.auxSWError q e a‖ ≤ E*(q.divisors.card:ℝ)) :
    (∑ q ∈ Icc 1 Q, ‖lowBetaFarSmallDivisor R S N q W d T‖) ≤
      (S:ℝ)*E*(∑ m ∈ d.betaCarrier, ‖lowBeta d T m‖)*(1+Real.log (Q:ℝ))^16 +
      ((S:ℝ)+1)*(∑ m ∈ d.betaCarrier,
        ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W,
          ‖d.alpha n‖*‖lowBeta d T m‖)*(1+Real.log (Q:ℝ))^8 := by
  let B : ℝ := ∑ m ∈ d.betaCarrier, ‖lowBeta d T m‖
  let A : ℝ := ∑ m ∈ d.betaCarrier, ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W,
    ‖d.alpha n‖*‖lowBeta d T m‖
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (
        ((S:ℝ)*E*B)*((q.divisors.card:ℝ)^3/(q.totient:ℝ)) +
        (((S:ℝ)+1)*A)*((q.divisors.card:ℝ)^2/(q.totient:ℝ))) := by
      apply sum_le_sum
      intro q hq
      refine (lowBetaFarSmallDivisor_norm_le R S N q W d T E
        (mem_Icc.mp hq).1 hE (hSW q hq)).trans_eq ?_
      change (q.divisors.card:ℝ)^2*((S:ℝ)*(E*(q.divisors.card:ℝ))*B+
        ((S:ℝ)+1)*A)/(q.totient:ℝ) = _
      ring
    _ = ((S:ℝ)*E*B)*(∑ q ∈ Icc 1 Q, (q.divisors.card:ℝ)^3/(q.totient:ℝ)) +
        (((S:ℝ)+1)*A)*(∑ q ∈ Icc 1 Q, (q.divisors.card:ℝ)^2/(q.totient:ℝ)) := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (by simpa using divisor_totient_moment Q 3 hQ)
        (by dsimp [B]; positivity))
      (mul_le_mul_of_nonneg_left (by simpa using divisor_totient_moment Q 2 hQ)
        (by dsimp [A]; positivity))

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
