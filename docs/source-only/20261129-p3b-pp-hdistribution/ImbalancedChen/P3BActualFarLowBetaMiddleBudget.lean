import ImbalancedChen.P3BActualFarLowBetaMiddleBDH
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators
open private divisor_totient_moment from ImbalancedChen.P3BActualFarLowBetaSmallPool

/-- Complete finite middle-band budget; only the existing filtered-BDH
alpha energy is left as a quantitative input, with its actual cofactor cost. -/
theorem lowBetaFarMiddleDivisor_pool_le
    (R S H N Q W : ℕ) (d : MediumAtom) (T E : ℝ)
    (hQ : 1 ≤ Q) (hH : 1 ≤ H) (hV : 1 ≤ d.V) (hHV : (H:ℝ) ≤ d.V)
    (hT : 0 < T) (hE : 0 ≤ E)
    (hBDH : ∀ k : ℕ, 0 < k →
      (∑ e ∈ Icc 1 H, centeredEnergy d.alphaCarrier d.alpha e k) ≤
        (E*(k.divisors.card:ℝ))^2) :
    (∑ q ∈ Icc 1 Q, ‖lowBetaFarMiddleDivisor R S H N q W d T‖) ≤
      3*T*E*d.V*(1+Real.log (H:ℝ))^2*(1+Real.log (Q:ℝ))^8 +
      2*(∑ m ∈ d.betaCarrier, ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W,
        ‖d.alpha n‖*‖lowBeta d T m‖) *
        ((H:ℝ)*(1+Real.log (H:ℝ)))*(1+Real.log (Q:ℝ))^4 := by
  let L := 1+Real.log (H:ℝ)
  let M : ℝ := ∑ m ∈ d.betaCarrier, ∑ n ∈ d.alphaCarrier with Nat.dist (n*m) N ≤ W,
    ‖d.alpha n‖*‖lowBeta d T m‖
  have hL : 0 ≤ L := add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hH))
  have hV0 : 0 ≤ d.V := zero_le_one.trans hV
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : Real.sqrt (6*d.V^2*L^4) ≤ 3*d.V*L^2 := by
    calc
      _ ≤ Real.sqrt ((3*d.V*L^2)^2) := by
        apply Real.sqrt_le_sqrt
        calc
          _ ≤ 9*d.V^2*L^4 := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg d.V)) (by positivity)
          _ = _ := by ring
      _ = _ := Real.sqrt_sq (by positivity)
  have ha (k : ℕ) (hk : 0 < k) :
      Real.sqrt (∑ e ∈ Icc 1 H, centeredEnergy d.alphaCarrier d.alpha e k) ≤
        E*(k.divisors.card:ℝ) := by
    exact (Real.sqrt_le_sqrt (hBDH k hk)).trans_eq (Real.sqrt_sq (by positivity))
  have hband (k : ℕ) (hk : 0 < k) :
      (∑ e ∈ (Icc 1 H).filter (fun e => S < e ∧ N.Coprime (e*k)),
        (e.divisors.card:ℝ)*‖lowBetaFarCentered N (e*k) e W d T‖) ≤
        (3*T*E*d.V*L^2)*(k.divisors.card:ℝ)+2*M*((H:ℝ)*L) := by
    refine (lowBetaFarCentered_cofactor_band_le N k S H W d T hT hH hV hHV).trans ?_
    change T*(Real.sqrt _ * Real.sqrt (6*d.V^2*L^4)) + 2*M*((H:ℝ)*L) ≤ _
    apply add_le_add_left
    calc
      _ ≤ T*((E*(k.divisors.card:ℝ))*(3*d.V*L^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (ha k hk) hB (Real.sqrt_nonneg _) (by positivity)) hT.le
      _ = _ := by ring
  calc
    _ ≤ ∑ k ∈ Icc 1 Q, ((k.divisors.card:ℝ)/(k.totient:ℝ)) *
        ∑ e ∈ (Icc 1 H).filter (fun e => S < e ∧ N.Coprime (e*k)),
          (e.divisors.card:ℝ)*‖lowBetaFarCentered N (e*k) e W d T‖ :=
        lowBetaFarMiddleDivisor_pool_cofactor_le R S H N Q W d T
    _ ≤ ∑ k ∈ Icc 1 Q, ((k.divisors.card:ℝ)/(k.totient:ℝ)) *
        ((3*T*E*d.V*L^2)*(k.divisors.card:ℝ)+2*M*((H:ℝ)*L)) := by
      apply sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hband k (mem_Icc.mp hk).1) (by positivity)
    _ = (3*T*E*d.V*L^2)*(∑ k ∈ Icc 1 Q, (k.divisors.card:ℝ)^2/(k.totient:ℝ)) +
        (2*M*((H:ℝ)*L))*(∑ k ∈ Icc 1 Q, (k.divisors.card:ℝ)/(k.totient:ℝ)) := by
      calc
        _ = ∑ k ∈ Icc 1 Q, ((3*T*E*d.V*L^2)*((k.divisors.card:ℝ)^2/(k.totient:ℝ)) +
          (2*M*((H:ℝ)*L))*((k.divisors.card:ℝ)/(k.totient:ℝ))) := by
            apply sum_congr rfl
            intro k _
            ring
        _ = _ := by rw [sum_add_distrib,←mul_sum,←mul_sum]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (by simpa using divisor_totient_moment Q 2 hQ) (by positivity))
      (mul_le_mul_of_nonneg_left (by simpa using divisor_totient_moment Q 1 hQ) (by positivity))
end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
