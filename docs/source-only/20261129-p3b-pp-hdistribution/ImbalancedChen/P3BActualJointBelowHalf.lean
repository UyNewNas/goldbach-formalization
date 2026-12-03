import ImbalancedChen.P5OriginalJointPresievedCentrePayment
import ImbalancedChen.Part3PrimeAPDistribution

/-! The original ordinary-BV contribution to the C joint upper count.
The same jointPresievedSigma and logarithmic-integral mean are used in
the retained high modulus sum. See 1106 `coef:prime-product-insertion`. -/

namespace ImbalancedChen.P5Z.OriginalJointPresievedCompiler

open Filter
open scoped BigOperators
open OriginalCommonBetaActualParameters OriginalJointPresievedArithmeticSupport
open OriginalJointPresievedCentrePayment
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

set_option autoImplicit false

/-- Pay the low physical moduli in the original C consumer after the
centre correction. The only remaining AP term is the same marked
coefficient restricted above the genuine BV cutoff. -/
theorem eventually_original_joint_upper_centre_and_belowHalf_paid
    (reserve : ℝ) (hreserve : 0 < reserve) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (n : ℕ) (eta : ℚ), 0 < eta → ∀ (nu eps : ℝ), 0 < nu → 0 < eps →
        eps < epsilonBudget n eta nu → ∀ E : ℕ × ℕ → Prop,
          let w := (N : ℝ) ^ (nu * eps ^ 2)
          let B := (N : ℝ) ^ (nu * eps)
          currentChenUpsilon10 N + currentChenUpsilon11 N E ≤
            (∑ t ∈ U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E, U11Adaptive.weight N t) +
            trueLogarithmicIntegral N * jointDensity n N eta w B E +
            (∑ q ∈ (jointSupport n N eta w E).filter (fun q => panModulusCutoff N L < q),
              jointPresievedSigma n N eta w B E q *
                chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q) +
            reserve * singularNormalization N := by
  classical
  obtain ⟨L, hL, C, hC, hBV⟩ := part3_chenQuotientPrimeAPError_pool_log_saving 3 (by norm_num)
  have hTwin : 0 < twinPrimeConstant := twinPrimeConstant_pos
  have hScale : 0 < reserve / 2 * twinPrimeConstant := mul_pos (half_pos hreserve) hTwin
  have hLargeLog : ∀ᶠ N : ℕ in atTop,
      C / (reserve / 2 * twinPrimeConstant) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  refine ⟨L, hL, ?_⟩
  filter_upwards [hBV, hLargeLog, eventually_one_le_nat_log, eventually_gt_atTop (1 : ℕ),
    eventually_original_joint_upper_centre_paid (reserve / 2) (half_pos hreserve)]
    with N hBVN hLarge hLog hN hUpper
  intro n eta heta nu eps hnu heps he E w B
  let Q := jointSupport n N eta w E
  let ρ := jointPresievedSigma n N eta w B E
  let K := panModulusCutoff N L
  let D := chenQuotientPrimeAPError N (trueLogarithmicIntegral N)
  have hactive (q : ℕ) (hq : ρ q ≠ 0) :=
    actual_joint_arithmetic_support hN heta hnu heps he E hq
  have hLow : |∑ q ∈ Q.filter (fun q => q ≤ K), ρ q * D q| ≤
      C * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ) := by
    let S := (Q.filter fun q => q ≤ K).filter fun q => ρ q ≠ 0
    have hSame : (∑ q ∈ S, ρ q * D q) = ∑ q ∈ Q.filter (fun q => q ≤ K), ρ q * D q := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hnot
      have hz : ρ q = 0 := by
        by_contra hnz
        exact hnot (Finset.mem_filter.mpr ⟨hq, hnz⟩)
      rw [hz, zero_mul]
    have hPool : S ⊆ (Finset.Icc 1 K).filter (fun q => Nat.Coprime q N) := by
      intro q hq
      obtain ⟨hQ, hρ⟩ := Finset.mem_filter.mp hq
      have hh := hactive q hρ
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hh.1, (Finset.mem_filter.mp hQ).2⟩, hh.2.2.1⟩
    rw [← hSame]
    calc
      _ ≤ ∑ q ∈ S, |ρ q * D q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ S, |D q| := by
        apply Finset.sum_le_sum
        intro q hq
        rw [abs_mul]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hactive q (Finset.mem_filter.mp hq).2).2.2.2.1 (abs_nonneg _)
      _ ≤ ∑ q ∈ Finset.Icc 1 K with Nat.Coprime q N, |D q| :=
        Finset.sum_le_sum_of_subset_of_nonneg hPool (fun q _ _ => abs_nonneg (D q))
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact hBVN K le_rfl
  have hLogPos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hLog
  have hBudget : C * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ) ≤
      (reserve / 2) * singularNormalization N := by
    have hCbound := (div_le_iff₀ hScale).mp hLarge
    calc
      _ ≤ (Real.log (N : ℝ) * (reserve / 2 * twinPrimeConstant)) *
          (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCbound (Nat.cast_nonneg N))
          (by positivity)
      _ = (reserve / 2) * (twinPrimeConstant * N / Real.log (N : ℝ) ^ 2) := by
        field_simp [hLogPos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (singularNormalization_lower N) (half_pos hreserve).le
  have hSplit : jointAP n N eta w B E =
      (∑ q ∈ Q.filter (fun q => q ≤ K), ρ q * D q) +
      ∑ q ∈ Q.filter (fun q => K < q), ρ q * D q := by
    symm
    change _ = ∑ q ∈ Q, ρ q * D q
    simpa only [not_le] using Finset.sum_filter_add_sum_filter_not
      (s := Q) (p := fun q => q ≤ K) (f := fun q => ρ q * D q)
  have hBound := hUpper n eta heta nu eps hnu heps he E
  change _ ≤ _ + jointAP n N eta w B E + _ at hBound
  change _ ≤ _ + (∑ q ∈ Q.filter (fun q => K < q), ρ q * D q) + _
  rw [hSplit] at hBound
  linarith only [hBound, (le_abs_self _).trans (hLow.trans hBudget)]

end ImbalancedChen.P5Z.OriginalJointPresievedCompiler
