import ImbalancedChen.P5ZU1011NativeFixedCellDensityLimit

/-! F086 S1. Exact native full-totient transport. Extract only the
already kernel-verified local row/pushforward proofs from the actual
density budget. No changed coefficient, external analytic hypothesis or
arbitrary-mask integral. The consumer of the vanishing density error is
kept separate so this node does not wait for its compilation. -/
namespace ImbalancedChen.P5Z.U1011NativeDensityHarmonicTransport
noncomputable section
open Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenJointNearCapCompiler
open U1011OriginalSixteenJointNearCapModulusConvolution
open U1011OriginalFifteenJointNativeRows U1011OriginalSixteenArithmeticEligibility
open P5U1011JointOverlap U1011SameRhoNativePrimeBoxDensity

theorem physicalDensity_eq_native_row_sum {n N : ℕ} {eta : ℚ}
    (h1 : 1 < N) (heta : 0 < eta) (E : ℕ × ℕ → Prop) :
    physicalDensitySum (modulusSupport n N eta E) (sigma n N eta E) =
      ∑ t ∈ ordinaryTuples n N E,
        (1 / (Nat.totient (fullPrefix t) : ℝ)) *
          actualSmallRosserPlusDensity N (Nat.ceil (Z n N eta t))
            (Z n N eta t) (D n N eta t) := by
  have hrow (t : Four) (ht : t ∈ ordinaryTuples n N E) :
      (∑ d ∈ support n N eta t, coefficient n N eta t d *
        (1 / (Nat.totient (fullPrefix t * d) : ℝ))) =
      (1 / (Nat.totient (fullPrefix t) : ℝ)) *
        actualSmallRosserPlusDensity N (Nat.ceil (Z n N eta t))
          (Z n N eta t) (D n N eta t) := by
    have hs := (Finset.mem_filter.mp ht).1
    have hz : Z n N eta t ≤ (slots t 3 : ℝ) := (compiled_legality h1 heta ht).2.2.1
    have hb := fullPrefix_coprime_lowered_sieve hs hz
    simp only [actualSmallRosserPlusDensity, reciprocalTotientDensity, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hdvd : d ∣ sieveProduct N (Nat.ceil (Z n N eta t)) := by
      have hd' := (Nat.mem_divisors.mp hd).1
      rwa [currentChen_actualSmallPrimeProduct_eq_sieveProduct N _ _ (Nat.le_ceil _)] at hd'
    have hcop := chenQuotient_allowed_coprime hb hdvd
    change coefficient n N eta t d * (1 / (Nat.totient (fullPrefix t * d) : ℝ)) =
      (1 / (Nat.totient (fullPrefix t) : ℝ)) *
        (coefficient n N eta t d / (Nat.totient d : ℝ))
    rw [Nat.totient_mul hcop, Nat.cast_mul]
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  have hnative : (∑ t ∈ ordinaryTuples n N E,
      (1 / (Nat.totient (fullPrefix t) : ℝ)) *
        actualSmallRosserPlusDensity N (Nat.ceil (Z n N eta t))
          (Z n N eta t) (D n N eta t)) =
      physicalDensitySum (modulusSupport n N eta E) (sigma n N eta E) := by
    have hp := exact_pushforward n N eta E (fun q => 1 / (Nat.totient q : ℝ))
    have heq : (∑ q ∈ modulusSupport n N eta E, sigma n N eta E q *
        (1 / (Nat.totient q : ℝ))) =
        physicalDensitySum (modulusSupport n N eta E) (sigma n N eta E) := by
      simp only [physicalDensitySum, div_eq_mul_inv, one_mul]
    rw [heq] at hp
    rw [← hp]
    apply Finset.sum_congr rfl
    intro t ht
    exact (hrow t ht).symm
  exact hnative.symm

theorem normalizedPhysicalDensity_eq_owner_sum {n N : ℕ} {eta : ℚ}
    (hN : 1 < N) (heta : 0 < eta) (E : ℕ × ℕ → Prop) :
    physicalDensitySum (modulusSupport n N eta E) (sigma n N eta E) *
      Real.log (N : ℝ) / singularSeries N =
      ∑ t ∈ ordinaryTuples n N E,
        (ownerDensity n N eta (coordinates N t) * Real.log (N : ℝ) /
          singularSeries N) / (Nat.totient (fullPrefix t) : ℝ) := by
  rw [physicalDensity_eq_native_row_sum hN heta E, Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [ownerDensity_at_native_tuple]
  ring

end
end ImbalancedChen.P5Z.U1011NativeDensityHarmonicTransport
