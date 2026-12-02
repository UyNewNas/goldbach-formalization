import ImbalancedChen.P2EnhancedNegativeSingletonBase

open Finset Wu2008DoubleSieve
open ImbalancedChen
open ImbalancedChen.P2EnhancedSingletonNativeLower
open ImbalancedChen.P2EnhancedSingletonBaseIntegral
open ImbalancedChen.P2EnhancedNegativeSingletonBase
open ImbalancedChen.P2EnhancedTwentyOneManuscript
open ImbalancedChen.P2EnhancedTwentyOneSameQWeighted
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open scoped Classical Interval

example (s0 t : ℝ) :
    singletonBase s0 t =
      ∫ u in (1 / s0)..(1 / t), Real.log (s0 * (1 - u) - 1) / (u * (1 - u)) :=
  rfl

example (N d cap : ℕ) (Q s0 t : ℝ) :
    singletonRemainder N d cap Q s0 t =
      ∑ p ∈ primeWindow (d * N) (cutoff Q d s0) (cutoff Q d t),
        ∑ k ∈ actualSmallRosserSupport ((d * p) * N) cap (cutoff Q d s0),
          actualSmallRosserMinus ((d * p) * N) cap (cutoff Q d s0)
            (Q / ((d * p : ℕ) : ℝ)) k * primeAPError N ((d * p) * k) N :=
  rfl

example {N d cap k : ℕ} {z Q : ℝ} (hd : 0 < d)
    (hk : actualSmallRosserMinus (d * N) cap z (Q / (d : ℝ)) k ≠ 0) :
    ((d * k : ℕ) : ℝ) < Q :=
  active_native_modulus_lt hd hk

example (N d cap : ℕ) (z R : ℝ) (hcap : z ≤ (cap : ℝ)) (hR : 1 < R) (hzR : z ≤ R) :
    logarithmicIntegral N / (Nat.totient d : ℝ) *
      actualSmallRosserMinusDensity (d * N) cap z R + nativeRemainder N d cap z R ≤
      (sieveCount N d (d * N) z : ℝ) :=
  native_density_add_remainder_le_sieveCount N d cap z R hcap hR hzR

example {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N d cap : ℕ, T ≤ N → Even N → 0 < d →
      ∀ Q s0 t : ℝ, Q ≤ (N : ℝ) → 1 < Q / (d : ℝ) → 2 ≤ t → t ≤ s0 → s0 ≤ 5 →
      2 ≤ s0 * (1 - 1 / t) → (N : ℝ) ^ η ≤ cutoff Q d s0 → cutoff Q d s0 ≤ cap →
      (∀ q ∈ d.primeFactors, (N : ℝ) ^ η ≤ (q : ℝ)) →
      (singletonBase s0 t - ε) * atomTheta N d (Q / (d : ℝ)) +
        singletonRemainder N d cap Q s0 t ≤
          manuscriptSingle N d (cutoff Q d s0) (cutoff Q d t) :=
  negative_singleton_base_with_signed_remainder hη hε

example {ι : Type*} {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    let s0 : ℝ := 227/50
    let t : Fin 3 → ℝ := ![11/5, 29/10, 61/25]
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N cap : ℕ, T ≤ N → Even N →
      ∀ (Q : ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ),
      Q ≤ (N : ℝ) →
      (∀ j ∈ E, 0 < B j ∧ 0 ≤ weight j ∧ 1 < Q / (B j : ℝ)) →
      (∀ j ∈ E, (N : ℝ) ^ η ≤ cutoff Q (B j) s0 ∧ cutoff Q (B j) s0 ≤ cap) →
      (∀ j ∈ E, ∀ p ∈ (B j).primeFactors, (N : ℝ) ^ η ≤ (p : ℝ)) →
      ((∑ i : Fin 3, singletonBase s0 (t i)) - ε) *
        (4 * logarithmicIntegral N * ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
          ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) +
        (∑ j ∈ E, weight j * ∑ i : Fin 3, singletonRemainder N (B j) cap Q s0 (t i)) ≤
      ∑ j ∈ E, weight j * ∑ i : Fin 3,
        manuscriptSingle N (B j) (cutoff Q (B j) s0) (cutoff Q (B j) (t i)) := by
  intro s0 t
  obtain ⟨T, hT, h⟩ := three_negative_singletons_with_signed_remainder (ι := ι) hη hε
  refine ⟨T, hT, fun N cap hNT he Q E B weight hQN => ?_⟩
  exact h N cap hNT he Q s0 t E B weight hQN (by norm_num [s0])
    (by intro i; fin_cases i <;> norm_num [s0, t])

#print axioms ImbalancedChen.P2EnhancedSingletonNativeLower.active_native_modulus_lt
#print axioms ImbalancedChen.P2EnhancedSingletonNativeLower.native_density_add_remainder_le_sieveCount
#print axioms ImbalancedChen.P2EnhancedSingletonNativeLower.native_density_firstInterval
#print axioms ImbalancedChen.P2EnhancedSingletonNativeLower.native_log_lower
#print axioms ImbalancedChen.P2EnhancedSingletonBaseIntegral.singleton_prime_multiplier
#print axioms ImbalancedChen.P2EnhancedNegativeSingletonBase.native_singleton_le_manuscript
#print axioms ImbalancedChen.P2EnhancedNegativeSingletonBase.negative_singleton_base_with_signed_remainder
#print axioms ImbalancedChen.P2EnhancedNegativeSingletonBase.three_negative_singletons_with_signed_remainder
