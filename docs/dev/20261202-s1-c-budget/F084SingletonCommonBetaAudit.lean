import ImbalancedChen.P2EnhancedSingletonCommonBeta

noncomputable section

open Finset ImbalancedChen Wu2008DoubleSieve
open ImbalancedChen.P2EnhancedSingletonNativeLower ImbalancedChen.P2EnhancedSingletonSignedAP
open ImbalancedChen.P2EnhancedNativeLowerResidualFactor
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open scoped Classical

example (N d : ℕ) (z : ℝ)
    (S : Finset ℕ) (beta : ℕ → ℝ) (hcop : ∀ k ∈ S, d.Coprime k)
    (hweight : ∀ n : ℕ, physicalDivisorSum S beta n ≤ (if Sifted (d * N) n z then 1 else 0)) :
    logarithmicIntegral N / (Nat.totient d : ℝ) * physicalDensitySum S beta +
      (∑ k ∈ S, beta k * primeAPError N (d * k) N) ≤ (sieveCount N d (d * N) z : ℝ) :=
  physical_density_add_remainder_le_sieveCount N d z S beta hcop hweight

example (M cap : ℕ) (w z R : ℝ)
    (hR : 1 < R) (hzR : z ≤ R) (d : ℕ) :
    fixedEvenRoughCoefficient (singletonRetainEven R) M cap w z d = lowerRoughWeight M cap w z R d :=
  singletonRetainEven_eq_native_lower_rough M cap w z R hR hzR d

example (M cap : ℕ) (z R : ℝ)
    (hR : 1 < R) (hzR : z ≤ R) :
    reciprocalTotientDensity (fixedEvenRoughSupport (singletonRetainEven R) M cap 0 z)
      (fixedEvenRoughCoefficient (singletonRetainEven R) M cap 0 z) =
        actualSmallRosserMinusDensity M cap z R :=
  singletonRetainEven_full_density M cap z R hR hzR

example {M cap d e : ℕ} {w z R B : ℝ}
    (hR : 1 < R) (hzR : z ≤ R) (he : e ∈ actualSmallRosserSupport M cap w)
    (hd : lowerRoughWeight M cap w z R d ≠ 0) :
    actualLowerSmallRoughRho (singletonRetainEven R) M cap w z B (e * d) =
      lowerRoughWeight M cap w z R d *
        (if Even d.primeFactors.card then actualSmallRosserMinus M cap w B e
          else actualSmallRosserPlus M cap w B e) :=
  singleton_common_beta_at_native_factors hR hzR he hd

example {M cap q : ℕ} {w z R B : ℝ}
    (hR : 1 < R) (hzR : z ≤ R)
    (hq : actualLowerSmallRoughRho (singletonRetainEven R) M cap w z B q ≠ 0) :
    (q : ℝ) < R * B :=
  singleton_common_beta_modulus_lt hR hzR hq

example (rMin rMax reserve epsilonMax : ℝ)
    (hrMin : 0 < rMin) (hrange : rMin ≤ rMax) (hreserve : 0 < reserve) (hMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 8 ∧ epsilon < epsilonMax ∧ epsilon ^ 2 ≤ rMin ∧
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ M cap : ℕ, 0 < M → Even M →
        ∀ r ∈ Set.Icc rMin rMax, ∀ R : ℝ,
          let w := (N : ℝ) ^ (epsilon ^ 2)
          let z := (N : ℝ) ^ r
          let B := (N : ℝ) ^ epsilon
          let S := actualLowerSmallRoughModuli (singletonRetainEven R) M cap w z
          let rho := actualLowerSmallRoughRho (singletonRetainEven R) M cap w z B
          z ≤ (cap : ℝ) → 1 < R → z ≤ R →
          (∀ n : ℤ, physicalDivisorSum S rho n.natAbs ≤ actualSmallRoughIndicator M z n) ∧
          (∀ q, |rho q| ≤ 1) ∧
          (∀ q, rho q ≠ 0 → (q : ℝ) < R * B) ∧
          actualSmallRosserMinusDensity M cap z R - reserve * singularSeries M / Real.log (N : ℝ) ≤
            physicalDensitySum S rho :=
  exists_singleton_common_beta_minorant_density rMin rMax reserve epsilonMax hrMin hrange hreserve hMax

example (rMin rMax reserve epsilonMax : ℝ)
    (hrMin : 0 < rMin) (hrange : rMin ≤ rMax) (hreserve : 0 < reserve) (hMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 8 ∧ epsilon < epsilonMax ∧ epsilon ^ 2 ≤ rMin ∧
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N → ∀ d cap : ℕ, 0 < d →
        ∀ r ∈ Set.Icc rMin rMax, ∀ R : ℝ,
          let w := (N : ℝ) ^ (epsilon ^ 2)
          let z := (N : ℝ) ^ r
          let B := (N : ℝ) ^ epsilon
          z ≤ (cap : ℝ) → 1 < R → z ≤ R →
          logarithmicIntegral N / (Nat.totient d : ℝ) *
            (actualSmallRosserMinusDensity (d * N) cap z R -
              reserve * singularSeries (d * N) / Real.log (N : ℝ)) +
                singletonCommonBetaRemainder N d cap w z R B ≤
            (sieveCount N d (d * N) z : ℝ) :=
  exists_singleton_common_beta_child_lower rMin rMax reserve epsilonMax hrMin hrange hreserve hMax

#print axioms physical_density_add_remainder_le_sieveCount
#print axioms singletonRetainEven_eq_native_lower_rough
#print axioms singletonRetainEven_full_density
#print axioms singleton_common_beta_at_native_factors
#print axioms singleton_common_beta_modulus_lt
#print axioms exists_singleton_common_beta_minorant_density
#print axioms exists_singleton_common_beta_child_lower

end
