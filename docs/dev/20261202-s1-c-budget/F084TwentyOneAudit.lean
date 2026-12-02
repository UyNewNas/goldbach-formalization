import ImbalancedChen.P2EnhancedTwentyOneSourceComparison

open Finset Wu2008DoubleSieve
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418 (logarithmicIntegral)
open ImbalancedChen.P2EnhancedPrefixMaskDefect
open ImbalancedChen.P2EnhancedTwentyOneSameQWeighted
open ImbalancedChen.P2EnhancedTwentyOneSourceComparison

example (x y z w : ℕ) :
    (if x + y + z + w = 0 then (5 : ℝ) else 0) ≤ secondFunctionalMotherScalar x y z w :=
  secondFunctionalMother_scalar x y z w

example (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 20 =
      (if x = 0 ∧ y = 0 ∧ z = 1 then w-3 else 0) :=
  secondFunctionalMother_gamma20_formula x y z w

example (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 21 =
      (if x = 0 ∧ y = 0 ∧ z = 0 then w-5 else 0) :=
  secondFunctionalMother_gamma21_formula x y z w

example (N d : ℕ) (l : List ℕ) :
    ((secondFunctionalMotherPrefixCarrier N d l).filter
      (fun ell => (N - ell) / (d * l.prod) = 1)) ⊆ quotientCarrier N d l := by
  classical
  exact unit_prefix_subset_quotient N d l

example {N d ell : ℕ} {l : List ℕ}
    (hclean : ((N - ell) / (d * l.prod)).Coprime (d * N))
    (hmem : ell ∈ quotientCarrier N d l) :
    ∀ q : ℕ, q.Prime → (q : ℝ) < l.getD (l.length - 2) 0 →
      ¬ q ∣ (N - ell) / (d * l.prod) :=
  ((mem_quotientCarrier_iff_of_coprime hclean).mp hmem).2.2.2

example {eta epsilon : ℝ} (heta : 0 < eta) (hepsilon : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (Q : ℝ) (D : Finset ℕ) (sigma : ℕ → ℝ), Q ≤ (N : ℝ) →
      (∀ d ∈ D, 0 < d) → (∀ d ∈ D, 0 ≤ sigma d) →
      (∀ d ∈ D, 1 < Q / (d : ℝ)) →
      (∀ d ∈ D, ∀ q ∈ d.primeFactors, (N : ℝ) ^ eta ≤ (q : ℝ)) →
      (∀ d ∈ D, (N : ℝ) ^ eta ≤ cutoff Q d (227/50)) →
      5 * Phi N Q D sigma (11/5) ≤
        weightedQuotient N Q D sigma + epsilon * Theta N Q D sigma :=
  twentyOne_source_comparison heta hepsilon

example {ι : Type*} {eta epsilon : ℝ} (heta : 0 < eta) (hepsilon : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (Q : ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ), Q ≤ (N : ℝ) →
      (∀ j ∈ E, 0 < B j) → (∀ j ∈ E, 0 ≤ weight j) →
      (∀ j ∈ E, 1 < Q / (B j : ℝ)) →
      (∀ j ∈ E, ∀ p ∈ (B j).primeFactors, (N : ℝ) ^ eta ≤ (p : ℝ)) →
      (∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) (227/50)) →
      5 * (∑ j ∈ E, weight j *
          (sieveCount N (B j) (B j * N) (cutoff Q (B j) (11/5)) : ℝ)) ≤
        (∑ j ∈ E, weight j * localQuotient N Q (B j)) +
          epsilon * (4 * logarithmicIntegral N *
            ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
              ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) :=
  twentyOne_source_comparison_on_labels heta hepsilon

#print axioms Wu2008DoubleSieve.secondFunctionalMother_scalar
#print axioms Wu2008DoubleSieve.secondFunctionalMother_gamma20_formula
#print axioms Wu2008DoubleSieve.secondFunctionalMother_gamma21_formula
#print axioms ImbalancedChen.P2EnhancedPrefixMaskDefect.mem_quotientCarrier_iff_of_coprime
#print axioms ImbalancedChen.P2EnhancedPrefixMaskDefect.unit_prefix_subset_quotient
#print axioms ImbalancedChen.P2EnhancedTwentyOneQuotientFinite.twentyOne_quotient_finite
#print axioms ImbalancedChen.P2EnhancedCollisionThetaPayment.collision_theta_payment
#print axioms ImbalancedChen.P2EnhancedTwentyOneSourceComparison.bad_primes_theta_payment
#print axioms ImbalancedChen.P2EnhancedTwentyOneSourceComparison.twentyOne_source_comparison
#print axioms ImbalancedChen.P2EnhancedTwentyOneSourceComparison.twentyOne_source_comparison_on_labels
