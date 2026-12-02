import ImbalancedChen.P2EnhancedLiteralTwentyOneComparison

open Finset Wu2008DoubleSieve
open ImbalancedChen.P2EnhancedLiteralSieveError
open ImbalancedChen.P2EnhancedLiteralTwentyOneTerms
open ImbalancedChen.P2EnhancedLiteralTwentyOneComparison
open ImbalancedChen.P2EnhancedTwentyOneQuotientFinite
open ImbalancedChen.P2EnhancedTwentyOneSameQWeighted
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418 (logarithmicIntegral)
open scoped Classical

example {N d p : ℕ} {z : ℝ} (hN : 4 ≤ N) (he : Even N) :
    p ∈ literalCarrier N d z ↔
      p < N ∧ p.Prime ∧ d ∣ N - p ∧
        ∀ q : ℕ, q.Prime → (q : ℝ) < z → ¬q ∣ (N - p) / d :=
  mem_literalCarrier_iff hN he

example {N d a : ℕ} {z : ℝ} (hN : 4 ≤ N) (he : Even N) :
    literalCount N (d * a) z =
      (((markedQuotients N d).filter (fun n => a ∣ n ∧
        ∀ q : ℕ, q.Prime → (q : ℝ) < z → ¬q ∣ n / a)).card : ℝ) :=
  literalCount_eq_markedQuotients hN he

example {N d p : ℕ} {z : ℝ} (hN : 4 ≤ N) (he : Even N)
    (hp : p.Prime) (hlt : p < N) (hd : d ∣ N - p) (hunit : (N - p) / d = 1) :
    p ∈ literalCarrier N d z :=
  (mem_literalCarrier_iff hN he).mpr ⟨hlt, hp, hd, fun _ hq _ h =>
    hq.ne_one (Nat.dvd_one.mp (hunit ▸ h))⟩

example (N d : ℕ) (a b c e f : ℝ) :
    literalLocal N d a b c e f =
      4 * literalCount N d a + literalCount N d b -
      literalSingle N d a f - literalSingle N d a c - literalSingle N d a e +
      (∑ q ∈ primeWindow 1 c e, ∑ p ∈ primeWindow 1 a b,
        if p < q then literalCount N (d * p * q) a else 0) +
      (∑ q ∈ primeWindow 1 a c, ∑ p ∈ primeWindow 1 a c,
        if p < q then literalCount N (d * p * q) a else 0) +
      (secondFunctionalMotherPrefixIndices.map fun i =>
        ((secondFunctionalMotherGammaWords i).map (literalWord N d a b c e f)).sum).sum := by
  unfold literalLocal literalSwitched literalPair
  ring

example {N d : ℕ} {eta : ℝ}
    (hN : 1 < N) (hd : 0 < d) (hdN : d ≤ N) (heta : 0 < eta)
    (hold : ∀ q ∈ d.primeFactors, (N : ℝ) ^ eta ≤ (q : ℝ))
    (hsize : (d : ℝ) * (N : ℝ) ^ eta ≤ N) :
    ((exceptionalOutputs N d).card : ℝ) ≤
      (1 / eta + Real.log N / Real.log 2) * (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ eta) :=
  exceptionalOutputs_card_le hN hd hdN heta hold hsize

example {N d : ℕ} {eta a b c e f : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta)
    (hac : a ≤ c) (hcut : (N : ℝ) ^ eta ≤ a) :
    quotientLocal N d N a b c e f ≤ literalLocal N d a b c e f +
      32 * (max 1 (1 / eta)) ^ 6 * (exceptionalOutputs N d).card :=
  masked_local_le_literal_add hN he hd heta hac hcut

example {ι : Type*} {eta epsilon : ℝ} (heta : 0 < eta) (hepsilon : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (Q : ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ), Q ≤ (N : ℝ) →
      (∀ j ∈ E, 0 < B j) → (∀ j ∈ E, 0 ≤ weight j) →
      (∀ j ∈ E, 1 < Q / (B j : ℝ)) →
      (∀ j ∈ E, ∀ p ∈ (B j).primeFactors, (N : ℝ) ^ eta ≤ (p : ℝ)) →
      (∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) (227/50)) →
      5 * (∑ j ∈ E, weight j * literalCount N (B j) (cutoff Q (B j) (11/5))) ≤
        (∑ j ∈ E, weight j * literalLocalAtQ N Q (B j)) +
          epsilon * (4 * logarithmicIntegral N *
            ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
              ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) :=
  twentyOne_literal_comparison_on_labels heta hepsilon

#print axioms ImbalancedChen.P2EnhancedLiteralSieveError.mem_exceptionalOutputs
#print axioms ImbalancedChen.P2EnhancedLiteralSieveError.exceptionalOutputs_card_le
#print axioms ImbalancedChen.P2EnhancedLiteralSieveError.literalCount_eq_markedQuotients
#print axioms ImbalancedChen.P2EnhancedLiteralSieveError.masked_tuple_sum_difference
#print axioms ImbalancedChen.P2EnhancedLiteralTwentyOneTerms.literal_single_difference
#print axioms ImbalancedChen.P2EnhancedLiteralTwentyOneTerms.literal_pair_difference
#print axioms ImbalancedChen.P2EnhancedLiteralTwentyOneTerms.literal_word_difference
#print axioms ImbalancedChen.P2EnhancedLiteralTwentyOneComparison.masked_local_le_literal_add
#print axioms ImbalancedChen.P2EnhancedLiteralTwentyOneComparison.twentyOne_literal_comparison_on_labels
