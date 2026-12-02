import ImbalancedChen.P2EnhancedSingletonTwoFormNormalizer

open Finset ImbalancedChen
open ImbalancedChen.P2EnhancedSingletonSignedAP
open scoped Classical

example (N M : ℕ) (P : Finset ℕ) {d : ℕ} (hd : Squarefree d)
    (hM : ∀ p ∈ d.primeFactors, ¬p ∣ M)
    (hN : ∀ p ∈ d.primeFactors, p ∈ P → ¬p ∣ N) :
    (singletonBadResidues N M P d).card = ∏ p ∈ d.primeFactors, singletonRootCount P p := by
  exact singletonBadResidues_card N M P hd hM hN

example (N M k p : ℕ) (P : Finset ℕ) (hk : M * k ≤ N) :
    singletonForbidden N M P p (k : ZMod p) ↔
      p ∣ N - M * k ∨ (p ∈ P ∧ p ∣ k) := by
  exact singletonForbidden_natCast_iff N M k p P hk

example (N M : ℕ) (P : Finset ℕ) (X : ℕ) {d : ℕ}
    (hd : Squarefree d) (hM : ∀ p ∈ d.primeFactors, ¬p ∣ M)
    (hN : ∀ p ∈ d.primeFactors, p ∈ P → ¬p ∣ N) :
    |(singletonJointDivisorCount N M P X d : ℝ) -
        ((∏ p ∈ d.primeFactors, singletonRootCount P p : ℕ) : ℝ) * (X : ℝ) / d| ≤
      ((∏ p ∈ d.primeFactors, singletonRootCount P p : ℕ) : ℝ) := by
  exact singletonJointDivisorCount_error N M P X hd hM hN

example (N M z : ℕ) (P : Finset ℕ)
    (hm : 0 < M) (hEven : Even N) (hP : ∀ p ∈ P, ¬p ∣ N)
    (hcop : ∀ p ∈ P, p.Coprime M) {L : ℕ} (hL : 1 ≤ L) :
    singletonSiftedPrimeCount N M P ≤
      ((N / M + 1 : ℕ) : ℝ) / finiteSelbergNormalizer (singletonJointSieve N M z P hEven hP) L +
        (L : ℝ) ^ 8 + z := by
  exact singletonSiftedPrimeCount_le_jointSelberg N M z P hm hEven hP hcop hL

example (N M z : ℕ) (P : Finset ℕ) (hEven : Even N)
    (hP : ∀ p ∈ P, ¬p ∣ N) :
    let s := singletonJointSieve N M z P hEven hP
    let S := singletonJointPrimes M z
    (∏ p ∈ S, (1 - s.nu p)) =
      (∏ p ∈ S, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ S.filter (· ∈ P), (1 - 1 / ((p : ℝ) - 1))) := by
  exact singletonJointSieve_euler_eq N M z P hEven hP

example (s : BoundingSieve) {L : ℕ} (hL : 1 < L)
    (hmoment : 2 * (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log (p : ℝ)) ≤
      Real.log (L : ℝ)) :
    (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) / 2 ≤ finiteSelbergNormalizer s L := by
  exact finiteSelbergNormalizer_ge_half_euler_of_logMoment s hL hmoment

example
    (N M z : ℕ) (P : Finset ℕ) (hm : 0 < M) (hEven : Even N)
    (hP : ∀ p ∈ P, ¬p ∣ N) (hcop : ∀ p ∈ P, p.Coprime M)
    {L : ℕ} (hL : 1 < L)
    (hmoment : 2 * (∑ p ∈ singletonJointPrimes M z,
      (singletonJointSieve N M z P hEven hP).nu p * Real.log (p : ℝ)) ≤ Real.log (L : ℝ)) :
    singletonSiftedPrimeCount N M P ≤
      2 * ((N / M + 1 : ℕ) : ℝ) *
        ((∏ p ∈ singletonJointPrimes M z, (1 - 1 / (p : ℝ))) *
          (∏ p ∈ (singletonJointPrimes M z).filter (· ∈ P), (1 - 1 / ((p : ℝ) - 1)))) +
        (L : ℝ) ^ 8 + z := by
  exact P2EnhancedSingletonSignedAP.singletonSiftedPrimeCount_le_jointEuler N M z P hm hEven hP hcop hL hmoment

#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonBadResidues_card
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonForbidden_natCast_iff
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonJointDivisorCount_error
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonSiftedPrimeCount_le_jointSelberg
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonJointSieve_euler_eq
#print axioms ImbalancedChen.finiteSelbergNormalizer_ge_half_euler_of_logMoment
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonSiftedPrimeCount_le_jointEuler
