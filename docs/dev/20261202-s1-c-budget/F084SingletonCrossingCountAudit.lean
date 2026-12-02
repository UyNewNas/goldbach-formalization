import ImbalancedChen.P2EnhancedSingletonCrossingCount

noncomputable section

open Finset ImbalancedChen
open ImbalancedChen.P2EnhancedSingletonSignedAP ImbalancedChen.P2EnhancedSingletonAffineGate
open ImbalancedChen.P2EnhancedNativeLowerResidualFactor ImbalancedChen.P2EnhancedTwentyOneSameQWeighted
open Wu2008DoubleSieve
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open scoped Classical

example (N M z : ℕ) (P : Finset ℕ) (hEven : Even N)
    (hP : ∀ p ∈ P, ¬p ∣ N) {p : ℕ} (hp : p.Prime) :
    (singletonJointSieve N M z P hEven hP).nu p = (singletonRootCount P p : ℝ) / p :=
  singletonJointSieve_nu_prime N M z P hEven hP hp

example (N M z : ℕ) (P : Finset ℕ) (hz : 0 < z) (hEven : Even N)
    (hP : ∀ p ∈ P, ¬p ∣ N) :
    (∑ p ∈ singletonJointPrimes M z,
      (singletonJointSieve N M z P hEven hP).nu p * Real.log (p : ℝ)) ≤ 4 * Real.log (z : ℝ) :=
  singletonJointSieve_logMoment_le N M z P hz hEven hP

example {θ : ℝ} (hθ : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ∀ (M cap : ℕ) (y : ℝ), 0 < M → (M : ℝ) ≤ (N : ℝ) ^ θ →
        y ≤ (N : ℝ) → y ≤ (cap : ℝ) →
        (∀ p ∈ actualSmallPrimeFinset N cap y, p.Coprime M) →
        singletonSiftedPrimeCount N M (actualSmallPrimeFinset N cap y) ≤
          C * ((N : ℝ) / (Nat.totient M : ℝ) / Real.log (N : ℝ) *
            actualSmallEulerProduct N cap y) :=
  exists_singletonSiftedPrimeCount_le_euler_scale hθ

example {ρ ell : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hell : ell < 1) :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ∀ cap : ℕ, (N : ℝ) ^ ρ ≤ (cap : ℝ) → ∀ (rank m : ℕ) (u : ℝ),
        RoughPrimeSupportedAt ((N : ℝ) ^ ρ) m → m.Coprime N →
        (if Even rank then 2 * ρ else ρ) ≤ u → u ≤ 1 →
        (N : ℝ) ^ u = (N : ℝ) ^ ell / (m : ℝ) →
        |singletonCellSignedCount N cap rank ((N : ℝ) ^ ell) ((N : ℝ) ^ ρ) m| ≤
          C * ((N : ℝ) * singularSeries N / Real.log (N : ℝ) ^ 2) *
            (1 / (Nat.totient m : ℝ)) :=
  exists_singletonCellSignedCount_abs_le hρ hρ₁ hell

example {k r : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ell s₀ t : ℝ) (hell : ell < 1)
    (hs : 0 < s₀) (ht : 0 < t) (hgate : 2 ≤ s₀ * (1 - 1 / t))
    (eps : ℝ) (heps : 0 < eps) :
    ∃ n₀ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, Even N →
      ∀ cap : ℕ, (N : ℝ) ^ ρ ≤ (cap : ℝ) →
      ∀ {ι : Type} (E : Finset ι) (b : ι → Fin k → ℕ) (p : ι → ℕ) (q : ι → Fin r → ℕ)
      (assign : ι → Grid k r n) (weight : ι → ℝ),
        Set.InjOn (fun j => primeSlots (b j) (p j) (q j)) E →
        (∀ j ∈ E, |weight j| ≤ 1) →
        (∀ j ∈ E, ∀ i, (b j i).Prime ∧ ¬b j i ∣ N ∧ (N : ℝ) ^ ρ ≤ (b j i : ℝ)) →
        (∀ j ∈ E, (p j).Prime) → (∀ j ∈ E, ∀ i, (q j i).Prime) →
        (∀ j ∈ E, let B := ∏ i, b j i
          let Q := (N : ℝ) ^ ell
          let z := cutoff Q B s₀
          (N : ℝ) ^ ρ ≤ z ∧ p j ∈ primeWindow (B * N) z (cutoff Q B t) ∧ StrictAnti (q j) ∧
            lowerRoughWeight ((B * p j) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p j : ℕ) : ℝ))
              (∏ i, q j i) ≠ 0) →
        (∀ j ∈ E, actualPrimeTupleLog N (primeSlots (b j) (p j) (q j)) ∈
          logPrimeMeshCell 0 1 n (assign j)) →
        |∑ j ∈ E.filter (fun j => assign j ∉ innerCells k r n ρ ell s₀ t),
          let B := ∏ i, b j i
          let d := ∏ i, q j i
          let Q := (N : ℝ) ^ ell
          let z := cutoff Q B s₀
          let m := (B * p j) * d
          weight j * lowerRoughWeight ((B * p j) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p j : ℕ) : ℝ)) d *
            singletonCellSignedCount N cap d.primeFactors.card Q ((N : ℝ) ^ ρ) m| ≤
          eps * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ)) :=
  exists_singleton_crossing_signed_count_abs_le (k := k) (r := r) hρ hρ₁ ell s₀ t hell hs ht hgate eps heps

#print axioms singletonJointSieve_nu_prime
#print axioms singletonJointSieve_logMoment_le
#print axioms exists_singletonSiftedPrimeCount_le_euler_scale
#print axioms exists_singletonCellSignedCount_abs_le
#print axioms exists_singleton_crossing_signed_count_abs_le

end
