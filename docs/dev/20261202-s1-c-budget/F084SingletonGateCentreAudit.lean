import ImbalancedChen.P2EnhancedSingletonGateCentre

open Finset ImbalancedChen Wu2008DoubleSieve
open ImbalancedChen.P2EnhancedSingletonAffineGate ImbalancedChen.P2EnhancedTwentyOneSameQWeighted
open ImbalancedChen.P2EnhancedNativeLowerResidualFactor ImbalancedChen.P2EnhancedSingletonSignedAP
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open scoped Classical

example {k r : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ell s₀ t : ℝ) (hs : 0 < s₀) (ht : 0 < t)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ n₀ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ cap : ℕ,
      ∀ {ι : Type} (E : Finset ι) (b : ι → Fin k → ℕ) (p : ι → ℕ) (q : ι → Fin r → ℕ)
      (assign : ι → Grid k r n),
        Set.InjOn (fun j => primeSlots (b j) (p j) (q j)) E →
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
        (∑ j ∈ E.filter (fun j => assign j ∉ innerCells k r n ρ ell s₀ t),
          1 / (Nat.totient (((∏ i, b j i) * p j) * ∏ i, q j i) : ℝ)) < eta := by
  exact exists_singleton_crossing_totient_mass_lt hρ hρ₁ ell s₀ t hs ht eta heta

example
    (N cap X rank : ℕ) (Q w : ℝ) (m : ℕ) (hm : RoughPrimeSupportedAt w m) :
    let S := actualSmallRosserSupport N cap w
    let beta := if Even rank then actualSmallRosserMinus N cap w (Q / (m : ℝ))
      else actualSmallRosserPlus N cap w (Q / (m : ℝ))
    singletonCellSmallTest N cap X rank Q w m =
      (∑ e ∈ S, beta e * (if X < m * e then
        (MathlibNt.SieveTheory.BombieriVinogradov.primesInAP N (m * e) N : ℝ) else 0)) +
      (∑ e ∈ S, beta e * (if m * e ≤ X then logarithmicIntegral N / Nat.totient (m * e) else 0)) -
      logarithmicIntegral N / Nat.totient m *
        singletonCellSmallDensity N cap rank w (Q / (m : ℝ)) := by
  exact singletonCellSmallTest_eq_long_count_add_short_centre_sub_centre N cap X rank Q w m hm

example {k r : ℕ} {ρ ell s₀ t : ℝ} (hs : 0 < s₀)
    (hρ : 0 < ρ) (hgate : 2 ≤ s₀ * (1 - 1 / t)) (v : Slot k r → ℝ)
    (hreg : region (k := k) (r := r) ρ ell s₀ t v)
    (hz : ρ ≤ (ell - oldMass (k := k) (r := r) v) / s₀) :
    (if Even r then 2 * ρ else ρ) ≤
      ell - oldMass (k := k) (r := r) v - inserted (k := k) (r := r) v -
        roughMass (k := k) (r := r) v := by
  exact region_residual_exponent hs hρ hgate v hreg hz

example {k r : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ell s₀ t : ℝ) (hell : ell ≤ 1)
    (hs : 0 < s₀) (ht : 0 < t) (hgate : 2 ≤ s₀ * (1 - 1 / t))
    (eps : ℝ) (heps : 0 < eps) :
    ∃ n₀ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, Even N →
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
            (logarithmicIntegral N / Nat.totient m) *
              singletonCellSmallDensity N cap d.primeFactors.card ((N : ℝ) ^ ρ) (Q / (m : ℝ))| ≤
          eps * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ)) := by
  exact exists_singleton_crossing_uncut_centre_le hρ hρ₁ ell s₀ t hell hs ht hgate eps heps

example {k : ℕ} {ρ ell s₀ t : ℝ} (hs : 0 < s₀)
    (hρ : 0 < ρ) (hgate : 2 ≤ s₀ * (1 - 1 / t)) (v : Slot k 1 → ℝ)
    (hreg : region (k := k) (r := 1) ρ ell s₀ t v)
    (hz : ρ ≤ (ell - oldMass (k := k) (r := 1) v) / s₀) :
    ρ ≤ ell - oldMass (k := k) (r := 1) v - inserted (k := k) (r := 1) v -
      roughMass (k := k) (r := 1) v := by
  simpa only [Nat.not_even_one, if_false] using region_residual_exponent hs hρ hgate v hreg hz

#print axioms ImbalancedChen.exists_p1_actualSmallRosserPlusDensity_endpoint_normalized_bound
#print axioms ImbalancedChen.P2EnhancedSingletonAffineGate.exists_singleton_crossing_totient_mass_lt
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.singletonCellSmallTest_eq_long_count_add_short_centre_sub_centre
#print axioms ImbalancedChen.P2EnhancedSingletonSignedAP.exists_singleton_uncut_centre_reserve
#print axioms ImbalancedChen.P2EnhancedSingletonAffineGate.region_residual_exponent
#print axioms ImbalancedChen.P2EnhancedSingletonAffineGate.exists_singleton_crossing_uncut_centre_le
