import ImbalancedChen.P5OriginalU5PhysicalSupport
import ImbalancedChen.P4BPrimorialDivisorEnvelope
import ImbalancedChen.PowerErrorBudget

/-!
# Recentring the original U5 signed error

The modulus-prime correction has negligible cost over every subcarrier of
the same physical coefficient. A bound on the prime factors and the
reciprocal-totient mass replaces a bound on the products of those factors.
-/

namespace ImbalancedChen.P5OriginalU5CausalFinite

noncomputable section

open Filter
open scoped Classical BigOperators

theorem physicalModuli_primeFactors_lt {N : ℕ} (hN : 2 ≤ N) {β : ℝ}
    (P : (ℕ × ℕ) → List ℕ → Bool) (hw : smallCutoff N β ≤ cutoff N)
    {q p : ℕ} (hq : q ∈ physicalModuli N β P) (hp : p ∈ q.primeFactors) :
    (p : ℝ) < (N : ℝ) ^ (19 / 125 : ℝ) := by
  obtain ⟨t, ht, k, hk, rfl⟩ := mem_physicalModuli.mp hq
  have hprime := chenY5PrimeSelector_ordered_prime_data ht
  have hband := (Finset.mem_filter.mp ht).2.2.2
  have pp := Nat.prime_of_mem_primeFactors hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  rcases pp.dvd_mul.mp pd with hm | hk'
  · rcases pp.dvd_mul.mp hm with h₁ | h₂
    · rw [(Nat.prime_dvd_prime_iff_eq pp hprime.1).mp h₁]
      exact (Nat.cast_lt.mpr hprime.2.2).trans hband
    · rwa [(Nat.prime_dvd_prime_iff_eq pp hprime.2.1).mp h₂]
  · have hdiv := Nat.dvd_of_mem_divisors (quotient_mem_primorial (P t) hw hk)
    have hs := mem_sievePrimes.mp (prime_mem_sievePrimes_of_dvd pp (hk'.trans hdiv))
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    exact (Nat.lt_ceil.mp hs.1).trans_le (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))

theorem physicalModuli_mem_primorial {N : ℕ} (hN : 2 ≤ N) {β : ℝ}
    (P : (ℕ × ℕ) → List ℕ → Bool) (hw : smallCutoff N β ≤ cutoff N)
    {q : ℕ} (hq : q ∈ physicalModuli N β P) : q ∈ (sieveProduct N N).divisors := by
  obtain ⟨_, hsq, hcop⟩ := physicalModuli_data P hw hq
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ (19 / 125 : ℝ) ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1
      (show (19 / 125 : ℝ) ≤ 1 by norm_num)
  refine Nat.mem_divisors.mpr ⟨?_, (sieveProduct_squarefree N N).ne_zero⟩
  apply (squarefree_dvd_iff_primeFactors_dvd hsq).mpr
  intro p hp
  have hpP := Nat.prime_of_mem_primeFactors hp
  have hpN := hcop.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)
  exact Finset.dvd_prod_of_mem (fun l : ℕ => l) (mem_sievePrimes.mpr
    ⟨by exact_mod_cast (physicalModuli_primeFactors_lt hN P hw hq hp).trans_le hpow,
      hpP, hpP.coprime_iff_not_dvd.mp hpN⟩)

theorem prefixAPError_eq_primitive_sub_modulusPrime (N q : ℕ) :
    chenQuotientPrimeAPError N ((chenPrimePrefix N).card : ℝ) q =
      finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q -
        chenPrimeDivisorCount N q / (Nat.totient q : ℝ) := by
  have hAP : finiteCongruenceMass (chenPrimePrefix N) (fun _ => 1) N q =
      chenPrimeAPCount N N q := by simp [finiteCongruenceMass, chenPrimeAPCount]
  rw [finitePrimitiveDiscrepancy, hAP, chenPrimePrefix_coprime_mass]
  unfold chenQuotientPrimeAPError
  ring

theorem exists_physicalModuli_reciprocal_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → Even N → ∀ (β : ℝ)
      (P : (ℕ × ℕ) → List ℕ → Bool), smallCutoff N β ≤ cutoff N →
        (∑ q ∈ physicalModuli N β P, 1 / (Nat.totient q : ℝ)) ≤ C * Real.log (N : ℝ) := by
  obtain ⟨C, hC, hmass⟩ := P4BPrimorialDivisorEnvelope.exists_sievePrimorial_divisor_mass_le_log
  refine ⟨C, hC, ?_⟩
  intro N hN heven β P hw
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hq => physicalModuli_mem_primorial hN P hw hq) (fun _ _ _ => by positivity)).trans
      (hmass N N heven (by exact_mod_cast hN))

/-- The total-prefix-centred error can be replaced by the exact primitive
mean over any subcarrier, with the same physical rho. -/
theorem eventually_abs_prefixAP_sub_primitive_le (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ β : ℝ, 0 < β → β < 1 / 8 →
      ∀ P : (ℕ × ℕ) → List ℕ → Bool, ∀ S ⊆ physicalModuli N β P,
        |(∑ q ∈ S, physicalRho N β P q * chenQuotientPrimeAPError N
          ((chenPrimePrefix N).card : ℝ) q) -
          ∑ q ∈ S, physicalRho N β P q *
            finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q| ≤
          δ * singularNormalization N := by
  obtain ⟨C, hC, hmass⟩ := exists_physicalModuli_reciprocal_mass
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_powerLog_le_singularNormalization (2 * C) (19 / 125) 1
      (by norm_num) δ hδ] with N hN hbudget
  intro heven β hβ hβ8 P S hS
  have hw := (attachment_gates hN hβ hβ8).2.2
  let H := (N : ℝ) ^ (19 / 125 : ℝ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hH : 1 ≤ H := Real.one_le_rpow hN1 (by norm_num)
  have hfac (q : ℕ) (hq : q ∈ S) : chenPrimeDivisorCount N q ≤ 2 * H := by
    have hsub : q.primeFactors ⊆ Finset.range (Nat.ceil H) := by
      intro p hp
      exact Finset.mem_range.mpr (Nat.lt_ceil.mpr (physicalModuli_primeFactors_lt hN P hw (hS hq) hp))
    have hc : (q.primeFactors.card : ℝ) ≤ Nat.ceil H := by
      exact_mod_cast (show q.primeFactors.card ≤ Nat.ceil H by
        simpa only [Finset.card_range] using Finset.card_le_card hsub)
    have hu := (Nat.ceil_lt_add_one (zero_le_one.trans hH)).le
    exact (chenPrimeDivisorCount_le_primeFactors_card N (physicalModuli_data P hw (hS hq)).1).trans
      (hc.trans (by linarith))
  simp_rw [prefixAPError_eq_primitive_sub_modulusPrime, mul_sub]
  rw [Finset.sum_sub_distrib, sub_right_comm, sub_self, zero_sub, abs_neg]
  calc
    _ ≤ ∑ q ∈ S, |physicalRho N β P q *
        (chenPrimeDivisorCount N q / (Nat.totient q : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ S, (2 * H) * (1 / (Nat.totient q : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hnonneg := div_nonneg (chenPrimeDivisorCount_nonneg N q) (Nat.cast_nonneg q.totient)
      rw [abs_mul, abs_of_nonneg hnonneg]
      calc
        _ ≤ 1 * (chenPrimeDivisorCount N q / (Nat.totient q : ℝ)) :=
          mul_le_mul_of_nonneg_right (physicalRho_abs_le_one P hw (hS hq)) hnonneg
        _ ≤ _ := by
          simpa only [one_mul, mul_one_div] using
            div_le_div_of_nonneg_right (hfac q hq) (Nat.cast_nonneg q.totient)
    _ ≤ (2 * H) * (C * Real.log (N : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans
          (hmass N hN heven β P hw)) (by positivity)
    _ = (2 * C) * (N : ℝ) ^ (19 / 125 : ℝ) * Real.log (N : ℝ) := by dsimp [H]; ring
    _ ≤ _ := by simpa only [pow_one] using hbudget

end

end ImbalancedChen.P5OriginalU5CausalFinite
