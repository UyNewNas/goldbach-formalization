import ImbalancedChen.CurrentChenP5OriginalU5CausalFinite
import ImbalancedChen.ChenPooledQuotientAP
import ImbalancedChen.RealPhysicalUpperWeightBridge

/-!
# Complete moduli of the original U5 lower coefficient

The complete modulus determines its original pair and quotient. The
displayed support includes zero coefficients, and the pooled real coefficient
has exactly the signed row value on each fibre.
-/

namespace ImbalancedChen.P5OriginalU5CausalFinite

noncomputable section

open Classical
open scoped BigOperators

private abbrev multiplier (t : ℕ × ℕ) : ℕ := t.1 * t.2

def physicalModuli (N : ℕ) (β : ℝ) (P : (ℕ × ℕ) → List ℕ → Bool) : Finset ℕ :=
  chenPooledQuotientModuli (pairSupport N) multiplier (fun t => support N β (P t))

def physicalRho (N : ℕ) (β : ℝ) (P : (ℕ × ℕ) → List ℕ → Bool) (q : ℕ) : ℝ :=
  ∑ t ∈ pairSupport N, ∑ k ∈ support N β (P t),
    if multiplier t * k = q then rho N β (P t) k else 0

theorem quotient_mem_primorial {N : ℕ} {β : ℝ} (P : List ℕ → Bool)
    (hw : smallCutoff N β ≤ cutoff N) {k : ℕ} (hk : k ∈ support N β P) :
    k ∈ (sieveProduct N (Nat.ceil (cutoff N))).divisors := by
  rcases Finset.mem_image.mp hk with ⟨⟨s, r⟩, hsr, rfl⟩
  obtain ⟨hs, hr⟩ := Finset.mem_product.mp hsr
  have hcop := smallPrimeSupportedAt_coprime_roughPrimeSupportedAt
    (actualSmallRosserSupport_smallPrimeSupportedAt _ _ _ hs)
    (fixedEvenRoughSupport_roughPrimeSupportedAt _ _ _ _ _ hr)
  have hrough : r ∣ sieveProduct N (Nat.ceil (cutoff N)) := by
    apply (squarefree_dvd_iff_primeFactors_dvd
      (fixedEvenRoughSupport_squarefree _ _ _ _ _ hr)).mpr
    intro p hp
    have h := fixedEvenRoughSupport_primeFactors_mem _ _ _ _ _ hr hp
    have hmem : p ∈ sievePrimes N (Nat.ceil (cutoff N)) :=
      mem_sievePrimes.mpr ⟨Nat.lt_ceil.mpr (mem_roughPrimeUniverse_upper h),
        mem_roughPrimeUniverse_prime h, mem_roughPrimeUniverse_not_dvd h⟩
    exact Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
  exact Nat.mem_divisors.mpr ⟨hcop.mul_dvd_of_dvd_of_dvd
    (actualSmallRosserSupport_dvd_sieveProduct_ceil _ _ _ _ hw hs) hrough,
    (sieveProduct_squarefree N (Nat.ceil (cutoff N))).ne_zero⟩

theorem original_fibre_unique {N : ℕ} {β : ℝ} (P : (ℕ × ℕ) → List ℕ → Bool)
    (hw : smallCutoff N β ≤ cutoff N) {t u : ℕ × ℕ} {k l : ℕ}
    (ht : t ∈ pairSupport N) (hk : k ∈ support N β (P t))
    (hu : u ∈ pairSupport N) (hl : l ∈ support N β (P u))
    (heq : (t.1 * t.2) * k = (u.1 * u.2) * l) : t = u ∧ k = l := by
  obtain ⟨hprod, hkl⟩ := chenQuotient_product_factors_unique
    (chenY5PrimeSelector_sieve_data ht).2.2 (chenY5PrimeSelector_sieve_data hu).2.2
    (quotient_mem_primorial (P t) hw hk) (quotient_mem_primorial (P u) hw hl) heq
  exact ⟨chenY5PrimeSelector_multiplier_injOn N _ _ ht hu hprod, hkl⟩

theorem mem_physicalModuli {N : ℕ} {β : ℝ} {P : (ℕ × ℕ) → List ℕ → Bool} {q : ℕ} :
    q ∈ physicalModuli N β P ↔
      ∃ t ∈ pairSupport N, ∃ k ∈ support N β (P t), (t.1 * t.2) * k = q := by
  constructor
  · intro hq
    obtain ⟨⟨t, k⟩, htk, hq⟩ := Finset.mem_image.mp hq
    obtain ⟨ht, hk⟩ := Finset.mem_sigma.mp htk
    exact ⟨t, ht, k, hk, hq⟩
  · rintro ⟨t, ht, k, hk, hq⟩
    exact Finset.mem_image.mpr ⟨⟨t, k⟩, Finset.mem_sigma.mpr ⟨ht, hk⟩, hq⟩

theorem physicalModuli_data {N : ℕ} {β : ℝ} (P : (ℕ × ℕ) → List ℕ → Bool)
    (hw : smallCutoff N β ≤ cutoff N) {q : ℕ} (hq : q ∈ physicalModuli N β P) :
    0 < q ∧ Squarefree q ∧ q.Coprime N := by
  obtain ⟨t, ht, k, hk, rfl⟩ := mem_physicalModuli.mp hq
  have htData := chenY5PrimeSelector_sieve_data ht
  have hkP := quotient_mem_primorial (P t) hw hk
  have hkd := Nat.dvd_of_mem_divisors hkP
  exact ⟨Nat.mul_pos (lt_trans Nat.zero_lt_one htData.1) (Nat.pos_of_mem_divisors hkP),
    (Nat.squarefree_mul (chenQuotient_allowed_coprime htData.2.2 hkd)).mpr
      ⟨chenY5PrimeSelector_multiplier_squarefree ht,
        (sieveProduct_squarefree N (Nat.ceil (cutoff N))).squarefree_of_dvd hkd⟩,
    (chenQuotient_allowed_primitive htData.2.1 hkd).symm⟩

theorem physicalRho_at_original {N : ℕ} {β : ℝ} (P : (ℕ × ℕ) → List ℕ → Bool)
    (hw : smallCutoff N β ≤ cutoff N) {t : ℕ × ℕ} {k : ℕ}
    (ht : t ∈ pairSupport N) (hk : k ∈ support N β (P t)) :
    physicalRho N β P ((t.1 * t.2) * k) = rho N β (P t) k := by
  unfold physicalRho
  calc
    _ = ∑ l ∈ support N β (P t),
          if multiplier t * l = multiplier t * k then rho N β (P t) l else 0 := by
        apply Finset.sum_eq_single_of_mem t ht
        intro u hu hne
        apply Finset.sum_eq_zero
        intro l hl
        exact if_neg (fun h => hne (original_fibre_unique P hw hu hl ht hk h).1)
    _ = (if multiplier t * k = multiplier t * k then rho N β (P t) k else 0) := by
        apply Finset.sum_eq_single_of_mem k hk
        intro l hl hne
        exact if_neg (fun h => hne (original_fibre_unique P hw ht hl ht hk h).2)
    _ = _ := if_pos rfl

theorem physicalRho_abs_le_one {N : ℕ} {β : ℝ} (P : (ℕ × ℕ) → List ℕ → Bool)
    (hw : smallCutoff N β ≤ cutoff N) {q : ℕ} (hq : q ∈ physicalModuli N β P) :
    |physicalRho N β P q| ≤ 1 := by
  obtain ⟨t, ht, k, hk, rfl⟩ := mem_physicalModuli.mp hq
  rw [physicalRho_at_original P hw ht hk]
  exact actualLowerSmallRoughRho_abs_le_one _ _ _ _ _ _ _

theorem sum_physicalModuli {N : ℕ} {β : ℝ} (P : (ℕ × ℕ) → List ℕ → Bool)
    (hw : smallCutoff N β ≤ cutoff N) (F : ℕ → ℝ) :
    (∑ t ∈ pairSupport N, ∑ k ∈ support N β (P t), F ((t.1 * t.2) * k)) =
      ∑ q ∈ physicalModuli N β P, F q :=
  sum_chenPooledQuotientModuli (pairSupport N) multiplier (fun t => support N β (P t))
    (sieveProduct N (Nat.ceil (cutoff N)))
    (fun _ ht => (chenY5PrimeSelector_sieve_data ht).2.2)
    (chenY5PrimeSelector_multiplier_injOn N _ _)
    (fun t _ _ hk => quotient_mem_primorial (P t) hw hk) F

theorem signedPrimitiveSum_eq_physical {N : ℕ} {β : ℝ} (P : (ℕ × ℕ) → List ℕ → Bool)
    (hw : smallCutoff N β ≤ cutoff N) :
    signedPrimitiveSum N β P = ∑ q ∈ physicalModuli N β P, physicalRho N β P q *
      finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q := by
  rw [← sum_physicalModuli P hw]
  unfold signedPrimitiveSum rowSignedPrimitive
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro k hk
  rw [physicalRho_at_original P hw ht hk]

end

end ImbalancedChen.P5OriginalU5CausalFinite
