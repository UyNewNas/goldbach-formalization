import ImbalancedChen.P4BSmoothProfileCommonCompactSupport
import ImbalancedChen.P4BOuterRampRoughness
import ImbalancedChen.P4BOuterCoprimeElimination
import ImbalancedChen.P4BLabelledOuterPushforward

namespace ImbalancedChen.P3BSmoothOuter

noncomputable section

open scoped BigOperators
open ImbalancedChen.P4B
open ImbalancedChen.P4BLabelledPairDictionary
open ImbalancedChen.P4BLabelledLogGeometry
open ImbalancedChen.P4BSmoothProfileCommonCompactSupport
open ImbalancedChen.P4BLabelledOuterPushforward
open ImbalancedChen.P4BOuterRampRoughness
open ImbalancedChen.P4BOuterCoprimeElimination
open ImbalancedChen.Part3

/-- Original smooth *nonzero* outer support implies a strict prime divisor
bound for the literal labelled complete product. -/
theorem smooth_outer_nonzero_prime_divisor_rough
    {b kappa width theta : ℝ} {N : ℕ}
    (hb : 0 < b) (hN : 2 ≤ N) (hwidth : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - theta)
    {t : Fin 2 → Fin (N + 1)}
    (ht : t ∈ labelledPrimeTuples 2 N)
    (hnonzero : smoothPhysicalPairOuterRamp b N
      (manuscriptHalfProductCutoff kappa N) width t ≠ 0)
    {ell : ℕ} (hell : Nat.Prime ell) (hdvd : ell ∣ labelledProduct t) :
    (N : ℝ) ^ theta < (ell : ℝ) := by
  have hprofile :
      smoothPhysicalProfile b N (manuscriptHalfProductCutoff kappa N)
        width (logPoint N t) ≠ 0 := by
    simpa only [smoothPhysicalPairOuterRamp_eq_profile] using hnonzero
  obtain ⟨h0, h1⟩ :=
    smoothPhysicalProfile_nonzero_coordinates_above_theta hb hN hwidth hgap hprofile
  obtain ⟨hrpos, hqpos⟩ := labelled_prime_pair_pos ht
  have hr : (N : ℝ) ^ theta < ((tuplePair t).1 : ℝ) :=
    real_rpow_lt_of_log_coordinate hN hrpos h0
  have hq : (N : ℝ) ^ theta < ((tuplePair t).2 : ℝ) :=
    real_rpow_lt_of_log_coordinate hN hqpos h1
  have hprime : ∀ i : Fin 2, Nat.Prime (t i).val :=
    (Finset.mem_filter.mp ht).2
  rw [labelledProduct_eq_pairProduct] at hdvd
  rcases (prime_dvd_halfProduct_iff hell (hprime 0) (hprime 1)).mp hdvd with h | h
  · simpa only [tuplePair, h] using hr
  · simpa only [tuplePair, h] using hq

/-- A nonzero exact product fibre of the *smooth* physical outer ramp
has only prime divisors exceeding the original strict support level. -/
theorem smooth_outer_productWeight_prime_divisor_rough
    {b kappa width theta : ℝ} {N m : ℕ}
    (hb : 0 < b) (hN : 2 ≤ N) (hwidth : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - theta)
    (hweight : productWeight N
      (smoothPhysicalPairOuterRamp b N
        (manuscriptHalfProductCutoff kappa N) width) m ≠ 0)
    {ell : ℕ} (hell : Nat.Prime ell) (hdvd : ell ∣ m) :
    (N : ℝ) ^ theta < (ell : ℝ) := by
  obtain ⟨t, ht, hproduct, hnonzero⟩ :=
    exists_nonzero_fibre_of_productWeight_ne_zero hweight
  apply smooth_outer_nonzero_prime_divisor_rough hb hN hwidth hgap
    ht hnonzero hell
  simpa only [hproduct] using hdvd

/-- The same actual attached modulus is coprime to each nonzero
*smoothed* fibre. The real cutoff is used before taking its ceiling. -/
theorem smooth_outer_productWeight_coprime_attachedModulus
    {b kappa nu r epsilon width : ℝ} {N m d : ℕ}
    (hb : 0 < b) (hnu : 0 < nu) (hN : 2 ≤ N)
    (hepsilonR : epsilon ^ 2 ≤ r) (hwidth : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - nu * r)
    (retain : ℕ → List ℕ → Bool) (cap : ℕ → ℕ)
    (hweight : productWeight N
      (smoothPhysicalPairOuterRamp b N
        (manuscriptHalfProductCutoff kappa N) width) m ≠ 0)
    (hd : d ∈ attachedUpperModuli nu r epsilon retain cap N) :
    Nat.Coprime m d := by
  have hNreal : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show 1 ≤ N by omega)
  have hdvd : d ∣ sieveProduct N (Nat.ceil ((N : ℝ) ^ (nu * r))) :=
    actualSmallRoughModuli_dvd_sieveProduct_ceil (retain N) N (cap N) _ _
      (Real.rpow_le_rpow_of_exponent_le hNreal
        (mul_le_mul_of_nonneg_left hepsilonR hnu.le)) hd
  apply (coprime_sieveProduct_ceil_of_prime_divisor_rough N m
    ((N : ℝ) ^ (nu * r)) ?_).of_dvd_right hdvd
  intro ell hell hellm
  exact smooth_outer_productWeight_prime_divisor_rough hb hN hwidth hgap
    hweight hell hellm

/-- Zero signed coprime correction for the **actual smooth ramp** and
the **same** attached coefficient as the physical density and signed PP. -/
theorem smooth_outer_signed_coprime_sum_eq_zero
    {b kappa nu r epsilon width : ℝ} {N : ℕ}
    (hb : 0 < b) (hnu : 0 < nu) (hN : 2 ≤ N)
    (hepsilonR : epsilon ^ 2 ≤ r) (hwidth : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - nu * r)
    (retain : ℕ → List ℕ → Bool) (cap : ℕ → ℕ) :
    (∑ d ∈ attachedUpperModuli nu r epsilon retain cap N,
      attachedUpperCoefficient nu r epsilon retain cap N d *
        ((finiteCoprimeMass (productCarrier N)
            (productWeight N (smoothPhysicalPairOuterRamp b N
              (manuscriptHalfProductCutoff kappa N) width)) d -
          finiteSourceMass (productCarrier N)
            (productWeight N (smoothPhysicalPairOuterRamp b N
              (manuscriptHalfProductCutoff kappa N) width))) /
          (Nat.totient d : ℝ))) = 0 := by
  apply signed_coprime_sum_eq_zero_of_active_weight_support
  intro d hd _hactive m hm hweight
  exact smooth_outer_productWeight_coprime_attachedModulus
    hb hnu hN hepsilonR hwidth hgap retain cap hweight hd

/-- The same zero correction, now written in the actual labelled
smooth outer source used by Part3's signed prime-product error. -/
theorem smooth_outer_labelled_coprime_sum_eq_zero
    {b kappa nu r epsilon width : ℝ} {N : ℕ}
    (hb : 0 < b) (hnu : 0 < nu) (hN : 2 ≤ N)
    (hepsilonR : epsilon ^ 2 ≤ r) (hwidth : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - nu * r)
    (retain : ℕ → List ℕ → Bool) (cap : ℕ → ℕ) :
    (∑ d ∈ attachedUpperModuli nu r epsilon retain cap N,
      attachedUpperCoefficient nu r epsilon retain cap N d *
        (((∑ t ∈ labelledPrimeTuples 2 N,
            if Nat.Coprime (labelledProduct t) d
              then smoothPhysicalPairOuterRamp b N
                (manuscriptHalfProductCutoff kappa N) width t else 0) -
          (∑ t ∈ labelledPrimeTuples 2 N,
            smoothPhysicalPairOuterRamp b N
              (manuscriptHalfProductCutoff kappa N) width t)) /
          (Nat.totient d : ℝ))) = 0 := by
  have hzero := smooth_outer_signed_coprime_sum_eq_zero
    hb hnu hN hepsilonR hwidth hgap retain cap
  simpa only [finiteCoprimeMass_eq_labelled,
    finiteSourceMass_eq_labelled] using hzero

end

end ImbalancedChen.P3BSmoothOuter
