import ImbalancedChen.P3BLocalizedSmoothBoundary
import ImbalancedChen.P4BSmoothProfileCommonCompactSupport
import ImbalancedChen.RealHalfProductSource
import Mathlib.Tactic

/-!
# Actual localized ordering strip embedded in a relaxed ordered prime source

No new analytic or asymptotic hypothesis: a literal local boundary point
has two primes in a common product cap and their ratio is controlled by
the ordering margin. A relaxed real exponent beta<1 then puts its product
in the already-defined ordered bad-semiprime source.

This is a finite source identity/containment only; the quantitative
bound still needs existing PNT/Mertens mass theorems and a valid
N -> ceil(exp(width)*N) scaling argument.
-/

namespace ImbalancedChen.P3BOrderStripSource

noncomputable section
open scoped BigOperators
open ImbalancedChen.Part3
open ImbalancedChen.P4B
open ImbalancedChen.P4BLabelledPairDictionary
open ImbalancedChen.P4BLabelledLogGeometry
open ImbalancedChen.P4BOuterRampRoughness
open ImbalancedChen.P4BSmoothProfileCommonCompactSupport
open ImbalancedChen.P3BLocalizedSmoothBoundary

/-- Local physical order-strip pairs are (slightly reversed) primes
whose full product belongs to a genuine ordered source at a relaxed
exponent beta. The relaxation is quantitative and explicit:
beta*width < (1-beta)*theta, where theta is the true roughness exponent.
This is *not* a signed prime-product estimate. -/
theorem local_order_strip_mem_relaxed_source
    {b kappa width theta beta : ℝ} {N Y : ℕ}
    (hb : 0 < b) (hN : 2 ≤ N) (hwidth : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - theta)
    (hbeta : 0 < beta) (hbeta1 : beta < 1)
    (hrel : beta * width < (1 - beta) * theta)
    (hY : Real.exp width * (N : ℝ) ≤ (Y : ℝ))
    {t : Fin 2 → Fin (N + 1)}
    (ht : t ∈ localizedPhysicalStrip b N
      (manuscriptHalfProductCutoff kappa N) width (0 : Fin 4)) :
    labelledProduct t ∈ realHalfProductSource beta Y 0 := by
  have htPrime : t ∈ labelledPrimeTuples 2 N :=
    (Finset.mem_filter.mp ht).1
  have hp : ∀ i : Fin 2, Nat.Prime (t i).val :=
    (Finset.mem_filter.mp htPrime).2
  obtain ⟨hr, hq⟩ := labelled_prime_pair_pos htPrime
  have hN1 : (1 : ℝ) < N := by
    exact_mod_cast (show 1 < N by omega)
  have hprodCap := localizedPhysicalStrip_product_lt_exp_mul_N
    hN1 hwidth ht
  have hprodY : labelledProduct t ≤ Y := by
    have htmp : (labelledProduct t : ℝ) ≤ (Y : ℝ) := by
      calc
        (labelledProduct t : ℝ) =
          (((tuplePair t).1 * (tuplePair t).2 : ℕ) : ℝ) := by
            rw [labelledProduct_eq_pairProduct]
        _ ≤ Real.exp width * (N : ℝ) := le_of_lt hprodCap
        _ ≤ (Y : ℝ) := hY
    exact_mod_cast htmp
  have hprofile :
      smoothPhysicalProfile b N
        (manuscriptHalfProductCutoff kappa N) width (logPoint N t) ≠ 0 := by
    simpa only [smoothPhysicalPairOuterRamp_eq_profile] using
      (localizedPhysicalStrip_weight_ne_zero hwidth ht)
  have hpos := smoothPhysicalProfile_nonzero_coordinates_above_theta
    hb hN hwidth hgap hprofile
  have hy : theta < logPoint N t 1 := hpos.2
  have hwall := (Finset.mem_filter.mp ht).2.1
  have horder_log : logPoint N t 1 ≤ logPoint N t 0 := by
    have hle := hwall.2
    rw [physicalPairMargins_eq_original_of_ne_upper b _ N t
      (by decide : (0 : Fin 4) ≠ 3)] at hle
    change logPoint N t 1 - logPoint N t 0 ≤ 0 at hle
    linarith only [hle]
  have hnear_log : logPoint N t 0 < logPoint N t 1 + width := by
    have hlow := hwall.1
    rw [physicalPairMargins_eq_original_of_ne_upper b _ N t
      (by decide : (0 : Fin 4) ≠ 3)] at hlow
    change -width < logPoint N t 1 - logPoint N t 0 at hlow
    linarith only [hlow]
  have horder : (tuplePair t).2 ≤ (tuplePair t).1 := by
    exact (order_iff_normalized_logs hN1 hq hr).mpr horder_log
  have hpowlog : beta * logPoint N t 0 < logPoint N t 1 := by
    have hnear_mul : beta * logPoint N t 0 <
        beta * (logPoint N t 1 + width) :=
      mul_lt_mul_of_pos_left hnear_log hbeta
    have hpos_mul : (1 - beta) * theta <
        (1 - beta) * logPoint N t 1 :=
      mul_lt_mul_of_pos_left hy (sub_pos.mpr hbeta1)
    nlinarith only [hnear_mul, hpos_mul, hrel]
  have hpow : ((tuplePair t).1 : ℝ) ^ beta < ((tuplePair t).2 : ℝ) := by
    exact (power_iff_normalized_logs beta hN1 hq hr).mpr hpowlog
  apply mem_realHalfProductSource.mpr
  refine ⟨hprodY, Nat.cast_nonneg _, ?_⟩
  refine ⟨(tuplePair t).2, (tuplePair t).1,
    hp 1, hp 0, ?_, horder, hpow⟩
  rw [labelledProduct_eq_pairProduct]
  exact Nat.mul_comm _ _


/-- On wall 0 the primes are reversed, so complete product uniquely
determines the labelled ordered tuple; prime squares occur once. -/
theorem local_order_strip_product_injective
    {b T width : ℝ} {N : ℕ} (hN : 2 ≤ N) :
    Set.InjOn labelledProduct
      (localizedPhysicalStrip b N T width (0 : Fin 4) : Set (Fin 2 → Fin (N + 1))) := by
  intro t ht u hu heq
  have hTprime : t ∈ labelledPrimeTuples 2 N :=
    (Finset.mem_filter.mp ht).1
  have hUprime : u ∈ labelledPrimeTuples 2 N :=
    (Finset.mem_filter.mp hu).1
  have hpT : ∀ i : Fin 2, Nat.Prime (t i).val :=
    (Finset.mem_filter.mp hTprime).2
  have hpU : ∀ i : Fin 2, Nat.Prime (u i).val :=
    (Finset.mem_filter.mp hUprime).2
  have hN1 : (1 : ℝ) < N := by
    exact_mod_cast (show 1 < N by omega)
  have hTorder : (tuplePair t).2 ≤ (tuplePair t).1 := by
    obtain ⟨_, hwall⟩ := (Finset.mem_filter.mp ht).2.1
    rw [physicalPairMargins_eq_original_of_ne_upper b T N t
      (by decide : (0 : Fin 4) ≠ 3)] at hwall
    change logPoint N t 1 - logPoint N t 0 ≤ 0 at hwall
    obtain ⟨hr,hq⟩ := labelled_prime_pair_pos hTprime
    change Real.log ((t 1).val : ℝ) / Real.log (N : ℝ) -
      Real.log ((t 0).val : ℝ) / Real.log (N : ℝ) ≤ 0 at hwall
    exact (order_iff_normalized_logs hN1 hq hr).mpr (sub_nonpos.mp hwall)
  have hUorder : (tuplePair u).2 ≤ (tuplePair u).1 := by
    obtain ⟨_, hwall⟩ := (Finset.mem_filter.mp hu).2.1
    rw [physicalPairMargins_eq_original_of_ne_upper b T N u
      (by decide : (0 : Fin 4) ≠ 3)] at hwall
    change logPoint N u 1 - logPoint N u 0 ≤ 0 at hwall
    obtain ⟨hr,hq⟩ := labelled_prime_pair_pos hUprime
    change Real.log ((u 1).val : ℝ) / Real.log (N : ℝ) -
      Real.log ((u 0).val : ℝ) / Real.log (N : ℝ) ≤ 0 at hwall
    exact (order_iff_normalized_logs hN1 hq hr).mpr (sub_nonpos.mp hwall)
  have hprod : (tuplePair t).2 * (tuplePair t).1 =
      (tuplePair u).2 * (tuplePair u).1 := by
    calc
      _ = labelledProduct t := by simp only [labelledProduct_eq_pairProduct]; ring
      _ = labelledProduct u := heq
      _ = _ := by simp only [labelledProduct_eq_pairProduct]; ring
  obtain ⟨hsmall, hlarge⟩ := ordered_prime_factors_unique
    (hpT 1) (hpT 0) (hpU 1) (hpU 0)
    hTorder hUorder hprod
  exact tuplePair_injective N (Prod.ext hlarge hsmall)

/-- Count a localized ordering wall by the genuine already-defined
relaxed-exponent ordered semiprime source, without multiplicity. -/
theorem local_order_strip_card_le_relaxed_source
    {b kappa width theta beta : ℝ} {N Y : ℕ}
    (hb : 0 < b) (hN : 2 ≤ N) (hwidth : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - theta)
    (hbeta : 0 < beta) (hbeta1 : beta < 1)
    (hrel : beta * width < (1 - beta) * theta)
    (hY : Real.exp width * (N : ℝ) ≤ (Y : ℝ)) :
    (localizedPhysicalStrip b N
      (manuscriptHalfProductCutoff kappa N) width (0 : Fin 4)).card ≤
      (realHalfProductSource beta Y 0).card := by
  classical
  apply Finset.card_le_card_of_injOn labelledProduct
  · intro t ht
    exact local_order_strip_mem_relaxed_source
      hb hN hwidth hgap hbeta hbeta1 hrel hY ht
  · exact local_order_strip_product_injective hN

end
end ImbalancedChen.P3BOrderStripSource

#print axioms ImbalancedChen.P3BOrderStripSource.local_order_strip_mem_relaxed_source


#print axioms ImbalancedChen.P3BOrderStripSource.local_order_strip_card_le_relaxed_source
