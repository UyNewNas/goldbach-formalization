import ImbalancedChen.P3BLocalizedSmoothBoundary
import ImbalancedChen.P4BSmoothProfileCommonCompactSupport
import ImbalancedChen.RealHalfProductSource
import Mathlib.Tactic

/-!
# Localized badness wall as a difference of genuine real-exponent sources

The wall-1 transition is counted only after removing the already-paid
localized order wall. Hence its labelled factors have the manuscript
order r < q. Roughness of the common smooth support converts the
normalized strip width into a small relaxation of the badness exponent.

This file is finite geometry and unique factorization only. It makes no
new prime-distribution or signed-PP assertion.
-/

namespace ImbalancedChen.P3BBadnessStrip

noncomputable section

open scoped BigOperators
open ImbalancedChen.Part3
open ImbalancedChen.P4B
open ImbalancedChen.P4BLabelledPairDictionary
open ImbalancedChen.P4BLabelledLogGeometry
open ImbalancedChen.P4BOuterRampRoughness
open ImbalancedChen.P4BSmoothProfileCommonCompactSupport
open ImbalancedChen.P3BLocalizedSmoothBoundary

/-- The genuine wall-1 transition with the localized order wall removed. -/
def localizedBadnessOnly (b : ℝ) (N : ℕ) (T width : ℝ) :
    Finset (Fin 2 → Fin (N + 1)) :=
  localizedPhysicalStrip b N T width (1 : Fin 4) \
    localizedPhysicalStrip b N T width (0 : Fin 4)

/-- A localized wall-1 tuple outside wall 0 lies in the relaxed exponent
source beta but not in the original source b. The target 2N is a literal
integer cap, licensed by width <= log 2. -/
theorem local_badness_strip_mem_source_diff
    {b kappa width theta beta : ℝ} {N : ℕ}
    (hb : 0 < b) (hN : 2 ≤ N) (hwidth : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - theta)
    (hbeta : beta < b)
    (hrel : width < (b - beta) * theta)
    (hwidthLog2 : width ≤ Real.log 2)
    {u : Fin 2 → Fin (N + 1)}
    (hu : u ∈ localizedBadnessOnly b N
      (manuscriptHalfProductCutoff kappa N) width) :
    labelledProduct u ∈
      realHalfProductSource beta (2 * N) 0 \
        realHalfProductSource b (2 * N) 0 := by
  classical
  rcases Finset.mem_sdiff.mp hu with ⟨hu1, hu0⟩
  have huPrime : u ∈ labelledPrimeTuples 2 N :=
    (Finset.mem_filter.mp hu1).1
  have hp : ∀ i : Fin 2, Nat.Prime (u i).val :=
    (Finset.mem_filter.mp huPrime).2
  obtain ⟨hr, hq⟩ := labelled_prime_pair_pos huPrime
  have hN1 : (1 : ℝ) < N := by
    exact_mod_cast (show 1 < N by omega)
  have hsupport : ∀ j : Fin 4,
      -width < physicalPairMargins b N
        (manuscriptHalfProductCutoff kappa N) u j :=
    (Finset.mem_filter.mp hu1).2.2
  have horderMargin : 0 < physicalPairMargins b N
      (manuscriptHalfProductCutoff kappa N) u (0 : Fin 4) := by
    by_contra hn
    have hle : physicalPairMargins b N
        (manuscriptHalfProductCutoff kappa N) u (0 : Fin 4) ≤ 0 :=
      le_of_not_gt hn
    apply hu0
    exact Finset.mem_filter.mpr
      ⟨huPrime, ⟨⟨hsupport 0, hle⟩, hsupport⟩⟩
  have horderLog : logPoint N u 0 < logPoint N u 1 := by
    rw [physicalPairMargins_eq_original_of_ne_upper b _ N u
      (by decide : (0 : Fin 4) ≠ 3)] at horderMargin
    change 0 < logPoint N u 1 - logPoint N u 0 at horderMargin
    linarith only [horderMargin]
  have horder : (tuplePair u).1 ≤ (tuplePair u).2 :=
    (order_iff_normalized_logs hN1 hr hq).mpr horderLog.le
  have hwall := (Finset.mem_filter.mp hu1).2.1
  have hbadLow : -width < logPoint N u 0 - b * logPoint N u 1 := by
    have := hwall.1
    rw [physicalPairMargins_eq_original_of_ne_upper b _ N u
      (by decide : (1 : Fin 4) ≠ 3)] at this
    simpa only [actualPairMargins, Matrix.cons_val_one,
      Matrix.cons_val_zero] using this
  have hbadHigh : logPoint N u 0 - b * logPoint N u 1 ≤ 0 := by
    have := hwall.2
    rw [physicalPairMargins_eq_original_of_ne_upper b _ N u
      (by decide : (1 : Fin 4) ≠ 3)] at this
    simpa only [actualPairMargins, Matrix.cons_val_one,
      Matrix.cons_val_zero] using this
  have hprofile :
      smoothPhysicalProfile b N
        (manuscriptHalfProductCutoff kappa N) width (logPoint N u) ≠ 0 := by
    simpa only [smoothPhysicalPairOuterRamp_eq_profile] using
      (localizedPhysicalStrip_weight_ne_zero hwidth hu1)
  have hrough := smoothPhysicalProfile_nonzero_coordinates_above_theta
    hb hN hwidth hgap hprofile
  have hy : theta < logPoint N u 1 := hrough.2
  have hbetaPos : 0 < b - beta := sub_pos.mpr hbeta
  have hrelY : width < (b - beta) * logPoint N u 1 :=
    hrel.trans (mul_lt_mul_of_pos_left hy hbetaPos)
  have hpowLog : beta * logPoint N u 1 < logPoint N u 0 := by
    nlinarith only [hbadLow, hrelY]
  have hpowBeta : ((tuplePair u).2 : ℝ) ^ beta <
      ((tuplePair u).1 : ℝ) :=
    (power_iff_normalized_logs beta hN1 hr hq).mpr hpowLog
  have hbadHighRaw :
      Real.log ((tuplePair u).1 : ℝ) / Real.log (N : ℝ) -
        b * (Real.log ((tuplePair u).2 : ℝ) / Real.log (N : ℝ)) ≤ 0 := by
    simpa only [logPoint, tuplePair] using hbadHigh
  have hnotPowB : ¬ (((tuplePair u).2 : ℝ) ^ b <
      ((tuplePair u).1 : ℝ)) := by
    rw [power_iff_normalized_logs b hN1 hr hq]
    intro h
    linarith only [hbadHighRaw, h]
  have hexp : Real.exp width ≤ (2 : ℝ) := by
    calc
      Real.exp width ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.mpr hwidthLog2
      _ = 2 := Real.exp_log (by norm_num)
  have hproductShell := localizedPhysicalStrip_product_lt_exp_mul_N
    hN1 hwidth hu1
  have hproductCap : labelledProduct u ≤ 2 * N := by
    have hreal : (labelledProduct u : ℝ) < ((2 * N : ℕ) : ℝ) := by
      calc
        (labelledProduct u : ℝ) =
            (((tuplePair u).1 * (tuplePair u).2 : ℕ) : ℝ) := by
              rw [labelledProduct_eq_pairProduct]
        _ < Real.exp width * (N : ℝ) := hproductShell
        _ ≤ (2 : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _)
        _ = ((2 * N : ℕ) : ℝ) := by push_cast; ring
    exact (by exact_mod_cast hreal.le)
  have hmemBeta : labelledProduct u ∈
      realHalfProductSource beta (2 * N) 0 := by
    apply mem_realHalfProductSource.mpr
    refine ⟨hproductCap, by positivity, ?_⟩
    exact ⟨(tuplePair u).1, (tuplePair u).2,
      hp 0, hp 1, labelledProduct_eq_pairProduct u,
      horder, hpowBeta⟩
  have hnotMemB : labelledProduct u ∉
      realHalfProductSource b (2 * N) 0 := by
    intro hmem
    rcases (mem_realHalfProductSource.mp hmem).2.2 with
      ⟨r, q, hpr, hpq, hmul, hrq, hpow⟩
    have hprod : (tuplePair u).1 * (tuplePair u).2 = r * q := by
      calc
        _ = labelledProduct u := (labelledProduct_eq_pairProduct u).symm
        _ = r * q := hmul
    obtain ⟨hrEq, hqEq⟩ := ordered_prime_factors_unique
      (hp 0) (hp 1) hpr hpq horder hrq hprod
    rw [← hrEq, ← hqEq] at hpow
    exact hnotPowB hpow
  exact Finset.mem_sdiff.mpr ⟨hmemBeta, hnotMemB⟩


/-- Product is injective on the wall-1 transition after removing wall 0,
so the finite containment above gives a cardinality bound with no
multiplicity loss, including the prime-square diagonal. -/
theorem local_badness_strip_card_le_source_diff
    {b kappa width theta beta : ℝ} {N : ℕ}
    (hb : 0 < b) (hN : 2 ≤ N) (hwidth : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - theta)
    (hbeta : beta < b)
    (hrel : width < (b - beta) * theta)
    (hwidthLog2 : width ≤ Real.log 2) :
    (localizedBadnessOnly b N
      (manuscriptHalfProductCutoff kappa N) width).card ≤
      (realHalfProductSource beta (2 * N) 0 \
        realHalfProductSource b (2 * N) 0).card := by
  classical
  apply Finset.card_le_card_of_injOn labelledProduct
  · intro u hu
    exact local_badness_strip_mem_source_diff
      hb hN hwidth hgap hbeta hrel hwidthLog2 hu
  · intro u hu v hv heq
    rcases Finset.mem_sdiff.mp hu with ⟨hu1, hu0⟩
    rcases Finset.mem_sdiff.mp hv with ⟨hv1, hv0⟩
    have huPrime : u ∈ labelledPrimeTuples 2 N :=
      (Finset.mem_filter.mp hu1).1
    have hvPrime : v ∈ labelledPrimeTuples 2 N :=
      (Finset.mem_filter.mp hv1).1
    have hpu : ∀ i : Fin 2, Nat.Prime (u i).val :=
      (Finset.mem_filter.mp huPrime).2
    have hpv : ∀ i : Fin 2, Nat.Prime (v i).val :=
      (Finset.mem_filter.mp hvPrime).2
    have hN1 : (1 : ℝ) < N := by
      exact_mod_cast (show 1 < N by omega)
    have huSupport : ∀ j : Fin 4,
        -width < physicalPairMargins b N
          (manuscriptHalfProductCutoff kappa N) u j :=
      (Finset.mem_filter.mp hu1).2.2
    have hvSupport : ∀ j : Fin 4,
        -width < physicalPairMargins b N
          (manuscriptHalfProductCutoff kappa N) v j :=
      (Finset.mem_filter.mp hv1).2.2
    have huMargin : 0 < physicalPairMargins b N
        (manuscriptHalfProductCutoff kappa N) u (0 : Fin 4) := by
      by_contra hn
      apply hu0
      exact Finset.mem_filter.mpr
        ⟨huPrime, ⟨⟨huSupport 0, le_of_not_gt hn⟩, huSupport⟩⟩
    have hvMargin : 0 < physicalPairMargins b N
        (manuscriptHalfProductCutoff kappa N) v (0 : Fin 4) := by
      by_contra hn
      apply hv0
      exact Finset.mem_filter.mpr
        ⟨hvPrime, ⟨⟨hvSupport 0, le_of_not_gt hn⟩, hvSupport⟩⟩
    have huOrderLog : logPoint N u 0 ≤ logPoint N u 1 := by
      rw [physicalPairMargins_eq_original_of_ne_upper b _ N u
        (by decide : (0 : Fin 4) ≠ 3)] at huMargin
      change 0 < logPoint N u 1 - logPoint N u 0 at huMargin
      linarith only [huMargin]
    have hvOrderLog : logPoint N v 0 ≤ logPoint N v 1 := by
      rw [physicalPairMargins_eq_original_of_ne_upper b _ N v
        (by decide : (0 : Fin 4) ≠ 3)] at hvMargin
      change 0 < logPoint N v 1 - logPoint N v 0 at hvMargin
      linarith only [hvMargin]
    obtain ⟨hur, huq⟩ := labelled_prime_pair_pos huPrime
    obtain ⟨hvr, hvq⟩ := labelled_prime_pair_pos hvPrime
    have huOrder : (tuplePair u).1 ≤ (tuplePair u).2 :=
      (order_iff_normalized_logs hN1 hur huq).mpr huOrderLog
    have hvOrder : (tuplePair v).1 ≤ (tuplePair v).2 :=
      (order_iff_normalized_logs hN1 hvr hvq).mpr hvOrderLog
    have hprod : (tuplePair u).1 * (tuplePair u).2 =
        (tuplePair v).1 * (tuplePair v).2 := by
      simpa only [labelledProduct_eq_pairProduct] using heq
    obtain ⟨h0, h1⟩ := ordered_prime_factors_unique
      (hpu 0) (hpu 1) (hpv 0) (hpv 1)
      huOrder hvOrder hprod
    exact tuplePair_injective N (Prod.ext h0 h1)

end
end ImbalancedChen.P3BBadnessStrip

#print axioms ImbalancedChen.P3BBadnessStrip.local_badness_strip_mem_source_diff
#print axioms ImbalancedChen.P3BBadnessStrip.local_badness_strip_card_le_source_diff
