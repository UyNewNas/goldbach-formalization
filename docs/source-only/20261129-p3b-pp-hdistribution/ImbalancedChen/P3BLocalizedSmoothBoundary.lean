import ImbalancedChen.P3BSmoothOuterBoundary
import Mathlib.Tactic

/-!
# Localized physical boundary strips for the genuine smooth outer weight

The unlocalized single-wall arithmetic strips are too large:
the ordering and imbalance strips can contain pairs with product as large
as N^2. Only the part inside the common support of all other positive
smooth gates may be charged. This corrects the P3B mass hypothesis
without deleting the original true, but loose, finite inequality.
-/

namespace ImbalancedChen.P3BLocalizedSmoothBoundary

noncomputable section

open scoped BigOperators
open ImbalancedChen.Part3
open ImbalancedChen.P4B
open ImbalancedChen.P4BLabelledPairDictionary
open ImbalancedChen.P3BSmoothOuterBoundary

/-- The i-th genuine physical boundary strip, localized to the nonzero
support region of every smooth four-wall gate. In particular the product
wall keeps full product below exp(width)*N instead of N^2. -/
def localizedPhysicalStrip (b : ℝ) (N : ℕ) (T width : ℝ)
    (i : Fin 4) : Finset (Fin 2 → Fin (N + 1)) :=
  (labelledPrimeTuples 2 N).filter (fun t =>
    (-width < physicalPairMargins b N T t i ∧
      physicalPairMargins b N T t i ≤ 0) ∧
    ∀ j : Fin 4, -width < physicalPairMargins b N T t j)

/-- Outside the common expanded gates, the smooth weight is literally
zero and cannot incur a positive outer-boundary charge. -/
theorem smoothPhysicalPairOuterRamp_sub_W_le_localized_strips
    {b T width : ℝ} {N : ℕ} (hN : (1 : ℝ) < N)
    (hT : 0 < T) (hwidth : 0 < width)
    {t : Fin 2 → Fin (N + 1)} (ht : t ∈ labelledPrimeTuples 2 N) :
    smoothPhysicalPairOuterRamp b N T width t - W b N T t ≤
      ∑ i : Fin 4,
        if t ∈ localizedPhysicalStrip b N T width i
        then (1 : ℝ) else 0 := by
  have hWV := actual_W_le_smoothPhysicalPairOuterRamp (b := b) hN hT hwidth ht
  by_cases hzero : smoothPhysicalPairOuterRamp b N T width t = 0
  · have hWzero : W b N T t = 0 :=
      le_antisymm (by simpa [hzero] using hWV) (W_nonneg b N T t)
    rw [hzero, hWzero, sub_self]
    apply Finset.sum_nonneg
    intro i hi
    split_ifs <;> norm_num
  · have hsupport : ∀ j : Fin 4, -width < physicalPairMargins b N T t j :=
      smoothPhysicalPairOuterRamp_nonzero_margin_support hwidth hzero
    have hprior := smoothPhysicalPairOuterRamp_sub_W_le_arithmetic_strips (b := b)
      hN hT hwidth ht
    calc
      smoothPhysicalPairOuterRamp b N T width t - W b N T t ≤
          ∑ i : Fin 4,
            if -width < physicalPairMargins b N T t i ∧
              physicalPairMargins b N T t i ≤ 0
            then (1 : ℝ) else 0 := hprior
      _ = ∑ i : Fin 4,
            if t ∈ localizedPhysicalStrip b N T width i
            then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hwall : -width < physicalPairMargins b N T t i ∧
            physicalPairMargins b N T t i ≤ 0
        · simp [localizedPhysicalStrip, Finset.mem_filter, ht, hsupport]
        · simp [localizedPhysicalStrip, Finset.mem_filter, ht, hsupport]

/-- Correct mass inequality: only bounded-support boundary strips are
charged. The four localized strip counts are true arithmetic objects,
not signed discrepancy estimates or hypothetical smooth profiles. -/
theorem sum_smoothPhysicalPairOuterRamp_le_source_card_add_localized_strips
    {b T width : ℝ} {N : ℕ} (hN : (1 : ℝ) < N)
    (hT : 0 < T) (hwidth : 0 < width) :
    (∑ t ∈ labelledPrimeTuples 2 N,
      smoothPhysicalPairOuterRamp b N T width t) ≤
    ((realHalfProductSource b N T).card : ℝ) +
      ∑ i : Fin 4, ((localizedPhysicalStrip b N T width i).card : ℝ) := by
  have hsum (i : Fin 4) :
      (∑ t ∈ labelledPrimeTuples 2 N,
        if t ∈ localizedPhysicalStrip b N T width i
        then (1 : ℝ) else 0) =
      ((localizedPhysicalStrip b N T width i).card : ℝ) := by
    rw [← Finset.sum_filter]
    have hfilter :
        (labelledPrimeTuples 2 N).filter
          (fun t => t ∈ localizedPhysicalStrip b N T width i) =
        localizedPhysicalStrip b N T width i := by
      ext t
      simp only [Finset.mem_filter]
      constructor
      · exact fun h => h.2
      · intro ht
        exact ⟨(Finset.mem_filter.mp ht).1, ht⟩
    rw [hfilter]
    simp
  calc
    (∑ t ∈ labelledPrimeTuples 2 N,
      smoothPhysicalPairOuterRamp b N T width t) ≤
      ∑ t ∈ labelledPrimeTuples 2 N,
        (W b N T t + ∑ i : Fin 4,
          if t ∈ localizedPhysicalStrip b N T width i
          then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro t ht
        have hpoint := smoothPhysicalPairOuterRamp_sub_W_le_localized_strips (b := b)
          hN hT hwidth ht
        linarith only [hpoint]
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_actual_labelled_W_eq_source_card,
        Finset.sum_comm]
      apply congrArg (fun x : ℝ =>
        ((realHalfProductSource b N T).card : ℝ) + x)
      apply Finset.sum_congr rfl
      intro i hi
      exact hsum i

theorem localizedPhysicalStrip_weight_ne_zero
    {b T width : ℝ} {N : ℕ} (hwidth : 0 < width)
    {i : Fin 4} {t : Fin 2 → Fin (N + 1)}
    (ht : t ∈ localizedPhysicalStrip b N T width i) :
    smoothPhysicalPairOuterRamp b N T width t ≠ 0 := by
  have hAll : ∀ j : Fin 4,
      -width < physicalPairMargins b N T t j :=
    (Finset.mem_filter.mp ht).2.2
  have hpos (j : Fin 4) :
      0 < smoothGateUpperStep width (physicalPairMargins b N T t j) := by
    have hnonneg := smoothGateUpperStep_nonneg width (physicalPairMargins b N T t j)
    have hne : smoothGateUpperStep width (physicalPairMargins b N T t j) ≠ 0 := by
      intro hzero
      have hle := (smoothGateUpperStep_eq_zero_iff hwidth).mp hzero
      exact (not_le_of_gt (hAll j)) hle
    exact lt_of_le_of_ne hnonneg hne.symm
  unfold smoothPhysicalPairOuterRamp
  exact ne_of_gt (Finset.prod_pos (fun j hj => hpos j))

theorem localizedPhysicalStrip_product_lt_exp_mul_N
    {b T width : ℝ} {N : ℕ}
    (hN : (1 : ℝ) < N) (hwidth : 0 < width)
    {i : Fin 4} {t : Fin 2 → Fin (N + 1)}
    (ht : t ∈ localizedPhysicalStrip b N T width i) :
    (((tuplePair t).1 * (tuplePair t).2 : ℕ) : ℝ) <
      Real.exp width * (N : ℝ) := by
  have htPrime : t ∈ labelledPrimeTuples 2 N :=
    (Finset.mem_filter.mp ht).1
  exact smoothPhysicalPairOuterRamp_nonzero_product_lt_exp_mul_N
    hN hwidth htPrime (localizedPhysicalStrip_weight_ne_zero hwidth ht)

end
end ImbalancedChen.P3BLocalizedSmoothBoundary

#print axioms ImbalancedChen.P3BLocalizedSmoothBoundary.smoothPhysicalPairOuterRamp_sub_W_le_localized_strips
#print axioms ImbalancedChen.P3BLocalizedSmoothBoundary.sum_smoothPhysicalPairOuterRamp_le_source_card_add_localized_strips

