import ImbalancedChen.P4BSmoothPhysicalPairOuterRamp
import ImbalancedChen.P4BOuterRampBoundaryUnion
import ImbalancedChen.P4BActualPairOuterRamp
import Mathlib.Tactic

namespace ImbalancedChen.P3BSmoothOuterBoundary

noncomputable section
open scoped BigOperators
open ImbalancedChen.Part3
open ImbalancedChen.P4B
open ImbalancedChen.P4BLabelledPairDictionary
open ImbalancedChen.P4BLabelledLogGeometry

/-- The true smooth physical ramp pays only the four literal signed
arithmetic strips. The original three closed walls and the strict
imbalance wall are retained. The product-wall strip has physical
width exp(width) and includes points on the original product boundary. -/
theorem smoothPhysicalPairOuterRamp_sub_W_le_arithmetic_strips
    {b T width : ℝ} {N : ℕ} (hN : (1 : ℝ) < N) (hT : 0 < T)
    (hwidth : 0 < width) {t : Fin 2 → Fin (N + 1)}
    (ht : t ∈ labelledPrimeTuples 2 N) :
    smoothPhysicalPairOuterRamp b N T width t - W b N T t ≤
      ∑ i : Fin 4,
        if -width < physicalPairMargins b N T t i ∧
          physicalPairMargins b N T t i ≤ 0
        then (1 : ℝ) else 0 := by
  have hstrict :
      (if ∀ i ∈ (Finset.univ : Finset (Fin 4)),
          0 < physicalPairMargins b N T t i then (1 : ℝ) else 0)
        ≤ W b N T t := by
    rw [W_eq_affineIndicator hN hT ht]
    by_cases hs : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        0 < physicalPairMargins b N T t i
    · have h0 := hs 0 (Finset.mem_univ _)
      have h1 := hs 1 (Finset.mem_univ _)
      have h2 := hs 2 (Finset.mem_univ _)
      have h3 := hs 3 (Finset.mem_univ _)
      have hv : affineRegion b (Real.log T / Real.log (N : ℝ)) (logPoint N t) :=
        (affineRegion_iff_positive_rescaled_margins
          b (Real.log T / Real.log (N : ℝ))
          (logPoint N t) (physicalProductWallScale N)
          (physicalProductWallScale_pos hN)).2
          ⟨le_of_lt h0, h1, le_of_lt h2, le_of_lt h3⟩
      simp only [if_pos hs, if_pos hv, le_refl]
    · simp only [if_neg hs]
      split_ifs <;> norm_num
  have hunion := ramp_product_sub_strict_indicator_le_strip_union
    (Finset.univ : Finset (Fin 4))
    (physicalPairMargins b N T t)
    (fun i => smoothGateUpperStep width (physicalPairMargins b N T t i))
    width
    (fun i _ => smoothGateUpperStep_bounds width _)
    (fun i _ hi => smoothGateUpperStep_eq_one hwidth hi.le)
    (fun i _ hi => smoothGateUpperStep_eq_zero hwidth hi)
  exact (sub_le_sub_left hstrict _).trans (by
    simpa only [smoothPhysicalPairOuterRamp, Finset.mem_univ, true_implies] using hunion)

/-- Full finite smooth-outer source mass bounded by the exact original
ordered half-product count plus the four actual arithmetic strip counts.
No asymptotic strip bound is claimed: it remains a numerical/analytic
obligation with one fixed width and the original physical endpoint. -/
theorem sum_smoothPhysicalPairOuterRamp_le_source_card_add_strip_cards
    {b T width : ℝ} {N : ℕ} (hN : (1 : ℝ) < N)
    (hT : 0 < T) (hwidth : 0 < width) :
    (∑ t ∈ labelledPrimeTuples 2 N,
      smoothPhysicalPairOuterRamp b N T width t) ≤
    ((realHalfProductSource b N T).card : ℝ) +
      ∑ i : Fin 4, ((physicalPairArithmeticStrip b N T width i).card : ℝ) := by
  have hstrips :
      (∑ t ∈ labelledPrimeTuples 2 N, ∑ i : Fin 4,
        if -width < physicalPairMargins b N T t i ∧
          physicalPairMargins b N T t i ≤ 0
        then (1 : ℝ) else 0) =
      ∑ i : Fin 4, ((physicalPairArithmeticStrip b N T width i).card : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [physicalPairArithmeticStrip, ← Finset.sum_filter]
    simp
  calc
    (∑ t ∈ labelledPrimeTuples 2 N,
      smoothPhysicalPairOuterRamp b N T width t) ≤
        ∑ t ∈ labelledPrimeTuples 2 N,
          (W b N T t +
            ∑ i : Fin 4,
              if -width < physicalPairMargins b N T t i ∧
                physicalPairMargins b N T t i ≤ 0
              then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro t ht
      have hpoint := smoothPhysicalPairOuterRamp_sub_W_le_arithmetic_strips
        (b := b) hN hT hwidth ht
      linarith only [hpoint]
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_actual_labelled_W_eq_source_card, hstrips]

end

end ImbalancedChen.P3BSmoothOuterBoundary

