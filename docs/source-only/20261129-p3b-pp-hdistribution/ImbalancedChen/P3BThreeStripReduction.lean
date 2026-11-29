import ImbalancedChen.P3BLowerStripAsymptotic
import Mathlib.Tactic

/-!
# The four-wall physical strip budget reduces to only three strips

The index-2 lower-product strip is unconditionally negligible by
the physical product cutoff, so only the other three arithmetic wall
strip counts need new quantitative estimates.

The same fixed smoothing width is used in all four wall definitions.
No uniform-over-N width choice, altered source, or signed monotonicity
assumption is introduced.
-/

namespace ImbalancedChen.P3BThreeStripReduction

noncomputable section

open Filter
open scoped BigOperators
open ImbalancedChen.P4B
open ImbalancedChen.P3BLowerProductStrip

theorem eventually_four_strips_le_of_three_strips
    {b kappa width delta : ℝ}
    (hkappa : 0 < kappa) (hdelta : 0 < delta)
    (hThree : ∀ᶠ N : ℕ in atTop, Even N →
      (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (2 : Fin 4),
        ((physicalPairArithmeticStrip b N
          (manuscriptHalfProductCutoff kappa N) width i).card : ℝ)) ≤
        (delta / 4) * ((N : ℝ) / Real.log (N : ℝ))) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ i : Fin 4,
        ((physicalPairArithmeticStrip b N
          (manuscriptHalfProductCutoff kappa N) width i).card : ℝ)) ≤
        (delta / 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
  have hdelta4 : 0 < delta / 4 := by linarith
  have hLower : ∀ᶠ N : ℕ in atTop, Even N →
      ((physicalPairArithmeticStrip b N
        (manuscriptHalfProductCutoff kappa N) width (2 : Fin 4)).card : ℝ) ≤
        (delta / 4) * ((N : ℝ) / Real.log (N : ℝ)) :=
    eventually_lower_product_strip_card_le_massScale hkappa
      (delta / 4) hdelta4
  filter_upwards [hLower, hThree] with N hLowerN hThreeN
  intro hEven
  calc
    (∑ i : Fin 4,
      ((physicalPairArithmeticStrip b N
        (manuscriptHalfProductCutoff kappa N) width i).card : ℝ)) =
      ((physicalPairArithmeticStrip b N
        (manuscriptHalfProductCutoff kappa N) width (2 : Fin 4)).card : ℝ) +
        ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (2 : Fin 4),
          ((physicalPairArithmeticStrip b N
            (manuscriptHalfProductCutoff kappa N) width i).card : ℝ) := by
      exact (Finset.add_sum_erase (Finset.univ : Finset (Fin 4))
        (fun i => ((physicalPairArithmeticStrip b N
          (manuscriptHalfProductCutoff kappa N) width i).card : ℝ))
          (Finset.mem_univ (2 : Fin 4))).symm
    _ ≤ (delta / 4) * ((N : ℝ) / Real.log (N : ℝ)) +
        (delta / 4) * ((N : ℝ) / Real.log (N : ℝ)) :=
      add_le_add (hLowerN hEven) (hThreeN hEven)
    _ = (delta / 2) * ((N : ℝ) / Real.log (N : ℝ)) := by ring

end

end ImbalancedChen.P3BThreeStripReduction

#print axioms ImbalancedChen.P3BThreeStripReduction.eventually_four_strips_le_of_three_strips

