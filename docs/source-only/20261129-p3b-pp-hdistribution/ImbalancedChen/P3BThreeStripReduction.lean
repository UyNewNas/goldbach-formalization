import ImbalancedChen.P3BLocalizedSmoothBoundary
import ImbalancedChen.P3BLowerStripAsymptotic
import Mathlib.Tactic

/-!
# Corrected three-wall reduction: only local active physical strips

For each boundary wall i, the physical strip is intersected with
all four expanded smooth gates. In particular its product is within
the real complete-product support, not an arbitrary labelled pair in N².

Wall 2 (the lower product cutoff) is unconditionally negligible:
it is a subset of the previously proved global wall-2 strip.
The remaining 0,1,3 local strips are explicit analytic obligations.
-/

namespace ImbalancedChen.P3BThreeStripReduction
noncomputable section

open Filter
open scoped BigOperators
open ImbalancedChen.P4B
open ImbalancedChen.P3BLocalizedSmoothBoundary
open ImbalancedChen.P3BLowerProductStrip

/-- There is no need for the false O(N/log N) budget on unlocalized
ordering and badness strips. Only the true localized remaining three
walls are required; local lower-product wall is already negligible. -/
theorem eventually_four_strips_le_of_three_strips
    {b kappa width delta : ℝ}
    (hkappa : 0 < kappa) (hdelta : 0 < delta)
    (hThree : ∀ᶠ N : ℕ in atTop, Even N →
      (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (2 : Fin 4),
        ((localizedPhysicalStrip b N
          (manuscriptHalfProductCutoff kappa N) width i).card : ℝ)) ≤
        (delta / 4) * ((N : ℝ) / Real.log (N : ℝ))) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ i : Fin 4,
        ((localizedPhysicalStrip b N
          (manuscriptHalfProductCutoff kappa N) width i).card : ℝ)) ≤
        (delta / 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
  have hdelta4 : 0 < delta / 4 := by linarith
  have hLowerGlobal : ∀ᶠ N : ℕ in atTop, Even N →
      ((physicalPairArithmeticStrip b N
        (manuscriptHalfProductCutoff kappa N) width (2 : Fin 4)).card : ℝ) ≤
        (delta / 4) * ((N : ℝ) / Real.log (N : ℝ)) :=
    eventually_lower_product_strip_card_le_massScale
      hkappa (delta / 4) hdelta4
  filter_upwards [hThree, hLowerGlobal] with N hThreeN hLowerN
  intro hEven
  have hsubset :
      localizedPhysicalStrip b N
        (manuscriptHalfProductCutoff kappa N) width (2 : Fin 4) ⊆
      physicalPairArithmeticStrip b N
        (manuscriptHalfProductCutoff kappa N) width (2 : Fin 4) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htPrime, ⟨hwall, _⟩⟩
    exact Finset.mem_filter.mpr ⟨htPrime, hwall⟩
  have hcard :
      ((localizedPhysicalStrip b N
        (manuscriptHalfProductCutoff kappa N) width (2 : Fin 4)).card : ℝ) ≤
      ((physicalPairArithmeticStrip b N
        (manuscriptHalfProductCutoff kappa N) width (2 : Fin 4)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  calc
    (∑ i : Fin 4,
      ((localizedPhysicalStrip b N
        (manuscriptHalfProductCutoff kappa N) width i).card : ℝ)) =
      ((localizedPhysicalStrip b N
        (manuscriptHalfProductCutoff kappa N) width (2 : Fin 4)).card : ℝ) +
        ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (2 : Fin 4),
          ((localizedPhysicalStrip b N
            (manuscriptHalfProductCutoff kappa N) width i).card : ℝ) := by
      exact (Finset.add_sum_erase (Finset.univ : Finset (Fin 4))
        (fun i => ((localizedPhysicalStrip b N
          (manuscriptHalfProductCutoff kappa N) width i).card : ℝ))
          (Finset.mem_univ (2 : Fin 4))).symm
    _ ≤ (delta / 4) * ((N : ℝ) / Real.log (N : ℝ)) +
        (delta / 4) * ((N : ℝ) / Real.log (N : ℝ)) := by
      exact add_le_add (hcard.trans (hLowerN hEven)) (hThreeN hEven)
    _ = (delta / 2) * ((N : ℝ) / Real.log (N : ℝ)) := by ring

end
end ImbalancedChen.P3BThreeStripReduction

#print axioms ImbalancedChen.P3BThreeStripReduction.eventually_four_strips_le_of_three_strips

