import ImbalancedChen.P3BLocalizedSmoothBoundary
import ImbalancedChen.RealHalfProductMassSuppliers
import Mathlib.Tactic

/-!
# The actual physical smooth-outer mass: isolate the four-strip obligation

The original ordered sharp half-product source has the UNCONDITIONAL
mass limit from the pinned real PNT and weighted Mertens suppliers.
The exact physical smooth four-wall upper weight is bounded by that
sharp source plus the four literal arithmetic strips.

This module makes the only remaining strip mass budget an explicit
hypothesis; it does not assert that its analytical estimate is proved.
It retains an N-independent fixed smoothing width, which must be
chosen before the eventual quantifier.
-/

namespace ImbalancedChen.P3BSmoothOuterMass

noncomputable section

open Filter
open scoped BigOperators
open ImbalancedChen.Part3
open ImbalancedChen.P4B
open ImbalancedChen.P3BLocalizedSmoothBoundary

/-- The exact true mass asymptotic and the already-proved finite
boundary inequality pay the complete smooth upper mass, provided the
four *actual* strips have their stated quantitative budget. -/
theorem eventually_smoothPhysicalPairOuterRamp_mass_le_of_strips
    {b kappa width delta : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hkappa : 0 < kappa)
    (hwidth : 0 < width) (hdelta : 0 < delta)
    (hStrips : ∀ᶠ N : ℕ in atTop, Even N →
      (∑ i : Fin 4,
        ((localizedPhysicalStrip b N
          (manuscriptHalfProductCutoff kappa N) width i).card : ℝ)) ≤
        (delta / 2) * ((N : ℝ) / Real.log (N : ℝ))) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ labelledPrimeTuples 2 N,
        smoothPhysicalPairOuterRamp b N
          (manuscriptHalfProductCutoff kappa N) width t) ≤
        (Real.log (1 / b) + delta) *
          ((N : ℝ) / Real.log (N : ℝ)) := by
  let J : ℝ := Real.log (1 / b)
  have hdelta2 : 0 < delta / 2 := by linarith
  have hMass : ∀ᶠ N : ℕ in atTop,
      ((realHalfProductSource b N
        (manuscriptHalfProductCutoff kappa N)).card : ℝ) /
          ((N : ℝ) / Real.log (N : ℝ)) < J + delta / 2 := by
    exact (tendsto_realHalfProductSource_manuscriptCutoff_mass_of_suppliers
      hb hb1 hkappa).eventually (gt_mem_nhds (by dsimp [J]; linarith))
  filter_upwards [hStrips, hMass, eventually_ge_atTop (2 : ℕ)] with N
    hStripsN hMassN hN
  intro hEven
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hScale : 0 < (N : ℝ) / Real.log (N : ℝ) :=
    div_pos (zero_lt_one.trans hN1) (Real.log_pos hN1)
  have hNpos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
  have hT : 0 < manuscriptHalfProductCutoff kappa N := by
    unfold manuscriptHalfProductCutoff
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hNpos _)
  have hCard :
      ((realHalfProductSource b N
        (manuscriptHalfProductCutoff kappa N)).card : ℝ) ≤
        (J + delta / 2) * ((N : ℝ) / Real.log (N : ℝ)) :=
    le_of_lt ((div_lt_iff₀ hScale).mp hMassN)
  calc
    (∑ t ∈ labelledPrimeTuples 2 N,
      smoothPhysicalPairOuterRamp b N
        (manuscriptHalfProductCutoff kappa N) width t) ≤
        ((realHalfProductSource b N
          (manuscriptHalfProductCutoff kappa N)).card : ℝ) +
          ∑ i : Fin 4,
            ((localizedPhysicalStrip b N
              (manuscriptHalfProductCutoff kappa N) width i).card : ℝ) :=
      sum_smoothPhysicalPairOuterRamp_le_source_card_add_localized_strips
        hN1 hT hwidth
    _ ≤ (J + delta / 2) * ((N : ℝ) / Real.log (N : ℝ)) +
          (delta / 2) * ((N : ℝ) / Real.log (N : ℝ)) :=
      add_le_add hCard (hStripsN hEven)
    _ = (Real.log (1 / b) + delta) *
          ((N : ℝ) / Real.log (N : ℝ)) := by dsimp [J]; ring

end

end ImbalancedChen.P3BSmoothOuterMass

#print axioms ImbalancedChen.P3BSmoothOuterMass.eventually_smoothPhysicalPairOuterRamp_mass_le_of_strips

