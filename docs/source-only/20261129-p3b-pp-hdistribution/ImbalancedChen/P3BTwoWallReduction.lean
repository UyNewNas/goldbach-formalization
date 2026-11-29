import ImbalancedChen.P3BOrderStripUniform
import ImbalancedChen.P3BThreeStripReduction
import Mathlib.Tactic

/-!
# Correctly localized physical boundary: only walls 1 and 3 remain

Wall 2 has already been proved negligible by the original cutoff.
Wall 0 is now unconditionally negligible, uniformly for all sufficiently
small N-independent smooth widths, from the original real PNT/Mertens
ordered half-product source mass.

The two remaining *localized* physical wall charges are the imbalance
wall i=1 and the complete-product shell i=3, with support product
strictly < exp(width)*N. Their actual quantitative estimates remain open.
No signed PP or density theorem is invented here.
-/

namespace ImbalancedChen.P3BTwoWallReduction
noncomputable section

open Filter
open scoped BigOperators
open ImbalancedChen.P4BOuterRampRoughness
open ImbalancedChen.P3BLocalizedSmoothBoundary
open ImbalancedChen.P3BOrderStripMass

/-- Every accuracy budget has a fixed positive smoothing-width ceiling
under which only the *actual localized* walls 1 and 3 must be paid
analytically. The local order wall i=0 is an unconditional PNT/Mertens
consequence; the local lower-product wall i=2 is already paid elsewhere. -/
theorem exists_uniform_three_wall_budget_of_two_walls
    {b kappa theta : ℝ}
    (hb : 0 < b) (htheta : 0 < theta)
    (hbelow : theta < baseline b kappa) :
    ∀ delta : ℝ, 0 < delta →
      ∃ omegaMax : ℝ, 0 < omegaMax ∧
        ∀ omega : ℝ, 0 < omega → omega ≤ omegaMax →
          (∀ᶠ N : ℕ in atTop, Even N →
            (∑ i ∈ ((Finset.univ : Finset (Fin 4)).erase (2 : Fin 4)).erase (0 : Fin 4),
              ((localizedPhysicalStrip b N
                (manuscriptHalfProductCutoff kappa N) omega i).card : ℝ)) ≤
              (delta / 8) * ((N : ℝ) / Real.log (N : ℝ))) →
          ∀ᶠ N : ℕ in atTop, Even N →
            (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (2 : Fin 4),
              ((localizedPhysicalStrip b N
                (manuscriptHalfProductCutoff kappa N) omega i).card : ℝ)) ≤
              (delta / 4) * ((N : ℝ) / Real.log (N : ℝ)) := by
  intro delta hdelta
  have hdelta8 : 0 < delta / 8 := by linarith only [hdelta]
  obtain ⟨omegaMax, hmaxPos, hOrder⟩ :=
    exists_uniform_order_strip_width_budget hb htheta hbelow
      (delta / 8) hdelta8
  refine ⟨omegaMax, hmaxPos, ?_⟩
  intro omega homega homegaMax hTwo
  have hOrderN := hOrder omega homega homegaMax
  filter_upwards [hOrderN, hTwo] with N hOrderAtN hTwoAtN
  intro hEven
  have hsum :
      (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (2 : Fin 4),
        ((localizedPhysicalStrip b N
          (manuscriptHalfProductCutoff kappa N) omega i).card : ℝ)) =
        ((localizedPhysicalStrip b N
          (manuscriptHalfProductCutoff kappa N) omega (0 : Fin 4)).card : ℝ) +
        ∑ i ∈ ((Finset.univ : Finset (Fin 4)).erase (2 : Fin 4)).erase (0 : Fin 4),
          ((localizedPhysicalStrip b N
            (manuscriptHalfProductCutoff kappa N) omega i).card : ℝ) := by
      exact (Finset.add_sum_erase
        ((Finset.univ : Finset (Fin 4)).erase (2 : Fin 4))
        (fun i => ((localizedPhysicalStrip b N
          (manuscriptHalfProductCutoff kappa N) omega i).card : ℝ))
        (by decide : (0 : Fin 4) ∈
          (Finset.univ : Finset (Fin 4)).erase (2 : Fin 4))).symm
  calc
    (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (2 : Fin 4),
      ((localizedPhysicalStrip b N
        (manuscriptHalfProductCutoff kappa N) omega i).card : ℝ)) =
      ((localizedPhysicalStrip b N
        (manuscriptHalfProductCutoff kappa N) omega (0 : Fin 4)).card : ℝ) +
        ∑ i ∈ ((Finset.univ : Finset (Fin 4)).erase (2 : Fin 4)).erase (0 : Fin 4),
          ((localizedPhysicalStrip b N
            (manuscriptHalfProductCutoff kappa N) omega i).card : ℝ) := hsum
    _ ≤ (delta / 8) * ((N : ℝ) / Real.log (N : ℝ)) +
          (delta / 8) * ((N : ℝ) / Real.log (N : ℝ)) :=
      add_le_add (hOrderAtN hEven) (hTwoAtN hEven)
    _ = (delta / 4) * ((N : ℝ) / Real.log (N : ℝ)) := by ring

end
end ImbalancedChen.P3BTwoWallReduction

#print axioms ImbalancedChen.P3BTwoWallReduction.exists_uniform_three_wall_budget_of_two_walls

