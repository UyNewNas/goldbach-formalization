import ImbalancedChen.P3BBadnessStripUniform
import Mathlib.Tactic

/-!
# Mainline B: only the localized upper-product wall remains

The localized lower-product wall 2 is already negligible. The localized
order wall 0 and badness wall 1 are now both unconditional consequences
of the existing real PNT / weighted Mertens source mass, with one fixed
positive smoothing width ceiling chosen before N grows.

Consequently the complete localized strip budget reduces to the sole
physical upper-product shell wall 3. This theorem is only a finite/
asymptotic budget reduction; it does not estimate wall 3 or signed PP.
-/

namespace ImbalancedChen.P3BOneWallReduction

noncomputable section

open Filter
open scoped BigOperators
open ImbalancedChen.P4BOuterRampRoughness
open ImbalancedChen.P3BLocalizedSmoothBoundary
open ImbalancedChen.P3BOrderStripMass
open ImbalancedChen.P3BBadnessStripMass

/-- For every strip accuracy there is one fixed positive width ceiling.
Below it, a quantitative estimate for the localized upper-product wall
3 alone supplies the entire localized 0/1/3 budget consumed by the
previous four-wall reduction. -/
theorem exists_uniform_three_wall_budget_of_upper_wall
    {b kappa theta : ℝ}
    (hb : 0 < b) (hb1 : b < 1)
    (htheta : 0 < theta)
    (hbelow : theta < baseline b kappa) :
    ∀ delta : ℝ, 0 < delta →
      ∃ omegaMax : ℝ, 0 < omegaMax ∧
        ∀ omega : ℝ, 0 < omega → omega ≤ omegaMax →
          (∀ᶠ N : ℕ in atTop, Even N →
            ((localizedPhysicalStrip b N
              (manuscriptHalfProductCutoff kappa N) omega (3 : Fin 4)).card : ℝ) ≤
              (delta / 12) * ((N : ℝ) / Real.log (N : ℝ))) →
          ∀ᶠ N : ℕ in atTop, Even N →
            (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (2 : Fin 4),
              ((localizedPhysicalStrip b N
                (manuscriptHalfProductCutoff kappa N) omega i).card : ℝ)) ≤
              (delta / 4) * ((N : ℝ) / Real.log (N : ℝ)) := by
  intro delta hdelta
  have hdelta12 : 0 < delta / 12 := by linarith only [hdelta]
  obtain ⟨orderMax, hOrderMax, hOrder⟩ :=
    exists_uniform_order_strip_width_budget hb htheta hbelow
      (delta / 12) hdelta12
  obtain ⟨badMax, hBadMax, hBad⟩ :=
    exists_uniform_badness_strip_width_budget hb hb1 htheta hbelow
      (delta / 12) hdelta12
  let omegaMax : ℝ := min orderMax badMax
  have hOmegaMax : 0 < omegaMax := by
    dsimp [omegaMax]
    exact lt_min hOrderMax hBadMax
  refine ⟨omegaMax, hOmegaMax, ?_⟩
  intro omega homega homegaMax hUpper
  have hOrderN := hOrder omega homega
    (homegaMax.trans (min_le_left _ _))
  have hBadN := hBad omega homega
    (homegaMax.trans (min_le_right _ _))
  filter_upwards [hOrderN, hBadN, hUpper] with N h0 h1 h3
  intro hEven
  let f : Fin 4 → ℝ := fun i =>
    ((localizedPhysicalStrip b N
      (manuscriptHalfProductCutoff kappa N) omega i).card : ℝ)
  have hsum :
      (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (2 : Fin 4), f i) =
        f 0 + f 1 + f 3 := by
    norm_num [Fin.sum_univ_succ]
    change f 0 + (f 1 + (f 2 + f 3)) - f 2 = f 0 + f 1 + f 3
    ring
  calc
    (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (2 : Fin 4),
      ((localizedPhysicalStrip b N
        (manuscriptHalfProductCutoff kappa N) omega i).card : ℝ)) =
        f 0 + f 1 + f 3 := hsum
    _ ≤ (delta / 12) * ((N : ℝ) / Real.log (N : ℝ)) +
        (delta / 12) * ((N : ℝ) / Real.log (N : ℝ)) +
        (delta / 12) * ((N : ℝ) / Real.log (N : ℝ)) :=
      add_le_add (add_le_add (h0 hEven) (h1 hEven)) (h3 hEven)
    _ = (delta / 4) * ((N : ℝ) / Real.log (N : ℝ)) := by ring

end
end ImbalancedChen.P3BOneWallReduction

#print axioms ImbalancedChen.P3BOneWallReduction.exists_uniform_three_wall_budget_of_upper_wall
