import ImbalancedChen.P3BBadnessStripEstimate
import ImbalancedChen.P3BOrderStripUniform
import Mathlib.Tactic

/-!
# Uniform localized badness-wall budget

The actual wall 1 is decomposed into its overlap with the already-paid
order wall 0 and the genuine exponent transition. The latter is the
difference of two real-exponent ordered sources with their common main
term cancelled before scaling. One beta and one positive width ceiling
are selected before N grows.
-/

namespace ImbalancedChen.P3BBadnessStripMass

noncomputable section
open Filter
open ImbalancedChen.P3BBadnessStrip
open ImbalancedChen.P3BOrderStripMass
open ImbalancedChen.P3BLocalizedSmoothBoundary
open ImbalancedChen.P4BOuterRampRoughness

/-- For every requested accuracy, all sufficiently small positive fixed
smooth widths make the entire LOCALIZED badness wall i=1 negligible.
This includes its overlap with the ordering wall. -/
theorem exists_uniform_badness_strip_width_budget
    {b kappa theta : ℝ}
    (hb : 0 < b) (hb1 : b < 1)
    (htheta : 0 < theta)
    (hbelow : theta < baseline b kappa) :
    ∀ delta : ℝ, 0 < delta →
      ∃ omegaMax : ℝ, 0 < omegaMax ∧
        ∀ omega : ℝ, 0 < omega → omega ≤ omegaMax →
          ∀ᶠ N : ℕ in atTop, Even N →
            ((localizedPhysicalStrip b N
              (manuscriptHalfProductCutoff kappa N) omega (1 : Fin 4)).card : ℝ) ≤
              delta * ((N : ℝ) / Real.log (N : ℝ)) := by
  intro delta hdelta
  have hdelta2 : 0 < delta / 2 := by linarith only [hdelta]
  obtain ⟨orderMax, hOrderMax, hOrder⟩ :=
    exists_uniform_order_strip_width_budget hb htheta hbelow
      (delta / 2) hdelta2
  let eta : ℝ := delta / 24
  have heta : 0 < eta := by dsimp [eta]; linarith only [hdelta]
  let beta : ℝ := b * Real.exp (-eta)
  have hExpPos : 0 < Real.exp (-eta) := Real.exp_pos _
  have hExpLt : Real.exp (-eta) < 1 :=
    (Real.exp_lt_one_iff).mpr (by linarith only [heta])
  have hbetaPos : 0 < beta := by
    dsimp [beta]
    exact mul_pos hb hExpPos
  have hbetaLt : beta < b := by
    dsimp [beta]
    exact mul_lt_of_lt_one_right hb hExpLt
  have hbeta1 : beta < 1 := hbetaLt.trans hb1
  have hlogDiff : Real.log (1 / beta) - Real.log (1 / b) = eta := by
    have hbne : b ≠ 0 := ne_of_gt hb
    have hene : Real.exp (-eta) ≠ 0 := ne_of_gt hExpPos
    have hdiv : 1 / (b * Real.exp (-eta)) =
        (1 / b) * (1 / Real.exp (-eta)) := by
      field_simp [hbne, hene]
    have hlogExp : Real.log (1 / Real.exp (-eta)) = eta := by
      rw [one_div, Real.log_inv, Real.log_exp]
      ring
    dsimp [beta]
    rw [hdiv, Real.log_mul (one_div_ne_zero hbne) (one_div_ne_zero hene), hlogExp]
    ring
  have hBaseGap : 0 < baseline b kappa - theta := sub_pos.mpr hbelow
  have hBetaGap : 0 < (b - beta) * theta :=
    mul_pos (sub_pos.mpr hbetaLt) htheta
  have hLog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let badMax : ℝ := min ((baseline b kappa - theta) / 4)
    (min (((b - beta) * theta) / 2) (Real.log 2 / 2))
  have hBadMax : 0 < badMax := by
    dsimp [badMax]
    apply lt_min
    · exact div_pos hBaseGap (by norm_num)
    · apply lt_min
      · exact div_pos hBetaGap (by norm_num)
      · exact div_pos hLog2 (by norm_num)
  let omegaMax : ℝ := min orderMax badMax
  have hOmegaMax : 0 < omegaMax := by
    dsimp [omegaMax]
    exact lt_min hOrderMax hBadMax
  refine ⟨omegaMax, hOmegaMax, ?_⟩
  intro omega homega homegaMax
  have homegaOrder : omega ≤ orderMax :=
    homegaMax.trans (min_le_left _ _)
  have homegaBad : omega ≤ badMax :=
    homegaMax.trans (min_le_right _ _)
  have homegaGap4 : omega ≤ (baseline b kappa - theta) / 4 :=
    homegaBad.trans (min_le_left _ _)
  have homegaBeta : omega ≤ ((b - beta) * theta) / 2 :=
    homegaBad.trans ((min_le_right _ _).trans (min_le_left _ _))
  have homegaLog2 : omega ≤ Real.log 2 / 2 :=
    homegaBad.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hgap : 2 * omega ≤ baseline b kappa - theta := by
    linarith only [homegaGap4, hBaseGap]
  have hrel : omega < (b - beta) * theta := by
    linarith only [homegaBeta, hBetaGap]
  have hwidthLog2 : omega ≤ Real.log 2 := by
    linarith only [homegaLog2, hLog2]
  have hbudget : 2 *
      (Real.log (1 / beta) - Real.log (1 / b) + 2 * eta) ≤ delta / 2 := by
    rw [hlogDiff]
    dsimp [eta]
    linarith only [hdelta]
  have hBad := eventually_localizedBadnessOnly_card_le_massScale
    hb hb1 hbetaPos hbetaLt homega hgap hrel hwidthLog2
    heta hbudget
  have hOrd := hOrder omega homega homegaOrder
  filter_upwards [hBad, hOrd] with N hBadN hOrdN
  intro hEven
  let S1 := localizedPhysicalStrip b N
    (manuscriptHalfProductCutoff kappa N) omega (1 : Fin 4)
  let S0 := localizedPhysicalStrip b N
    (manuscriptHalfProductCutoff kappa N) omega (0 : Fin 4)
  have hsplit := Finset.card_sdiff_add_card_inter S1 S0
  have hinterSubset : S1 ∩ S0 ⊆ S0 := by
    intro u hu
    exact (Finset.mem_inter.mp hu).2
  have hinter := Finset.card_le_card hinterSubset
  have hNat : S1.card ≤ (S1 \ S0).card + S0.card := by
    omega
  have hReal : (S1.card : ℝ) ≤ ((S1 \ S0).card : ℝ) + (S0.card : ℝ) := by
    exact_mod_cast hNat
  calc
    ((localizedPhysicalStrip b N
      (manuscriptHalfProductCutoff kappa N) omega (1 : Fin 4)).card : ℝ) =
        (S1.card : ℝ) := by rfl
    _ ≤ ((S1 \ S0).card : ℝ) + (S0.card : ℝ) := hReal
    _ = ((localizedBadnessOnly b N
          (manuscriptHalfProductCutoff kappa N) omega).card : ℝ) +
        ((localizedPhysicalStrip b N
          (manuscriptHalfProductCutoff kappa N) omega (0 : Fin 4)).card : ℝ) := by
      rfl
    _ ≤ (delta / 2) * ((N : ℝ) / Real.log (N : ℝ)) +
        (delta / 2) * ((N : ℝ) / Real.log (N : ℝ)) :=
      add_le_add (hBadN hEven) (hOrdN hEven)
    _ = delta * ((N : ℝ) / Real.log (N : ℝ)) := by ring

end
end ImbalancedChen.P3BBadnessStripMass

#print axioms ImbalancedChen.P3BBadnessStripMass.exists_uniform_badness_strip_width_budget
