import ImbalancedChen.P3BOrderStripEstimate
import Mathlib.Tactic

/-!
# An unconditional, arbitrarily small LOCALIZED order-wall budget

The source-count proof is imported from the existing real PNT/Mertens
main term at twice the target, with no new analytic hypotheses.
For any requested accuracy delta>0 and a fixed positive roughness
level theta strictly below the original baseline, choose beta close to
one, then an N-independent maximal smoothing width omegaMax.
For every smaller positive width the local physical order strip has
cardinality at most delta*N/log N for sufficiently large even N.

This pays wall 0. It does NOT pay the localized badness wall 1 or
upper-product shell wall 3, and it is not signed PP.
-/

namespace ImbalancedChen.P3BOrderStripMass
noncomputable section
open Filter
open ImbalancedChen.P4BOuterRampRoughness
open ImbalancedChen.P3BLocalizedSmoothBoundary

theorem exists_uniform_order_strip_width_budget
    {b kappa theta : ℝ}
    (hb : 0 < b) (htheta : 0 < theta)
    (hbelow : theta < baseline b kappa) :
    ∀ delta : ℝ, 0 < delta →
      ∃ omegaMax : ℝ, 0 < omegaMax ∧
        ∀ omega : ℝ, 0 < omega → omega ≤ omegaMax →
          ∀ᶠ N : ℕ in atTop, Even N →
            ((localizedPhysicalStrip b N
              (manuscriptHalfProductCutoff kappa N) omega (0 : Fin 4)).card : ℝ) ≤
              delta * ((N : ℝ) / Real.log (N : ℝ)) := by
  intro delta hdelta
  let beta : ℝ := Real.exp (-delta / 8)
  have hbeta : 0 < beta := Real.exp_pos _
  have hbeta1 : beta < 1 := by
    exact (Real.exp_lt_one_iff).mpr (by linarith only [hdelta])
  have hbetaLog : Real.log (1 / beta) = delta / 8 := by
    dsimp [beta]
    rw [one_div, ← Real.exp_neg]
    simp only [neg_div, neg_neg, Real.log_exp]
  have hJ : 2 * (Real.log (1 / beta) + delta / 4) ≤ delta := by
    rw [hbetaLog]
    linarith only [hdelta]
  have hGap : 0 < baseline b kappa - theta := sub_pos.mpr hbelow
  have hLog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let omegaMax : ℝ :=
    min (min ((baseline b kappa - theta) / 4) (Real.log 2 / 2))
      (((1 - beta) * theta) / (2 * beta))
  have hOmegaMax : 0 < omegaMax := by
    dsimp [omegaMax]
    apply lt_min
    · apply lt_min
      · exact div_pos hGap (by norm_num)
      · exact div_pos hLog2 (by norm_num)
    · exact div_pos
        (mul_pos (sub_pos.mpr hbeta1) htheta)
        (mul_pos (by norm_num) hbeta)
  refine ⟨omegaMax, hOmegaMax, ?_⟩
  intro omega homega homegaMax
  have homegaGap4 : omega ≤ (baseline b kappa - theta) / 4 :=
    homegaMax.trans ((min_le_left _ _).trans (min_le_left _ _))
  have homegaLog2 : omega ≤ Real.log (2 : ℝ) := by
    have hle : omega ≤ Real.log 2 / 2 :=
      homegaMax.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith only [hle, hLog2]
  have homegaRough : 2 * omega ≤ baseline b kappa - theta := by
    linarith only [homegaGap4, hGap]
  have homegaBeta : omega ≤ ((1 - beta) * theta) / (2 * beta) :=
    homegaMax.trans (min_le_right _ _)
  have hrel : beta * omega < (1 - beta) * theta := by
    have hhalf : beta * omega ≤ ((1 - beta) * theta) / 2 := by
      calc
        beta * omega ≤ beta * (((1 - beta) * theta) / (2 * beta)) :=
          mul_le_mul_of_nonneg_left homegaBeta hbeta.le
        _ = ((1 - beta) * theta) / 2 := by
          field_simp [ne_of_gt hbeta]
    have hpos : 0 < (1 - beta) * theta :=
      mul_pos (sub_pos.mpr hbeta1) htheta
    linarith only [hhalf, hpos]
  exact eventually_local_order_strip_card_le_massScale
    hb homega homegaRough hbeta hbeta1 hrel homegaLog2
    hdelta hJ

end
end ImbalancedChen.P3BOrderStripMass

#print axioms ImbalancedChen.P3BOrderStripMass.exists_uniform_order_strip_width_budget

