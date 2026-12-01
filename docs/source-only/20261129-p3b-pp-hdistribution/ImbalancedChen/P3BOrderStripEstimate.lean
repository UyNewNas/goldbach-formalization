import ImbalancedChen.P3BOrderStripSource
import ImbalancedChen.P3BOrderStripMass
import Mathlib.Tactic

/-!
# First genuine localized wall mass bound

The order wall 0 is controlled by the *existing* real ordered source
at the doubled target. The PNT+Mertens limit has already supplied
the sharp source mass; the only new work is a finite injection.

This is not a signed PP estimate, nor does it pay walls 1 or 3.
-/

namespace ImbalancedChen.P3BOrderStripMass
noncomputable section
open Filter
open ImbalancedChen.P4BOuterRampRoughness
open ImbalancedChen.P3BOrderStripSource
open ImbalancedChen.P3BLocalizedSmoothBoundary

/-- Bound a literal localized order strip by any requested coefficient,
provided a relaxed badness exponent beta and the fixed smoothing width
satisfy their explicit scalar requirements. -/
theorem eventually_local_order_strip_card_le_massScale
    {b kappa theta width beta delta : ℝ}
    (hb : 0 < b)
    (hwidth : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - theta)
    (hbeta : 0 < beta) (hbeta1 : beta < 1)
    (hrel : beta * width < (1 - beta) * theta)
    (hsmallWidth : width ≤ Real.log 2)
    (hdelta : 0 < delta)
    (hJ : 2 * (Real.log (1 / beta) + delta / 4) ≤ delta) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ((localizedPhysicalStrip b N
        (manuscriptHalfProductCutoff kappa N) width (0 : Fin 4)).card : ℝ) ≤
        delta * ((N : ℝ) / Real.log (N : ℝ)) := by
  have hdelta4 : 0 < delta / 4 := by linarith
  have hSrc := eventually_realHalfProductSource_twiceN_zero_mass_upper
    hbeta hbeta1 (delta / 4) hdelta4
  have hExp : Real.exp width ≤ (2 : ℝ) := by
    calc
      Real.exp width ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.mpr hsmallWidth
      _ = 2 := Real.exp_log (by norm_num)
  filter_upwards [hSrc, eventually_ge_atTop (2 : ℕ)] with N hSrcN hN
  intro _hEven
  have hY : Real.exp width * (N : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
    calc
      Real.exp width * (N : ℝ) ≤ (2 : ℝ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hExp (Nat.cast_nonneg _)
      _ = ((2 * N : ℕ) : ℝ) := by push_cast; ring
  have hcount := local_order_strip_card_le_relaxed_source
    hb hN hwidth hgap hbeta hbeta1 hrel hY
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hscale :
      0 ≤ (N : ℝ) / Real.log (N : ℝ) :=
    (div_pos (zero_lt_one.trans hN1) (Real.log_pos hN1)).le
  calc
    ((localizedPhysicalStrip b N
      (manuscriptHalfProductCutoff kappa N) width (0 : Fin 4)).card : ℝ) ≤
        ((realHalfProductSource beta (2 * N) 0).card : ℝ) := by
      exact_mod_cast hcount
    _ ≤ 2 * (Real.log (1 / beta) + delta / 4) *
        ((N : ℝ) / Real.log (N : ℝ)) := hSrcN
    _ ≤ delta * ((N : ℝ) / Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hJ hscale

end
end ImbalancedChen.P3BOrderStripMass

#print axioms ImbalancedChen.P3BOrderStripMass.eventually_local_order_strip_card_le_massScale

