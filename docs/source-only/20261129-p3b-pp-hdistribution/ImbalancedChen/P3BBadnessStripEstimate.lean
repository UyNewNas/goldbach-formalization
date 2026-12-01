import ImbalancedChen.P3BBadnessStripMass
import Mathlib.Tactic

/-!
# Quantitative localized badness-only strip estimate

This theorem retains explicit beta, smoothing width and asymptotic
accuracy. It uses the exact source difference at the same doubled-target
normalization, then only once compares 2N/log(2N) with 2N/log N.
-/

namespace ImbalancedChen.P3BBadnessStripMass

noncomputable section
open Filter
open ImbalancedChen.P3BBadnessStrip
open ImbalancedChen.P4BOuterRampRoughness

/-- The localized wall-1 transition outside wall 0 is small whenever
its relaxed exponent source difference has the requested scalar budget. -/
theorem eventually_localizedBadnessOnly_card_le_massScale
    {b kappa theta width beta eps delta : ℝ}
    (hb : 0 < b) (hb1 : b < 1)
    (hbetaPos : 0 < beta) (hbeta : beta < b)
    (hwidth : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - theta)
    (hrel : width < (b - beta) * theta)
    (hwidthLog2 : width ≤ Real.log 2)
    (heps : 0 < eps)
    (hbudget : 2 *
      (Real.log (1 / beta) - Real.log (1 / b) + 2 * eps) ≤ delta) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ((localizedBadnessOnly b N
        (manuscriptHalfProductCutoff kappa N) width).card : ℝ) ≤
        delta * ((N : ℝ) / Real.log (N : ℝ)) := by
  have hbeta1 : beta < 1 := hbeta.trans hb1
  have hdiff := eventually_source_diff_twiceN_mass_upper
    hbetaPos hbeta1 hb hb1 hbeta.le eps heps
  have hInv : 1 / b < 1 / beta :=
    one_div_lt_one_div_of_lt hbetaPos hbeta
  have hLogDiff : 0 < Real.log (1 / beta) - Real.log (1 / b) := by
    have := Real.log_lt_log (one_div_pos.mpr hb) hInv
    linarith only [this]
  have hCoef : 0 ≤
      Real.log (1 / beta) - Real.log (1 / b) + 2 * eps := by
    linarith only [hLogDiff, heps]
  filter_upwards [hdiff, eventually_ge_atTop (2 : ℕ)] with N hdiffN hN
  intro _hEven
  have hCountNat := local_badness_strip_card_le_source_diff
    hb hN hwidth hgap hbeta hrel hwidthLog2
  have hCount :
      ((localizedBadnessOnly b N
        (manuscriptHalfProductCutoff kappa N) width).card : ℝ) ≤
      ((realHalfProductSource beta (2 * N) 0 \
        realHalfProductSource b (2 * N) 0).card : ℝ) := by
    exact_mod_cast hCountNat
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 1 < N by omega)
  have hN2 : (1 : ℝ) < ((2 * N : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < 2 * N by omega)
  have hLogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hLog2N : 0 < Real.log (((2 * N : ℕ) : ℝ)) := Real.log_pos hN2
  have hLogMono : Real.log (N : ℝ) ≤
      Real.log (((2 * N : ℕ) : ℝ)) :=
    Real.log_le_log (zero_lt_one.trans hN1) (by
      exact_mod_cast (show N ≤ 2 * N by omega))
  have hScaleComparison :
      (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) ≤
        2 * ((N : ℝ) / Real.log (N : ℝ)) := by
    have hcast : (((2 * N : ℕ) : ℝ)) = 2 * (N : ℝ) := by
      push_cast
      ring
    calc
      (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) =
          (2 * (N : ℝ)) / Real.log (((2 * N : ℕ) : ℝ)) := by rw [hcast]
      _ ≤ (2 * (N : ℝ)) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hLogN hLogMono
      _ = 2 * ((N : ℝ) / Real.log (N : ℝ)) := by ring
  have hScale : 0 ≤ (N : ℝ) / Real.log (N : ℝ) :=
    (div_pos (zero_lt_one.trans hN1) hLogN).le
  calc
    ((localizedBadnessOnly b N
      (manuscriptHalfProductCutoff kappa N) width).card : ℝ) ≤
        ((realHalfProductSource beta (2 * N) 0 \
          realHalfProductSource b (2 * N) 0).card : ℝ) := hCount
    _ ≤ (Real.log (1 / beta) - Real.log (1 / b) + 2 * eps) *
          (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) := hdiffN
    _ ≤ (Real.log (1 / beta) - Real.log (1 / b) + 2 * eps) *
          (2 * ((N : ℝ) / Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hScaleComparison hCoef
    _ = (2 * (Real.log (1 / beta) - Real.log (1 / b) + 2 * eps)) *
          ((N : ℝ) / Real.log (N : ℝ)) := by ring
    _ ≤ delta * ((N : ℝ) / Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hbudget hScale

end
end ImbalancedChen.P3BBadnessStripMass

#print axioms ImbalancedChen.P3BBadnessStripMass.eventually_localizedBadnessOnly_card_le_massScale
