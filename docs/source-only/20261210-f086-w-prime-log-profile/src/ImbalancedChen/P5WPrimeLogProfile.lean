import ImbalancedChen.P5ZU1011CompactLogIntervalSmoothing
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

namespace ImbalancedChen.P5Z.WPrimeLogProfile
noncomputable section
open scoped ContDiff
open U1011CompactLogIntervalSmoothing

/-- Smooth extension of the positive prime argument; it is unchanged on
every original prime (and on every real x >= 2). The auxiliary cutoff is
not an arithmetic restriction or a change to the original dyadic support. -/
def safeArg (x : ℝ) : ℝ :=
  2 + Real.smoothTransition (2*x-3) * (x-2)

private theorem safeArg_gt_one (x : ℝ) : 1 < safeArg x := by
  unfold safeArg
  by_cases h : x ≤ 3/2
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2*x-3 ≤ 0)]
    norm_num
  · by_cases hx : 2 ≤ x
    · have hh := mul_nonneg (Real.smoothTransition.nonneg (2*x-3)) (sub_nonneg.mpr hx)
      linarith
    · have hh := mul_le_mul_of_nonpos_right (Real.smoothTransition.le_one (2*x-3))
        (sub_nonpos.mpr (le_of_not_ge hx))
      linarith

private theorem safeArg_eq {x : ℝ} (hx : 2 ≤ x) : safeArg x = x := by
  unfold safeArg
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*x-3), one_mul]
  ring

private theorem safeArg_smooth : ContDiff ℝ ∞ safeArg := by
  unfold safeArg
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_id.sub contDiff_const))

private theorem logSafe_smooth : ContDiff ℝ ∞ (fun x => Real.log (safeArg x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (Real.contDiffAt_log.mpr (ne_of_gt (zero_lt_one.trans (safeArg_gt_one x)))).comp x
    safeArg_smooth.contDiffAt

/-- The actual Lambda/log multiplier on original primes, not a factor
weight on arbitrary HB composite variables. -/
def reciprocalLog (x : ℝ) : ℝ := (Real.log (safeArg x))⁻¹

theorem reciprocalLog_smooth : ContDiff ℝ ∞ reciprocalLog :=
  logSafe_smooth.inv (fun x => (Real.log_pos (safeArg_gt_one x)).ne')

theorem reciprocalLog_eq {x : ℝ} (hx : 2 ≤ x) :
    reciprocalLog x = 1 / Real.log x := by
  simp only [reciprocalLog, safeArg_eq hx, one_div]

/-- One original labelled W prefix slot. The same smoothing function,
width and endpoints as the production primeSmoothWeight are used.
The label/carrier identity is a separate actual arithmetic obligation. -/
def prefixProfile (inner : Bool) (δ a b N : ℝ) (x : ℝ) : ℂ :=
  ((weight inner δ a b (Real.log (safeArg x) / Real.log N) *
    reciprocalLog x : ℝ) : ℂ)

theorem prefixProfile_smooth (inner : Bool) (δ a b N : ℝ) :
    ContDiff ℝ ∞ (prefixProfile inner δ a b N) := by
  exact Complex.ofRealCLM.contDiff.comp
    (((contDiff_weight inner δ a b).comp (logSafe_smooth.div_const (Real.log N))).mul
      reciprocalLog_smooth)

theorem prefixProfile_eq (inner : Bool) (δ a b N : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    prefixProfile inner δ a b N x =
      ((weight inner δ a b (Real.log x / Real.log N) *
        (1 / Real.log x) : ℝ) : ℂ) := by
  simp only [prefixProfile, safeArg_eq hx, reciprocalLog_eq hx]

end
end ImbalancedChen.P5Z.WPrimeLogProfile
