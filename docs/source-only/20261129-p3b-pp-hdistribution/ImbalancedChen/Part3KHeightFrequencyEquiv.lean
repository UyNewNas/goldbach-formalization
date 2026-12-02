import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic

namespace ImbalancedChen.Part3.KHeightSchwartzP3SourceOnly

noncomputable section

/-- The exact order-height to Mathlib Fourier-frequency conversion t -> t/pi. -/
def heightFrequencyEquiv : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft
    (Units.mk0 (Real.pi⁻¹) (inv_ne_zero Real.pi_ne_zero))

@[simp]
theorem heightFrequencyEquiv_apply (t : ℝ) :
    heightFrequencyEquiv t = t / Real.pi := by
  change Real.pi⁻¹ * t = t / Real.pi
  rw [div_eq_mul_inv]
  ring

end

end ImbalancedChen.Part3.KHeightSchwartzP3SourceOnly
