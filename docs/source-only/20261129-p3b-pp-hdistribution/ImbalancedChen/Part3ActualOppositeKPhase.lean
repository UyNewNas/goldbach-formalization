import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Literal phase of the opposite-sign Bruhat orbit. -/
namespace ImbalancedChen.Part3.ActualOppositeKProduct20261112

noncomputable section
open Complex

def oscillation (b v : ℝ) : ℂ := exp (I*((b*Real.sinh v : ℝ) : ℂ))

theorem norm_oscillation (b v : ℝ) : ‖oscillation b v‖=1 := by
  simp [oscillation,Complex.norm_exp,Complex.mul_re]

end
end ImbalancedChen.Part3.ActualOppositeKProduct20261112
