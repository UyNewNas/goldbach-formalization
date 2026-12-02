import ImbalancedChen.Part3CompactCuspParabolicL2
import ImbalancedChen.Part3Gamma0GeneralCuspUnitPeriod

/-! The actual normalized compact-strip seed and the two historical spatial vectors. -/

noncomputable section
open Set Matrix Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups

namespace ImbalancedChen.Part3.NormalizedCuspCompactPoincare20261026b

open Gamma0GeneralCuspUnitPeriod20261025a CompactCuspParabolicL220261025a

def physicalFrameSeed (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (m : ℤ)
    (ψ : ℝ → ℂ) (z : UpperHalfPlane) : ℂ :=
  cuspStripSeed m ψ ((normalizedScaling N hN g)⁻¹ • z)

end ImbalancedChen.Part3.NormalizedCuspCompactPoincare20261026b

namespace ImbalancedChen.Part3.ActualContinuousPoincarePairing20261110

open Gamma0GeneralCuspWidth20261025a Gamma0GeneralCuspUnitPeriod20261025a
open Gamma0ActualCuspsSourceOnly Gamma0QuotientCellPushforward20261025a
open Gamma0ComplexL1PoincareUnfolding20261025a Gamma0ActualParabolicUnfolding20261025a
open CompactCuspParabolicL220261025a ActualInfinityKloostermanSeed20261025a
open NormalizedCuspCompactPoincare20261026b

private theorem scaling_infty (N : ℕ) (hN : 0 < N) :
    normalizedScaling N hN (1 : SL(2, ℤ)) = 1 := by
  apply Subtype.ext
  rw [normalizedScaling_entries, cuspWidth_infinity N hN]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

/-- The infinity branch is the genuine parabolic quotient Poincare
series. The other branch uses the normalized source sigmaOne. -/
def originalPoincare (N : ℕ) [NeZero N] (one : Bool) (m : ℤ) (ψ : ℝ → ℂ) :
    Gamma0OrbitSpace N → ℂ :=
  if one then complexPoincare N (physicalFrameSeed N (NeZero.pos N) cuspOneMatrix m ψ)
  else parabolicComplexPoincare N (fourierRadialSeed m ψ)

def originalFrame (one : Bool) : SL(2, ℤ) := if one then cuspOneMatrix else 1

theorem original_eq_framed (N : ℕ) [NeZero N] (one : Bool) (m : ℤ) (ψ : ℝ → ℂ)
    (hc : HasCompactSupport ψ) (hpos : tsupport ψ ⊆ Ioi (0 : ℝ)) :
    originalPoincare N one m ψ =
      complexPoincare N (physicalFrameSeed N (NeZero.pos N) (originalFrame one) m ψ) := by
  cases one
  · simp only [originalPoincare, Bool.false_eq_true, if_false,
      compactCusp_quotient_eq_full N m ψ hc hpos]
    congr 1
    funext z
    simp [physicalFrameSeed, originalFrame, scaling_infty]
  · rfl

end ImbalancedChen.Part3.ActualContinuousPoincarePairing20261110
