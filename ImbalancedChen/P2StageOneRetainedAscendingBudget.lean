import ImbalancedChen.P2StageOneUpperBudget

/-!
Stage I: the existing G16 selected-inner-union candidate, with G15 credit
discarded by nonnegativity. The frozen original G1--G22 table, K1 and both
independent reserves are unchanged. The selected 2579-row Q96 numerator is
the already recorded candidate in OriginalG16PullingReuse20261203.
This is a scalar sufficient cut, NOT an accepted actual integral bound.
-/

namespace ImbalancedChen.P2StageOneRetainedAscendingBudget

open scoped BigOperators
open P2StageOneUpperBudget

/-- First fourteen readable savings, with the original four base costs. -/
def firstFourteenRawUpper : ℚ :=
  readableBase - ∑ j : Fin 14, readableSaving ⟨j.val, by omega⟩

/-- Fixed candidate numerator, not a certified physical gain. -/
def selectedAscendingFloor : ℚ := 790845968550146268433692 / (2 : ℚ)^96

/-- The exact existing selected credit pays the first-fourteen raw cost
and both original independent allowances at the fixed S1 cap. -/
theorem selected_ascending_credit_pays_both_reserves :
    (firstFourteenRawUpper : ℝ) - (selectedAscendingFloor : ℝ) +
      (P2OriginalCertificateBudget.upperReserve : ℝ) +
      (P2OriginalCertificateBudget.upperReserve : ℝ) < upperCap := by
  norm_num [firstFourteenRawUpper, readableBase, readableSaving,
    Fin.sum_univ_succ, selectedAscendingFloor, upperCap,
    P2OriginalCertificateBudget.upperReserve]

/-- Only the original ascending integral credit need be certified in this
cut. The radial integral is nonnegative. This exact inequality is the
receiver for the existing retained-eighth same-rho estimate; the actual
parent-six bound, the selected ascending integral, and the two distinct
error estimates remain obligations and are not proved by this theorem. -/
theorem upperCap_of_same_rho_retained_ascending_credit
    (density parentSix radial ascending finiteError coefficientError : ℝ)
    (hparent : parentSix ≤ (firstFourteenRawUpper : ℝ) + finiteError)
    (hradial : 0 ≤ radial)
    (hascending : (selectedAscendingFloor : ℝ) ≤ ascending)
    (hfinite : finiteError ≤ (P2OriginalCertificateBudget.upperReserve : ℝ))
    (hcoefficient : coefficientError ≤ (P2OriginalCertificateBudget.upperReserve : ℝ))
    (hsame : density ≤ parentSix - (radial + ascending) + coefficientError) :
    density < upperCap := by
  linarith only [selected_ascending_credit_pays_both_reserves,
    hparent, hradial, hascending, hfinite, hcoefficient, hsame]

end ImbalancedChen.P2StageOneRetainedAscendingBudget

#print axioms ImbalancedChen.P2StageOneRetainedAscendingBudget.selected_ascending_credit_pays_both_reserves
#print axioms ImbalancedChen.P2StageOneRetainedAscendingBudget.upperCap_of_same_rho_retained_ascending_credit
