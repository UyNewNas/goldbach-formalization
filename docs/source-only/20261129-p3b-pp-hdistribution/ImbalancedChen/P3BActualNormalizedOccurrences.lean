import ImbalancedChen.P3BActualNormalizedOccurrenceCore
import ImbalancedChen.P3BActualMediumAuxiliarySW

/-! The selected medium role attaches the original normalized coefficient. -/

namespace ImbalancedChen.P3BActualNormalizedOccurrences

noncomputable section
open scoped BigOperators ArithmeticFunction
open Part3 P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P3BActualMediumRoleProfile P3BActualMediumAuxiliarySW P3BActualSmoothRoughCutoff

/-- The selected nontrivial dyadic role is the literal atom alpha on its
carrier and vanishes, after normalization, off that carrier. -/
theorem normalizedOccurrenceFactor_mul_mellin_eq_attachRole_alpha
    (d : MediumAtom) (K k n : ℕ) (j : Fin 2 → ℕ) (y t : ℝ) (r : Role)
    (hU : (1 : ℝ) < ((2 ^ k : ℕ) : ℝ)) :
    normalizedOccurrenceFactor (chartRoughness K j) y r (.dyadic k) n *
        (n : ℂ) ^ (Complex.I * (t : ℂ)) =
      if n ∈ (attachRole d K k j y t r).alphaCarrier then (attachRole d K k j y t r).alpha n else 0 := by
  classical
  rw [attachRole_alphaCarrier, normalizedOccurrenceFactor_dyadic_apply _ _ _ _ _ hU]
  split_ifs
  · rfl
  · exact zero_mul _

end
end ImbalancedChen.P3BActualNormalizedOccurrences
