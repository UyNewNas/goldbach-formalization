import ImbalancedChen.Part5OriginalU34H430AffineCellBridge

/-! Exact original affine residual branches used when splitting the
H248/H430 integral into cells. Reuses the manuscript's v_eq_A/v_eq_C. -/

namespace ImbalancedChen.Part5UpperTables.OriginalU34

theorem mainResidual_eq_A_branch (t : ℝ) (ht : t ≤ VariableEnvelope.mu) :
    mainResidual t = (1 / 2 : ℝ) + (-1 / 2 : ℝ) * t := by
  unfold mainResidual
  rw [VariableEnvelope.v_eq_A ht]
  dsimp [VariableEnvelope.A]
  ring

theorem mainResidual_eq_C_branch (t : ℝ) (ht : VariableEnvelope.mu ≤ t) :
    mainResidual t = (57 / 64 : ℝ) + (-5 / 2 : ℝ) * t := by
  unfold mainResidual
  rw [VariableEnvelope.v_eq_C ht]
  dsimp [VariableEnvelope.C]
  ring

theorem tailResidual_eq_affine (t : ℝ) :
    tailResidual t = (1 / 2 : ℝ) + (-1 : ℝ) * t := by
  unfold tailResidual
  ring

end ImbalancedChen.Part5UpperTables.OriginalU34

