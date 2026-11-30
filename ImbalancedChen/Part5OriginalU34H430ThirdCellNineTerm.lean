import ImbalancedChen.Part5OriginalU34H430AffineCellBridge

/-! Third original U3-A H248→H430 open-cell actual gain.
Uses the generic integral-to-series certificate, not an additional
local ad-hoc log-integral proof. No AP/Chen count statement is asserted. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
open Set
open Part5OriginalUpsilon5CausalDictionary (a floorGrid)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem third_U3_A_real_table_gain_nine_term_cert :
    (1129555795042372636720635448699182369/(10^45) : ℝ) <
      ∫ t in (2698/15625 : ℝ)..(22001/125000 : ℝ),
        branchTableGain mainResidual t := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (1/2) (-1/2) (2698/15625) (22001/125000) (197:Fin 200)
    (1129555795042372636720635448699182369/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A]
    ring
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A, a, floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A, a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A, a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (197:Fin 200) - H248Numerators (197:Fin 200)) =
          (7365098415740023 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (197:Fin 200) - H248Numerators (197:Fin 200)) =
          (7365098415740023 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]
end ImbalancedChen.Part5UpperTables.OriginalU34

