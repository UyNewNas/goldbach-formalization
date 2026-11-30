import ImbalancedChen.Part5OriginalU34H430BranchAlgebra
import Mathlib.Tactic

/-! High precision 9-term certificate for one original U3C
H248->H430 strict table cell; the original table + same physical
branchWeight are preserved. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
open Set
open Part5OriginalUpsilon5CausalDictionary (a floorGrid)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem U3C_cell130_nine_term_gt :
    (5034815973677806509937947653386568631/(10^45) : ℝ) <
    (∫ t in (588717/2500000 : ℝ)..(118077/500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (588717/2500000) (118077/500000) (130:Fin 200)
    (5034815973677806509937947653386568631/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (130:Fin 200) - H248Numerators (130:Fin 200)) =
          (161927651254782741 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (130:Fin 200) - H248Numerators (130:Fin 200)) =
          (161927651254782741 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell129_nine_term_gt :
    (5238349002512966591703206735920427573/(10^45) : ℝ) <
    (∫ t in (118077/500000 : ℝ)..(592053/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (118077/500000) (592053/2500000) (129:Fin 200)
    (5238349002512966591703206735920427573/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (129:Fin 200) - H248Numerators (129:Fin 200)) =
          (168014237166226123 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (129:Fin 200) - H248Numerators (129:Fin 200)) =
          (168014237166226123 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell128_nine_term_gt :
    (5449015504250814890510782886782501975/(10^45) : ℝ) <
    (∫ t in (592053/2500000 : ℝ)..(593721/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (592053/2500000) (593721/2500000) (128:Fin 200)
    (5449015504250814890510782886782501975/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (128:Fin 200) - H248Numerators (128:Fin 200)) =
          (174287805566321783 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (128:Fin 200) - H248Numerators (128:Fin 200)) =
          (174287805566321783 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell127_nine_term_gt :
    (5667041849941423577657839034587424905/(10^45) : ℝ) <
    (∫ t in (593721/2500000 : ℝ)..(595389/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (593721/2500000) (595389/2500000) (127:Fin 200)
    (5667041849941423577657839034587424905/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (127:Fin 200) - H248Numerators (127:Fin 200)) =
          (180753041242222435 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (127:Fin 200) - H248Numerators (127:Fin 200)) =
          (180753041242222435 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell126_nine_term_gt :
    (5892663248784378535763175474072769252/(10^45) : ℝ) <
    (∫ t in (595389/2500000 : ℝ)..(597057/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (595389/2500000) (597057/2500000) (126:Fin 200)
    (5892663248784378535763175474072769252/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (126:Fin 200) - H248Numerators (126:Fin 200)) =
          (187414784780072774 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (126:Fin 200) - H248Numerators (126:Fin 200)) =
          (187414784780072774 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell125_nine_term_gt :
    (6126124159323716338617706006210237734/(10^45) : ℝ) <
    (∫ t in (597057/2500000 : ℝ)..(23949/100000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (597057/2500000) (23949/100000) (125:Fin 200)
    (6126124159323716338617706006210237734/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (125:Fin 200) - H248Numerators (125:Fin 200)) =
          (194278039269472928 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (125:Fin 200) - H248Numerators (125:Fin 200)) =
          (194278039269472928 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell124_nine_term_gt :
    (6367678723516798107061101620999173240/(10^45) : ℝ) <
    (∫ t in (23949/100000 : ℝ)..(600393/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (23949/100000) (600393/2500000) (124:Fin 200)
    (6367678723516798107061101620999173240/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (124:Fin 200) - H248Numerators (124:Fin 200)) =
          (201347977368768052 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (124:Fin 200) - H248Numerators (124:Fin 200)) =
          (201347977368768052 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell123_nine_term_gt :
    (6617591225179408843903286145192787127/(10^45) : ℝ) <
    (∫ t in (600393/2500000 : ℝ)..(602061/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (600393/2500000) (602061/2500000) (123:Fin 200)
    (6617591225179408843903286145192787127/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [mainResidual_eq_C_branch t (by dsimp [VariableEnvelope.mu]; linarith only [ht.1])]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (123:Fin 200) - H248Numerators (123:Fin 200)) =
          (208629948754810043 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (123:Fin 200) - H248Numerators (123:Fin 200)) =
          (208629948754810043 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

end ImbalancedChen.Part5UpperTables.OriginalU34
