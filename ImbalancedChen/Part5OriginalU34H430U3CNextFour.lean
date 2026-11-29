import ImbalancedChen.Part5OriginalU34H430BranchAlgebra
import Mathlib.Tactic

/-! High precision 9-term certificate for four original U3C
H248->H430 strict table cell; the original table + same physical
branchWeight are preserved. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
open Set
open Part5OriginalUpsilon5CausalDictionary (a floorGrid)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem U3C_cell190_nine_term_gt :
    (296816206977192567312283569653318368/(10^45) : ℝ) <
    (∫ t in (488637/2500000 : ℝ)..(98061/500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (488637/2500000) (98061/500000) (190:Fin 200)
    (296816206977192567312283569653318368/(10^45))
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
        (H430Numerators (190:Fin 200) - H248Numerators (190:Fin 200)) =
          (10560118368061540 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (190:Fin 200) - H248Numerators (190:Fin 200)) =
          (10560118368061540 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell189_nine_term_gt :
    (312149105426488676321084308054740744/(10^45) : ℝ) <
    (∫ t in (98061/500000 : ℝ)..(491973/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (98061/500000) (491973/2500000) (189:Fin 200)
    (312149105426488676321084308054740744/(10^45))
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
        (H430Numerators (189:Fin 200) - H248Numerators (189:Fin 200)) =
          (11097142442119838 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (189:Fin 200) - H248Numerators (189:Fin 200)) =
          (11097142442119838 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell188_nine_term_gt :
    (328117000337245513810809113484701873/(10^45) : ℝ) <
    (∫ t in (491973/2500000 : ℝ)..(493641/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (491973/2500000) (493641/2500000) (188:Fin 200)
    (328117000337245513810809113484701873/(10^45))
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
        (H430Numerators (188:Fin 200) - H248Numerators (188:Fin 200)) =
          (11655559038716915 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (188:Fin 200) - H248Numerators (188:Fin 200)) =
          (11655559038716915 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell187_nine_term_gt :
    (344871894452546328737188413559936635/(10^45) : ℝ) <
    (∫ t in (493641/2500000 : ℝ)..(495309/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (493641/2500000) (495309/2500000) (187:Fin 200)
    (344871894452546328737188413559936635/(10^45))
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
        (H430Numerators (187:Fin 200) - H248Numerators (187:Fin 200)) =
          (12240661216987993 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (187:Fin 200) - H248Numerators (187:Fin 200)) =
          (12240661216987993 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

end ImbalancedChen.Part5UpperTables.OriginalU34
