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

theorem U3C_cell106_nine_term_gt :
    (12461713443962508411425090960190091737/(10^45) : ℝ) <
    (∫ t in (628749/2500000 : ℝ)..(630417/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (628749/2500000) (630417/2500000) (106:Fin 200)
    (12461713443962508411425090960190091737/(10^45))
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
        (H430Numerators (106:Fin 200) - H248Numerators (106:Fin 200)) =
          (371093748150164541 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (106:Fin 200) - H248Numerators (106:Fin 200)) =
          (371093748150164541 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell105_nine_term_gt :
    (12922409722854586049331762839312696202/(10^45) : ℝ) <
    (∫ t in (630417/2500000 : ℝ)..(126417/500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (630417/2500000) (126417/500000) (105:Fin 200)
    (12922409722854586049331762839312696202/(10^45))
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
        (H430Numerators (105:Fin 200) - H248Numerators (105:Fin 200)) =
          (383366806081699742 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (105:Fin 200) - H248Numerators (105:Fin 200)) =
          (383366806081699742 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell104_nine_term_gt :
    (13399270996088210759477559786858958266/(10^45) : ℝ) <
    (∫ t in (126417/500000 : ℝ)..(633753/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (126417/500000) (633753/2500000) (104:Fin 200)
    (13399270996088210759477559786858958266/(10^45))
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
        (H430Numerators (104:Fin 200) - H248Numerators (104:Fin 200)) =
          (396001015176109307 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (104:Fin 200) - H248Numerators (104:Fin 200)) =
          (396001015176109307 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell103_nine_term_gt :
    (13892918290952116806414813928138415205/(10^45) : ℝ) <
    (∫ t in (633753/2500000 : ℝ)..(635421/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (633753/2500000) (635421/2500000) (103:Fin 200)
    (13892918290952116806414813928138415205/(10^45))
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
        (H430Numerators (103:Fin 200) - H248Numerators (103:Fin 200)) =
          (409007741109587420 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (103:Fin 200) - H248Numerators (103:Fin 200)) =
          (409007741109587420 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell102_nine_term_gt :
    (6380803992282678099156958924680899295/(10^45) : ℝ) <
    (∫ t in (635421/2500000 : ℝ)..(57/224 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (635421/2500000) (57/224) (102:Fin 200)
    (6380803992282678099156958924680899295/(10^45))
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
        (H430Numerators (102:Fin 200) - H248Numerators (102:Fin 200)) =
          (422398844031855213 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (102:Fin 200) - H248Numerators (102:Fin 200)) =
          (422398844031855213 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

end ImbalancedChen.Part5UpperTables.OriginalU34
