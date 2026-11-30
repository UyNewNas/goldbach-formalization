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

theorem U3C_cell114_nine_term_gt :
    (9292212478382713769770211225321577743/(10^45) : ℝ) <
    (∫ t in (123081/500000 : ℝ)..(617073/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (123081/500000) (617073/2500000) (114:Fin 200)
    (9292212478382713769770211225321577743/(10^45))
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
        (H430Numerators (114:Fin 200) - H248Numerators (114:Fin 200)) =
          (284690430429755280 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (114:Fin 200) - H248Numerators (114:Fin 200)) =
          (284690430429755280 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell113_nine_term_gt :
    (9642856750222527208634469538788673466/(10^45) : ℝ) <
    (∫ t in (617073/2500000 : ℝ)..(618741/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (617073/2500000) (618741/2500000) (113:Fin 200)
    (9642856750222527208634469538788673466/(10^45))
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
        (H430Numerators (113:Fin 200) - H248Numerators (113:Fin 200)) =
          (294432149172910903 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (113:Fin 200) - H248Numerators (113:Fin 200)) =
          (294432149172910903 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell112_nine_term_gt :
    (10005596530381800337494778654996629243/(10^45) : ℝ) <
    (∫ t in (618741/2500000 : ℝ)..(620409/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (618741/2500000) (620409/2500000) (112:Fin 200)
    (10005596530381800337494778654996629243/(10^45))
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
        (H430Numerators (112:Fin 200) - H248Numerators (112:Fin 200)) =
          (304459034366031240 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (112:Fin 200) - H248Numerators (112:Fin 200)) =
          (304459034366031240 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell111_nine_term_gt :
    (10380865088795922930030369616696552873/(10^45) : ℝ) <
    (∫ t in (620409/2500000 : ℝ)..(622077/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (620409/2500000) (622077/2500000) (111:Fin 200)
    (10380865088795922930030369616696552873/(10^45))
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
        (H430Numerators (111:Fin 200) - H248Numerators (111:Fin 200)) =
          (314779322882312947 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (111:Fin 200) - H248Numerators (111:Fin 200)) =
          (314779322882312947 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell110_nine_term_gt :
    (10769114964477935845983332376957019644/(10^45) : ℝ) <
    (∫ t in (622077/2500000 : ℝ)..(124749/500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (622077/2500000) (124749/500000) (110:Fin 200)
    (10769114964477935845983332376957019644/(10^45))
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
        (H430Numerators (110:Fin 200) - H248Numerators (110:Fin 200)) =
          (325401575483876966 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (110:Fin 200) - H248Numerators (110:Fin 200)) =
          (325401575483876966 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell109_nine_term_gt :
    (11170819012366250502168888646414616004/(10^45) : ℝ) <
    (∫ t in (124749/500000 : ℝ)..(625413/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (124749/500000) (625413/2500000) (109:Fin 200)
    (11170819012366250502168888646414616004/(10^45))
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
        (H430Numerators (109:Fin 200) - H248Numerators (109:Fin 200)) =
          (336334693580620486 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (109:Fin 200) - H248Numerators (109:Fin 200)) =
          (336334693580620486 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell108_nine_term_gt :
    (11586471519386542889649527203866857195/(10^45) : ℝ) <
    (∫ t in (625413/2500000 : ℝ)..(627081/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (625413/2500000) (627081/2500000) (108:Fin 200)
    (11586471519386542889649527203866857195/(10^45))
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
        (H430Numerators (108:Fin 200) - H248Numerators (108:Fin 200)) =
          (347587937090242360 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (108:Fin 200) - H248Numerators (108:Fin 200)) =
          (347587937090242360 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell107_nine_term_gt :
    (12016589395241004854366691281324869359/(10^45) : ℝ) <
    (∫ t in (627081/2500000 : ℝ)..(628749/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (627081/2500000) (628749/2500000) (107:Fin 200)
    (12016589395241004854366691281324869359/(10^45))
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
        (H430Numerators (107:Fin 200) - H248Numerators (107:Fin 200)) =
          (359170943488829764 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (107:Fin 200) - H248Numerators (107:Fin 200)) =
          (359170943488829764 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

end ImbalancedChen.Part5UpperTables.OriginalU34
