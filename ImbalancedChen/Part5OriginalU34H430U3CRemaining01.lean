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

theorem U3C_cell170_nine_term_gt :
    (845036665400756765444919222741786647/(10^45) : ℝ) <
    (∫ t in (521997/2500000 : ℝ)..(104733/500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (521997/2500000) (104733/500000) (170:Fin 200)
    (845036665400756765444919222741786647/(10^45))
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
        (H430Numerators (170:Fin 200) - H248Numerators (170:Fin 200)) =
          (29443168855503345 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (170:Fin 200) - H248Numerators (170:Fin 200)) =
          (29443168855503345 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell169_nine_term_gt :
    (891424763681697835164570723082204227/(10^45) : ℝ) <
    (∫ t in (104733/500000 : ℝ)..(525333/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (104733/500000) (525333/2500000) (169:Fin 200)
    (891424763681697835164570723082204227/(10^45))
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
        (H430Numerators (169:Fin 200) - H248Numerators (169:Fin 200)) =
          (31017225869273305 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (169:Fin 200) - H248Numerators (169:Fin 200)) =
          (31017225869273305 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell168_nine_term_gt :
    (939321677048420475429783521332388590/(10^45) : ℝ) <
    (∫ t in (525333/2500000 : ℝ)..(527001/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (525333/2500000) (527001/2500000) (168:Fin 200)
    (939321677048420475429783521332388590/(10^45))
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
        (H430Numerators (168:Fin 200) - H248Numerators (168:Fin 200)) =
          (32638369732700322 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (168:Fin 200) - H248Numerators (168:Fin 200)) =
          (32638369732700322 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell167_nine_term_gt :
    (988852117770403994276823747735474543/(10^45) : ℝ) <
    (∫ t in (527001/2500000 : ℝ)..(528669/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (527001/2500000) (528669/2500000) (167:Fin 200)
    (988852117770403994276823747735474543/(10^45))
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
        (H430Numerators (167:Fin 200) - H248Numerators (167:Fin 200)) =
          (34310563814187172 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (167:Fin 200) - H248Numerators (167:Fin 200)) =
          (34310563814187172 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell166_nine_term_gt :
    (1040055138627298427461513762737016133/(10^45) : ℝ) <
    (∫ t in (528669/2500000 : ℝ)..(530337/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (528669/2500000) (530337/2500000) (166:Fin 200)
    (1040055138627298427461513762737016133/(10^45))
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
        (H430Numerators (166:Fin 200) - H248Numerators (166:Fin 200)) =
          (36034769376845100 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (166:Fin 200) - H248Numerators (166:Fin 200)) =
          (36034769376845100 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell165_nine_term_gt :
    (1093073654201811095595349056000612248/(10^45) : ℝ) <
    (∫ t in (530337/2500000 : ℝ)..(106401/500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (530337/2500000) (106401/500000) (165:Fin 200)
    (1093073654201811095595349056000612248/(10^45))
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
        (H430Numerators (165:Fin 200) - H248Numerators (165:Fin 200)) =
          (37815522933248324 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (165:Fin 200) - H248Numerators (165:Fin 200)) =
          (37815522933248324 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell164_nine_term_gt :
    (1147951741269163470100103131786115206/(10^45) : ℝ) <
    (∫ t in (106401/500000 : ℝ)..(533673/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (106401/500000) (533673/2500000) (164:Fin 200)
    (1147951741269163470100103131786115206/(10^45))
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
        (H430Numerators (164:Fin 200) - H248Numerators (164:Fin 200)) =
          (39653906748822967 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (164:Fin 200) - H248Numerators (164:Fin 200)) =
          (39653906748822967 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3C_cell163_nine_term_gt :
    (1204897542975119021211067238001260677/(10^45) : ℝ) <
    (∫ t in (533673/2500000 : ℝ)..(535341/2500000 : ℝ), branchTableGain mainResidual t) := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (57/64) (-5/2) (533673/2500000) (535341/2500000) (163:Fin 200)
    (1204897542975119021211067238001260677/(10^45))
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
        (H430Numerators (163:Fin 200) - H248Numerators (163:Fin 200)) =
          (41556641301104270 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (163:Fin 200) - H248Numerators (163:Fin 200)) =
          (41556641301104270 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

end ImbalancedChen.Part5UpperTables.OriginalU34
