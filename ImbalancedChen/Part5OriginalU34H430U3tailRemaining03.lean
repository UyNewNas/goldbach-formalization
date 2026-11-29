import ImbalancedChen.Part5OriginalU34H430BranchAlgebra
import Mathlib.Tactic

/-! High precision 9-term certificate for one original U3tail
H248->H430 strict table cell; the original table + same physical
branchWeight are preserved. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
open Set
open Part5OriginalUpsilon5CausalDictionary (a floorGrid)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem U3tail_cell60_nine_term_gt :
    (105654955759983307126266683636810281498/(10^45) : ℝ) <
    (∫ t in (78713/250000 : ℝ)..(7913/25000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (78713/250000) (7913/25000) (60:Fin 200)
    (105654955759983307126266683636810281498/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact tailResidual_eq_affine t
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (60:Fin 200) - H248Numerators (60:Fin 200)) =
          (1113896631841686352 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (60:Fin 200) - H248Numerators (60:Fin 200)) =
          (1113896631841686352 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell59_nine_term_gt :
    (113027299528011866703977458649047901151/(10^45) : ℝ) <
    (∫ t in (7913/25000 : ℝ)..(79547/250000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (7913/25000) (79547/250000) (59:Fin 200)
    (113027299528011866703977458649047901151/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact tailResidual_eq_affine t
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (59:Fin 200) - H248Numerators (59:Fin 200)) =
          (1187076829345740014 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (59:Fin 200) - H248Numerators (59:Fin 200)) =
          (1187076829345740014 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell58_nine_term_gt :
    (113472628315058271679632698744733317320/(10^45) : ℝ) <
    (∫ t in (79547/250000 : ℝ)..(19991/62500 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (79547/250000) (19991/62500) (58:Fin 200)
    (113472628315058271679632698744733317320/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact tailResidual_eq_affine t
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (58:Fin 200) - H248Numerators (58:Fin 200)) =
          (1187076829345740014 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (58:Fin 200) - H248Numerators (58:Fin 200)) =
          (1187076829345740014 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell57_nine_term_gt :
    (116511990810178473852913003932963548093/(10^45) : ℝ) <
    (∫ t in (19991/62500 : ℝ)..(80381/250000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (19991/62500) (80381/250000) (57:Fin 200)
    (116511990810178473852913003932963548093/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact tailResidual_eq_affine t
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (57:Fin 200) - H248Numerators (57:Fin 200)) =
          (1213952816050636859 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (57:Fin 200) - H248Numerators (57:Fin 200)) =
          (1213952816050636859 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell56_nine_term_gt :
    (126128290382281925321405756363461220141/(10^45) : ℝ) <
    (∫ t in (80381/250000 : ℝ)..(40399/125000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (80381/250000) (40399/125000) (56:Fin 200)
    (126128290382281925321405756363461220141/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact tailResidual_eq_affine t
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (56:Fin 200) - H248Numerators (56:Fin 200)) =
          (1308693151762700404 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (56:Fin 200) - H248Numerators (56:Fin 200)) =
          (1308693151762700404 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell55_nine_term_gt :
    (125822914691125149309043944438759136075/(10^45) : ℝ) <
    (∫ t in (40399/125000 : ℝ)..(16243/50000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (40399/125000) (16243/50000) (55:Fin 200)
    (125822914691125149309043944438759136075/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact tailResidual_eq_affine t
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (55:Fin 200) - H248Numerators (55:Fin 200)) =
          (1299957870213018043 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (55:Fin 200) - H248Numerators (55:Fin 200)) =
          (1299957870213018043 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell54_nine_term_gt :
    (133927879154472528529606513779403619268/(10^45) : ℝ) <
    (∫ t in (16243/50000 : ℝ)..(5102/15625 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (16243/50000) (5102/15625) (54:Fin 200)
    (133927879154472528529606513779403619268/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact tailResidual_eq_affine t
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (54:Fin 200) - H248Numerators (54:Fin 200)) =
          (1377635139996819393 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (54:Fin 200) - H248Numerators (54:Fin 200)) =
          (1377635139996819393 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell53_nine_term_gt :
    (134532889941657934406270604998847816053/(10^45) : ℝ) <
    (∫ t in (5102/15625 : ℝ)..(82049/250000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (5102/15625) (82049/250000) (53:Fin 200)
    (134532889941657934406270604998847816053/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    exact tailResidual_eq_affine t
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a,floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    rw [tailResidual_eq_affine t]
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (53:Fin 200) - H248Numerators (53:Fin 200)) =
          (1377635139996819393 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (53:Fin 200) - H248Numerators (53:Fin 200)) =
          (1377635139996819393 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

end ImbalancedChen.Part5UpperTables.OriginalU34
