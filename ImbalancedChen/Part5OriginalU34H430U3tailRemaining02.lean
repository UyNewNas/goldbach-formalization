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

theorem U3tail_cell68_nine_term_gt :
    (77039795075361814053679686186122486145/(10^45) : ℝ) <
    (∫ t in (75377/250000 : ℝ)..(37897/125000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (75377/250000) (37897/125000) (68:Fin 200)
    (77039795075361814053679686186122486145/(10^45))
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
        (H430Numerators (68:Fin 200) - H248Numerators (68:Fin 200)) =
          (834198911322069145 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (68:Fin 200) - H248Numerators (68:Fin 200)) =
          (834198911322069145 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell67_nine_term_gt :
    (83705618992678768228161766942909425620/(10^45) : ℝ) <
    (∫ t in (37897/125000 : ℝ)..(76211/250000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (37897/125000) (76211/250000) (67:Fin 200)
    (83705618992678768228161766942909425620/(10^45))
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
        (H430Numerators (67:Fin 200) - H248Numerators (67:Fin 200)) =
          (903686905090482103 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (67:Fin 200) - H248Numerators (67:Fin 200)) =
          (903686905090482103 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell66_nine_term_gt :
    (83963448597685667936259008885396962273/(10^45) : ℝ) <
    (∫ t in (76211/250000 : ℝ)..(19157/62500 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (76211/250000) (19157/62500) (66:Fin 200)
    (83963448597685667936259008885396962273/(10^45))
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
        (H430Numerators (66:Fin 200) - H248Numerators (66:Fin 200)) =
          (903686905090482103 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (66:Fin 200) - H248Numerators (66:Fin 200)) =
          (903686905090482103 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell65_nine_term_gt :
    (94168297894124905165558337580054970745/(10^45) : ℝ) <
    (∫ t in (19157/62500 : ℝ)..(15409/50000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (19157/62500) (15409/50000) (65:Fin 200)
    (94168297894124905165558337580054970745/(10^45))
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
        (H430Numerators (65:Fin 200) - H248Numerators (65:Fin 200)) =
          (1010303490694233093 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (65:Fin 200) - H248Numerators (65:Fin 200)) =
          (1010303490694233093 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell64_nine_term_gt :
    (91149061551924181866794394819853523355/(10^45) : ℝ) <
    (∫ t in (15409/50000 : ℝ)..(38731/125000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (15409/50000) (38731/125000) (64:Fin 200)
    (91149061551924181866794394819853523355/(10^45))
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
        (H430Numerators (64:Fin 200) - H248Numerators (64:Fin 200)) =
          (974705455751228173 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (64:Fin 200) - H248Numerators (64:Fin 200)) =
          (974705455751228173 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell63_nine_term_gt :
    (94934293031688680591153451771173887134/(10^45) : ℝ) <
    (∫ t in (38731/125000 : ℝ)..(77879/250000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (38731/125000) (77879/250000) (63:Fin 200)
    (94934293031688680591153451771173887134/(10^45))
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
        (H430Numerators (63:Fin 200) - H248Numerators (63:Fin 200)) =
          (1011748561273531638 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (63:Fin 200) - H248Numerators (63:Fin 200)) =
          (1011748561273531638 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell62_nine_term_gt :
    (95266689688811106965073077921662899246/(10^45) : ℝ) <
    (∫ t in (77879/250000 : ℝ)..(9787/31250 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (77879/250000) (9787/31250) (62:Fin 200)
    (95266689688811106965073077921662899246/(10^45))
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
        (H430Numerators (62:Fin 200) - H248Numerators (62:Fin 200)) =
          (1011748561273531638 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (62:Fin 200) - H248Numerators (62:Fin 200)) =
          (1011748561273531638 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell61_nine_term_gt :
    (105263553393018478726828473309489859624/(10^45) : ℝ) <
    (∫ t in (9787/31250 : ℝ)..(78713/250000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (9787/31250) (78713/250000) (61:Fin 200)
    (105263553393018478726828473309489859624/(10^45))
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
        (H430Numerators (61:Fin 200) - H248Numerators (61:Fin 200)) =
          (1113896631841686352 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (61:Fin 200) - H248Numerators (61:Fin 200)) =
          (1113896631841686352 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

end ImbalancedChen.Part5UpperTables.OriginalU34
