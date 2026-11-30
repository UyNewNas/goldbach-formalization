import ImbalancedChen.Part5OriginalU34H430BranchAlgebra
import Mathlib.Tactic

/-! High precision 9-term certificate for four original U3tail
H248->H430 strict table cell; the original table + same physical
branchWeight are preserved. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
open Set
open Part5OriginalUpsilon5CausalDictionary (a floorGrid)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem U3tail_cell96_nine_term_gt :
    (41082473791808874073433090363746822852/(10^45) : ℝ) <
    (∫ t in (63701/250000 : ℝ)..(32059/125000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (63701/250000) (32059/125000) (96:Fin 200)
    (41082473791808874073433090363746822852/(10^45))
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
        (H430Numerators (96:Fin 200) - H248Numerators (96:Fin 200)) =
          (465005049925748385 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (96:Fin 200) - H248Numerators (96:Fin 200)) =
          (465005049925748385 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell95_nine_term_gt :
    (41096678105522059420442846529063787407/(10^45) : ℝ) <
    (∫ t in (32059/125000 : ℝ)..(12907/50000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (32059/125000) (12907/50000) (95:Fin 200)
    (41096678105522059420442846529063787407/(10^45))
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
        (H430Numerators (95:Fin 200) - H248Numerators (95:Fin 200)) =
          (465005049925748385 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (95:Fin 200) - H248Numerators (95:Fin 200)) =
          (465005049925748385 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell94_nine_term_gt :
    (43688351135189800951054567667407019954/(10^45) : ℝ) <
    (∫ t in (12907/50000 : ℝ)..(8119/31250 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (12907/50000) (8119/31250) (94:Fin 200)
    (43688351135189800951054567667407019954/(10^45))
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
        (H430Numerators (94:Fin 200) - H248Numerators (94:Fin 200)) =
          (494114622437201354 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (94:Fin 200) - H248Numerators (94:Fin 200)) =
          (494114622437201354 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell93_nine_term_gt :
    (43711264448652636350411437171035553798/(10^45) : ℝ) <
    (∫ t in (8119/31250 : ℝ)..(65369/250000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (8119/31250) (65369/250000) (93:Fin 200)
    (43711264448652636350411437171035553798/(10^45))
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
        (H430Numerators (93:Fin 200) - H248Numerators (93:Fin 200)) =
          (494114622437201354 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (93:Fin 200) - H248Numerators (93:Fin 200)) =
          (494114622437201354 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

end ImbalancedChen.Part5UpperTables.OriginalU34
