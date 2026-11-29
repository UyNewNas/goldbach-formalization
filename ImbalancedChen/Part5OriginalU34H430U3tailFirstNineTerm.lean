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

theorem U3tail_first_cell_n9_gain_gt :
    (8365677504285247711599709419934855421/(10^45) : ℝ) <
    (∫ t in (57/224 : ℝ)..(63701/250000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (57/224) (63701/250000) (97:Fin 200)
    (8365677504285247711599709419934855421/(10^45))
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
        (H430Numerators (97:Fin 200) - H248Numerators (97:Fin 200)) =
          (465005049925748385 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (97:Fin 200) - H248Numerators (97:Fin 200)) =
          (465005049925748385 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

end ImbalancedChen.Part5UpperTables.OriginalU34
