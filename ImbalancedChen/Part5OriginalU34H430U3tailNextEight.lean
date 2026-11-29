import ImbalancedChen.Part5OriginalU34H430BranchAlgebra
import Mathlib.Tactic

/-! High precision 9-term certificate for eight original U3tail
H248->H430 strict table cell; the original table + same physical
branchWeight are preserved. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
open Set
open Part5OriginalUpsilon5CausalDictionary (a floorGrid)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem U3tail_cell92_nine_term_gt :
    (43738105053324653939499097620815698270/(10^45) : ℝ) <
    (∫ t in (65369/250000 : ℝ)..(32893/125000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (65369/250000) (32893/125000) (92:Fin 200)
    (43738105053324653939499097620815698270/(10^45))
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
        (H430Numerators (92:Fin 200) - H248Numerators (92:Fin 200)) =
          (494114622437201354 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (92:Fin 200) - H248Numerators (92:Fin 200)) =
          (494114622437201354 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell91_nine_term_gt :
    (43768887380659961843504267968440883556/(10^45) : ℝ) <
    (∫ t in (32893/125000 : ℝ)..(66203/250000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (32893/125000) (66203/250000) (91:Fin 200)
    (43768887380659961843504267968440883556/(10^45))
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
        (H430Numerators (91:Fin 200) - H248Numerators (91:Fin 200)) =
          (494114622437201354 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (91:Fin 200) - H248Numerators (91:Fin 200)) =
          (494114622437201354 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell90_nine_term_gt :
    (43803628014160998375034547867494568305/(10^45) : ℝ) <
    (∫ t in (66203/250000 : ℝ)..(3331/12500 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (66203/250000) (3331/12500) (90:Fin 200)
    (43803628014160998375034547867494568305/(10^45))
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
        (H430Numerators (90:Fin 200) - H248Numerators (90:Fin 200)) =
          (494114622437201354 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (90:Fin 200) - H248Numerators (90:Fin 200)) =
          (494114622437201354 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell89_nine_term_gt :
    (55350389824550492632630229353060414434/(10^45) : ℝ) <
    (∫ t in (3331/12500 : ℝ)..(67037/250000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (3331/12500) (67037/250000) (89:Fin 200)
    (55350389824550492632630229353060414434/(10^45))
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
        (H430Numerators (89:Fin 200) - H248Numerators (89:Fin 200)) =
          (623813268334048262 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (89:Fin 200) - H248Numerators (89:Fin 200)) =
          (623813268334048262 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell88_nine_term_gt :
    (55404317863681881684098946974781174816/(10^45) : ℝ) <
    (∫ t in (67037/250000 : ℝ)..(33727/125000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (67037/250000) (33727/125000) (88:Fin 200)
    (55404317863681881684098946974781174816/(10^45))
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
        (H430Numerators (88:Fin 200) - H248Numerators (88:Fin 200)) =
          (623813268334048262 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (88:Fin 200) - H248Numerators (88:Fin 200)) =
          (623813268334048262 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell87_nine_term_gt :
    (55463322625936725375277928513548586445/(10^45) : ℝ) <
    (∫ t in (33727/125000 : ℝ)..(67871/250000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (33727/125000) (67871/250000) (87:Fin 200)
    (55463322625936725375277928513548586445/(10^45))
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
        (H430Numerators (87:Fin 200) - H248Numerators (87:Fin 200)) =
          (623813268334048262 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (87:Fin 200) - H248Numerators (87:Fin 200)) =
          (623813268334048262 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell86_nine_term_gt :
    (55527436237150032896946283579144317745/(10^45) : ℝ) <
    (∫ t in (67871/250000 : ℝ)..(4268/15625 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (67871/250000) (4268/15625) (86:Fin 200)
    (55527436237150032896946283579144317745/(10^45))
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
        (H430Numerators (86:Fin 200) - H248Numerators (86:Fin 200)) =
          (623813268334048262 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (86:Fin 200) - H248Numerators (86:Fin 200)) =
          (623813268334048262 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3tail_cell85_nine_term_gt :
    (55596693720648915483757721131086800879/(10^45) : ℝ) <
    (∫ t in (4268/15625 : ℝ)..(13741/50000 : ℝ), branchTableGain tailResidual t) := by
  refine affine_open_cell_gain_gt_of_series tailResidual
    (1/2) (-1) (4268/15625) (13741/50000) (85:Fin 200)
    (55596693720648915483757721131086800879/(10^45))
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
        (H430Numerators (85:Fin 200) - H248Numerators (85:Fin 200)) =
          (623813268334048262 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (85:Fin 200) - H248Numerators (85:Fin 200)) =
          (623813268334048262 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

end ImbalancedChen.Part5UpperTables.OriginalU34
