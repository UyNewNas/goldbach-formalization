import ImbalancedChen.Part5OriginalU34H430AffineCellBridge

/-! A subset of six additional fully checked U3-A H248->H430 original
table-gain cell certificates. Each keeps the original endpoints and
a kernel-checked one-term logarithmic lower bound. -/

namespace ImbalancedChen.Part5UpperTables.OriginalU34
open Set
open Part5OriginalUpsilon5CausalDictionary (a floorGrid)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem U3_A_cell196_real_table_gain_gt :
    (1/1000000000 : ℝ) <
      ∫ t in (22001/125000 : ℝ)..(22418/125000 : ℝ),
        branchTableGain mainResidual t := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (1/2) (-1/2) (22001/125000) (22418/125000) (196:Fin 200)
    (1/1000000000)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 1 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A]
    ring
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A, a, floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A, a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A, a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (196:Fin 200) - H248Numerators (196:Fin 200)) =
          (7764886207385505 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (196:Fin 200) - H248Numerators (196:Fin 200)) =
          (7764886207385505 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_one]

theorem U3_A_cell195_real_table_gain_gt :
    (1/1000000000 : ℝ) <
      ∫ t in (22418/125000 : ℝ)..(22835/125000 : ℝ),
        branchTableGain mainResidual t := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (1/2) (-1/2) (22418/125000) (22835/125000) (195:Fin 200)
    (1/1000000000)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 1 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A]
    ring
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A, a, floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A, a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A, a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (195:Fin 200) - H248Numerators (195:Fin 200)) =
          (8182752307400349 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (195:Fin 200) - H248Numerators (195:Fin 200)) =
          (8182752307400349 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_one]

theorem U3_A_cell194_real_table_gain_gt :
    (1/1000000000 : ℝ) <
      ∫ t in (22835/125000 : ℝ)..(23252/125000 : ℝ),
        branchTableGain mainResidual t := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (1/2) (-1/2) (22835/125000) (23252/125000) (194:Fin 200)
    (1/1000000000)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 1 ?_
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A]
    ring
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A, a, floorGrid]
    constructor
    · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A, a]
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.2]
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
      nlinarith only [ht.1]
  · intro t ht
    have hmu : t ≤ VariableEnvelope.mu := by
      dsimp [VariableEnvelope.mu]
      linarith only [ht.2]
    unfold mainResidual
    rw [VariableEnvelope.v_eq_A hmu]
    dsimp [VariableEnvelope.A, a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 417/5000)).mpr
    nlinarith only [ht.2]
  · have hgap :
        (H430Numerators (194:Fin 200) - H248Numerators (194:Fin 200)) =
          (8618991735685531 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (194:Fin 200) - H248Numerators (194:Fin 200)) =
          (8618991735685531 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_one]

end ImbalancedChen.Part5UpperTables.OriginalU34
