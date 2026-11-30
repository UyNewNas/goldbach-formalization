import ImbalancedChen.Part5OriginalU34H430AffineCellBridge

/-! Third original U3-A H248→H430 open-cell actual gain.
Uses the generic integral-to-series certificate, not an additional
local ad-hoc log-integral proof. No AP/Chen count statement is asserted. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
open Set
open Part5OriginalUpsilon5CausalDictionary (a floorGrid)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem U3_A_cell199_nine_term_gain_gt :
    (1047003721245007474278767582611588962/(10^45) : ℝ) <
      ∫ t in (83/500 : ℝ)..(21167/125000 : ℝ),
        branchTableGain mainResidual t := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (1/2) (-1/2) (83/500) (21167/125000) (199:Fin 200)
    (1047003721245007474278767582611588962/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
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
        (H430Numerators (199:Fin 200) - H248Numerators (199:Fin 200)) =
          (6618607124443893 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (199:Fin 200) - H248Numerators (199:Fin 200)) =
          (6618607124443893 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3_A_cell198_nine_term_gain_gt :
    (1087470391490396811269666062988794223/(10^45) : ℝ) <
      ∫ t in (21167/125000 : ℝ)..(2698/15625 : ℝ),
        branchTableGain mainResidual t := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (1/2) (-1/2) (21167/125000) (2698/15625) (198:Fin 200)
    (1087470391490396811269666062988794223/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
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
        (H430Numerators (198:Fin 200) - H248Numerators (198:Fin 200)) =
          (6983099831426656 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (198:Fin 200) - H248Numerators (198:Fin 200)) =
          (6983099831426656 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3_A_cell196_nine_term_gain_gt :
    (1173249385136403372792896622183399643/(10^45) : ℝ) <
      ∫ t in (22001/125000 : ℝ)..(11209/62500 : ℝ),
        branchTableGain mainResidual t := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (1/2) (-1/2) (22001/125000) (11209/62500) (196:Fin 200)
    (1173249385136403372792896622183399643/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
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
    norm_num [Finset.sum_range_succ]

theorem U3_A_cell195_nine_term_gain_gt :
    (1218543541656065630288165847622199759/(10^45) : ℝ) <
      ∫ t in (11209/62500 : ℝ)..(4567/25000 : ℝ),
        branchTableGain mainResidual t := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (1/2) (-1/2) (11209/62500) (4567/25000) (195:Fin 200)
    (1218543541656065630288165847622199759/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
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
    norm_num [Finset.sum_range_succ]

theorem U3_A_cell194_nine_term_gain_gt :
    (1265433371158159427107173611528116549/(10^45) : ℝ) <
      ∫ t in (4567/25000 : ℝ)..(5813/31250 : ℝ),
        branchTableGain mainResidual t := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (1/2) (-1/2) (4567/25000) (5813/31250) (194:Fin 200)
    (1265433371158159427107173611528116549/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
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
    norm_num [Finset.sum_range_succ]

theorem U3_A_cell193_nine_term_gain_gt :
    (1313916530466599283735258631505163882/(10^45) : ℝ) <
      ∫ t in (5813/31250 : ℝ)..(23669/125000 : ℝ),
        branchTableGain mainResidual t := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (1/2) (-1/2) (5813/31250) (23669/125000) (193:Fin 200)
    (1313916530466599283735258631505163882/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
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
        (H430Numerators (193:Fin 200) - H248Numerators (193:Fin 200)) =
          (9073905583456081 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (193:Fin 200) - H248Numerators (193:Fin 200)) =
          (9073905583456081 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3_A_cell192_nine_term_gain_gt :
    (1364141801505106711130997008752890941/(10^45) : ℝ) <
      ∫ t in (23669/125000 : ℝ)..(12043/62500 : ℝ),
        branchTableGain mainResidual t := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (1/2) (-1/2) (23669/125000) (12043/62500) (192:Fin 200)
    (1364141801505106711130997008752890941/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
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
        (H430Numerators (192:Fin 200) - H248Numerators (192:Fin 200)) =
          (9548842267339557 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (192:Fin 200) - H248Numerators (192:Fin 200)) =
          (9548842267339557 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

theorem U3_A_cell191_nine_term_gain_gt :
    (1115623383494692245178574724999136419/(10^45) : ℝ) <
      ∫ t in (12043/62500 : ℝ)..(25/128 : ℝ),
        branchTableGain mainResidual t := by
  refine affine_open_cell_gain_gt_of_series mainResidual
    (1/2) (-1/2) (12043/62500) (25/128) (191:Fin 200)
    (1115623383494692245178574724999136419/(10^45))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 9 ?_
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
        (H430Numerators (191:Fin 200) - H248Numerators (191:Fin 200)) =
          (10044133607303415 : ℤ) := by decide
    rw [hgap]
    norm_num
  · norm_num
  · have hgap :
        (H430Numerators (191:Fin 200) - H248Numerators (191:Fin 200)) =
          (10044133607303415 : ℤ) := by decide
    rw [hgap]
    norm_num [Finset.sum_range_succ]

end ImbalancedChen.Part5UpperTables.OriginalU34
