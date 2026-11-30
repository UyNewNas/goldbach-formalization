import ImbalancedChen.Part5OriginalU34H430OpenCell
import ImbalancedChen.Part5OriginalU34H430FirstCell
import Mathlib.Tactic

/-! Bridge from the exact U3 A-branch original first open cell to the
**actual** historical H248/H430 table coefficient, not merely an abstract
constant-weight integral. Both endpoints are knots and are excluded. -/

namespace ImbalancedChen.Part5UpperTables.OriginalU34

open Set MeasureTheory
open ImbalancedChen.Part5UpperTables
open Part5OriginalUpsilon5CausalDictionary (a floorGrid floorValue)

private theorem first_cell_mainResidual (t : ℝ)
    (ht : t ∈ Ioo (83 / 500 : ℝ) (21167 / 125000 : ℝ)) :
    mainResidual t = (1 - t) / 2 := by
  have hmu : t ≤ VariableEnvelope.mu := by
    dsimp [VariableEnvelope.mu]
    linarith only [ht.2]
  unfold mainResidual
  rw [VariableEnvelope.v_eq_A hmu]
  dsimp [VariableEnvelope.A]
  ring

private theorem first_cell_root_range (t : ℝ)
    (ht : t ∈ Ioo (83 / 500 : ℝ) (21167 / 125000 : ℝ)) :
    mainResidual t / a ∈ Ioo (floorGrid 199) (floorGrid 200) := by
  rw [first_cell_mainResidual t ht]
  have ha : (0 : ℝ) < a := by norm_num [a]
  have h199 : floorGrid 199 = (249 / 50 : ℝ) := by norm_num [floorGrid]
  have h200 : floorGrid 200 = (5 : ℝ) := by norm_num [floorGrid]
  rw [h199, h200]
  constructor
  · apply (lt_div_iff₀ ha).mpr
    dsimp [a]
    nlinarith only [ht.2]
  · apply (div_lt_iff₀ ha).mpr
    dsimp [a]
    nlinarith only [ht.1]

private theorem first_cell_upperRoot (nums : Fin 200 → ℤ) (t : ℝ)
    (ht : t ∈ Ioo (83 / 500 : ℝ) (21167 / 125000 : ℝ)) :
    upperRoot nums (mainResidual t / a) = floorValue nums (199 : Fin 200) := by
  have hc := first_cell_root_range t ht
  have htwo : (2 : ℝ) ≤ mainResidual t / a := by
    have hm : floorGrid 199 = (249 / 50 : ℝ) := by norm_num [floorGrid]
    rw [hm] at hc
    linarith only [hc.1]
  have hi : mainResidual t / a ∈ Icc (1 : ℝ) 5 := by
    have hm : floorGrid 200 = (5 : ℝ) := by norm_num [floorGrid]
    rw [hm] at hc
    constructor
    · linarith only [htwo]
    · exact hc.2.le
  unfold upperRoot
  rw [max_eq_right htwo]
  exact upperFloor_eq_floorValue_on_open_cell nums (199 : Fin 200) hi hc

/-- The actual physical U3-H430 table coefficient, on the open interval
whose root-argument lies in the last H table cell. -/
theorem first_U3_A_real_table_gain_eq (t : ℝ)
    (ht : t ∈ Ioo (83 / 500 : ℝ) (21167 / 125000 : ℝ)) :
    branchTableGain mainResidual t =
      ((6618607124443893 : ℝ) / (2 ^ 80 : ℝ)) *
        (4 / (((1 / 2 : ℝ) + (-1 / 2 : ℝ) * t) * t)) := by
  have hnew := first_cell_upperRoot H430Numerators t ht
  have hold := first_cell_upperRoot H248Numerators t ht
  have hgap : floorValue H430Numerators (199 : Fin 200) -
      floorValue H248Numerators (199 : Fin 200) =
      (6618607124443893 : ℝ) / (2 ^ 80 : ℝ) := by
    simp only [floorValue, ← sub_div, ← Int.cast_sub, H430_minus_H248_cell199]
    norm_num
  have hr := first_cell_mainResidual t ht
  unfold branchTableGain branchWeight
  rw [hnew, hold, hgap, hr]
  ring


theorem first_U3_A_real_table_gain_integral :
    (∫ t in (83 / 500 : ℝ)..(21167 / 125000 : ℝ),
       branchTableGain mainResidual t) =
      ((6618607124443893 : ℝ) / (2 ^ 80 : ℝ)) *
        (∫ t in (83 / 500 : ℝ)..(21167 / 125000 : ℝ),
         4 / (((1 / 2 : ℝ) + (-1 / 2 : ℝ) * t) * t)) := by
  have hlu : (83 / 500 : ℝ) ≤ 21167 / 125000 := by norm_num
  calc
    _ = ∫ t in Ioo (83 / 500 : ℝ) (21167 / 125000 : ℝ),
        branchTableGain mainResidual t := by
          rw [intervalIntegral.integral_of_le hlu, integral_Ioc_eq_integral_Ioo]
    _ = ∫ t in Ioo (83 / 500 : ℝ) (21167 / 125000 : ℝ),
        ((6618607124443893 : ℝ) / (2 ^ 80 : ℝ)) *
        (4 / (((1 / 2 : ℝ) + (-1 / 2 : ℝ) * t) * t)) := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t ht
          exact first_U3_A_real_table_gain_eq t ht
    _ = ((6618607124443893 : ℝ) / (2 ^ 80 : ℝ)) *
        (∫ t in Ioo (83 / 500 : ℝ) (21167 / 125000 : ℝ),
          4 / (((1 / 2 : ℝ) + (-1 / 2 : ℝ) * t) * t)) := by
          rw [integral_const_mul]
    _ = _ := by
          rw [intervalIntegral.integral_of_le hlu, integral_Ioc_eq_integral_Ioo]

/-- The first H430-vs-H248 *actual table integral* already saves > 10^-9
on an original U3 A-branch cell, with both knot endpoints null. This
remains a local ingredient, not the h34 count estimate. -/
theorem first_U3_A_real_table_gain_integral_gt :
    (1 / 1000000000 : ℝ) <
      (∫ t in (83 / 500 : ℝ)..(21167 / 125000 : ℝ),
        branchTableGain mainResidual t) := by
  rw [first_U3_A_real_table_gain_integral]
  exact first_U3_A_cell_weighted_gain_gt


end ImbalancedChen.Part5UpperTables.OriginalU34
