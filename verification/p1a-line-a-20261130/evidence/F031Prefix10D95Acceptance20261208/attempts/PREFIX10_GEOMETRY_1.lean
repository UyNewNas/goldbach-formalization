import ImbalancedChen.P4AOriginalCompactPrefix9Split
import ImbalancedChen.P2OriginalCompactPrimitive2DRow6D95

/-!
F031 only. Source row 6 is the tenth entry of the unchanged fixed DFS list.
This module identifies that one original leaf and consumes its actual bound
after the accepted nine-term prefix. All 11,298 remaining actual integrals
are retained. No new split tree or remainder domain is introduced.
-/
namespace ImbalancedChen.P4AOriginalCompactPrefix10Split

noncomputable section
open Set MeasureTheory
open OriginalThirdCompactPartitionSourceOnly
open OriginalThirdFiniteReserveSourceOnly
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DPrefix6D10
open P2OriginalCompactPrimitive2DNext3D10
open P2OriginalCompactPrimitive2DRow6D95
open P4AOriginalCompactPartitionGeometry
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P4AOriginalCompactPrefix9Split

/-- Literal original XY row 6, located at zero-based DFS position 9. -/
def row6Bounds : Bounds :=
  ⟨26707230720, 36034314240, 26707230720, 36034314240⟩

theorem fixedRows_drop9_take1 :
    (fixedRows.drop 9).take 1 = [row6Bounds] := by rfl

/-- This preserves the original DFS order, including source row 6 last. -/
theorem fixedRows_take10 :
    fixedRows.take 10 = fixedRows.take 9 ++ [row6Bounds] := by rfl

theorem fixedRows_drop9_eq_row6_append_drop10 :
    fixedRows.drop 9 = [row6Bounds] ++ fixedRows.drop 10 := by rfl

theorem fixedRows_drop10_length : (fixedRows.drop 10).length = 11298 := by
  rw [List.length_drop, fixedRows_length]

theorem row6_bounds_region : regionBounds row6Bounds = leafRegion row6 := by
  ext t
  norm_num [regionBounds, xyRegion, coord, coordinateDenominator,
    row6Bounds, leafRegion, row6]

/-- Only the original XY fields determine leafRegion; the actual z cutoff
continues to come from the unchanged compactRegion. -/
theorem row6_toRect_region :
    leafRegion (toRect row6Bounds) = leafRegion row6 :=
  (regionBounds_eq_leafRegion_toRect row6Bounds).symm.trans row6_bounds_region

theorem row6Integral_eq_fixed_dfs_slice :
    (∫ t in leafRegion row6, compactKernel t) =
      (((fixedRows.drop 9).take 1).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_drop9_take1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row6_toRect_region, add_zero]

/-- Exact splitting of the previous actual DFS remainder, before applying
the new numerical inequality. -/
theorem fixed_dfs_drop9_integrals_eq_row6_add_drop10 :
    ((fixedRows.drop 9).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum =
        (∫ t in leafRegion row6, compactKernel t) +
          ((fixedRows.drop 10).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hsplit := congrArg
    (fun rows : List Bounds =>
      (rows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    fixedRows_drop9_eq_row6_append_drop10
  simp only [List.map_append, List.sum_append] at hsplit
  have hrow := row6Integral_eq_fixed_dfs_slice
  rw [fixedRows_drop9_take1] at hrow
  exact hsplit.trans (congrArg
    (fun value : ℝ => value + ((fixedRows.drop 10).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    hrow.symm)

/-- Three actual contributions equal the fixed first ten DFS integrals.
The source IDs are 0,1,2,3,4,5,7,8,9,6 in this exact order. -/
theorem prefix10Integral_eq_fixed_dfs_take10 :
    ((∫ t in leafRegion prefix6, compactKernel t) +
      (∫ t in leafRegion next3, compactKernel t)) +
        (∫ t in leafRegion row6, compactKernel t) =
          ((fixedRows.take 10).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_take10, List.map_append, List.sum_append,
    ← prefix9Integral_eq_fixed_dfs_take9]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row6_toRect_region, add_zero]

/-- Preserve the original whole integral as an exact equality. -/
theorem originalCompactThird_eq_prefix10_add_fixed_dfs_drop10 :
    originalCompactThirdCorrection =
      (((∫ t in leafRegion prefix6, compactKernel t) +
        (∫ t in leafRegion next3, compactKernel t)) +
          (∫ t in leafRegion row6, compactKernel t)) +
            ((fixedRows.drop 10).map
              (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [originalCompactThird_eq_prefix9_add_fixed_dfs_drop9,
    fixed_dfs_drop9_integrals_eq_row6_add_drop10]
  exact (add_assoc _ _ _).symm

/-- Reuse the accepted nine-term consumer once and bound only the next
actual leaf. No subtraction of upper bounds or remainder estimate occurs. -/
theorem originalCompactThird_le_prefix10_add_fixed_dfs_drop10 :
    originalCompactThirdCorrection ≤ q80 408775553472567672 +
      ((fixedRows.drop 10).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hprev := originalCompactThird_le_prefix9_add_fixed_dfs_drop9
  rw [fixed_dfs_drop9_integrals_eq_row6_add_drop10] at hprev
  have hsum : q80 398406129132453894 + q80 10369424340113778 =
      q80 408775553472567672 := by norm_num [q80]
  calc
    originalCompactThirdCorrection ≤ q80 398406129132453894 +
        ((∫ t in leafRegion row6, compactKernel t) +
          ((fixedRows.drop 10).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) := hprev
    _ ≤ q80 398406129132453894 +
        (q80 10369424340113778 +
          ((fixedRows.drop 10).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) :=
      _root_.add_le_add_left (_root_.add_le_add originalRow6_numeric le_rfl) _
    _ = _ := by rw [← add_assoc, hsum]

end
end ImbalancedChen.P4AOriginalCompactPrefix10Split
