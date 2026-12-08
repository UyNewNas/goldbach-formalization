import ImbalancedChen.P4AOriginalCompactPrefix10Split
import ImbalancedChen.P2OriginalCompactPrimitive2DRow10D95

/-!
F031 only. Source row 10 is the eleventh entry of the unchanged fixed DFS
list. This module identifies that one original leaf and consumes its actual
bound after the accepted ten-term prefix. All 11,297 remaining actual
integrals are retained. No new split tree or remainder domain is introduced.
-/
namespace ImbalancedChen.P4AOriginalCompactPrefix11Split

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
open P2OriginalCompactPrimitive2DRow10D95
open P4AOriginalCompactPartitionGeometry
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P4AOriginalCompactPrefix10Split

/-- Literal original XY row 10, located at zero-based DFS position 10. -/
def row10Bounds : Bounds :=
  ⟨36034314240, 45361397760, 26707230720, 36034314240⟩

theorem fixedRows_drop10_take1 :
    (fixedRows.drop 10).take 1 = [row10Bounds] := by rfl

/-- The original DFS order is preserved, with source row 10 appended. -/
theorem fixedRows_take11 :
    fixedRows.take 11 = fixedRows.take 10 ++ [row10Bounds] := by rfl

theorem fixedRows_drop10_eq_row10_append_drop11 :
    fixedRows.drop 10 = [row10Bounds] ++ fixedRows.drop 11 := by rfl

theorem fixedRows_drop11_length : (fixedRows.drop 11).length = 11297 := by
  rw [List.length_drop, fixedRows_length]

theorem row10_bounds_region : regionBounds row10Bounds = leafRegion row10 := by
  ext t
  norm_num [regionBounds, xyRegion, coord, coordinateDenominator,
    row10Bounds, leafRegion, row10]

/-- Only the original XY fields determine leafRegion; the actual z cutoff
continues to come from the unchanged compactRegion. -/
theorem row10_toRect_region :
    leafRegion (toRect row10Bounds) = leafRegion row10 :=
  (regionBounds_eq_leafRegion_toRect row10Bounds).symm.trans row10_bounds_region

theorem row10Integral_eq_fixed_dfs_slice :
    (∫ t in leafRegion row10, compactKernel t) =
      (((fixedRows.drop 10).take 1).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_drop10_take1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row10_toRect_region, add_zero]

/-- Exact splitting of the previous actual DFS remainder, before applying
the new numerical inequality. -/
theorem fixed_dfs_drop10_integrals_eq_row10_add_drop11 :
    ((fixedRows.drop 10).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum =
        (∫ t in leafRegion row10, compactKernel t) +
          ((fixedRows.drop 11).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hsplit := congrArg
    (fun rows : List Bounds =>
      (rows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    fixedRows_drop10_eq_row10_append_drop11
  simp only [List.map_append, List.sum_append] at hsplit
  have hrow := row10Integral_eq_fixed_dfs_slice
  rw [fixedRows_drop10_take1] at hrow
  exact hsplit.trans (congrArg
    (fun value : ℝ => value + ((fixedRows.drop 11).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    hrow.symm)

/-- Four actual contributions equal the first eleven fixed DFS integrals.
The source IDs are 0,1,2,3,4,5,7,8,9,6,10 in this exact order. -/
theorem prefix11Integral_eq_fixed_dfs_take11 :
    (((∫ t in leafRegion prefix6, compactKernel t) +
      (∫ t in leafRegion next3, compactKernel t)) +
        (∫ t in leafRegion row6, compactKernel t)) +
          (∫ t in leafRegion row10, compactKernel t) =
            ((fixedRows.take 11).map
              (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_take11, List.map_append, List.sum_append,
    ← prefix10Integral_eq_fixed_dfs_take10]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row10_toRect_region, add_zero]

/-- Preserve the original whole integral as an exact equality. -/
theorem originalCompactThird_eq_prefix11_add_fixed_dfs_drop11 :
    originalCompactThirdCorrection =
      ((((∫ t in leafRegion prefix6, compactKernel t) +
        (∫ t in leafRegion next3, compactKernel t)) +
          (∫ t in leafRegion row6, compactKernel t)) +
            (∫ t in leafRegion row10, compactKernel t)) +
              ((fixedRows.drop 11).map
                (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [originalCompactThird_eq_prefix10_add_fixed_dfs_drop10,
    fixed_dfs_drop10_integrals_eq_row10_add_drop11]
  exact (add_assoc _ _ _).symm

/-- Reuse the accepted ten-term consumer once and bound only the next
actual leaf. No subtraction of upper bounds or remainder estimate occurs. -/
theorem originalCompactThird_le_prefix11_add_fixed_dfs_drop11 :
    originalCompactThirdCorrection ≤ q80 424713039429753032 +
      ((fixedRows.drop 11).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hprev := originalCompactThird_le_prefix10_add_fixed_dfs_drop10
  rw [fixed_dfs_drop10_integrals_eq_row10_add_drop11] at hprev
  have hsum : q80 408775553472567672 + q80 15937485957185360 =
      q80 424713039429753032 := by norm_num [q80]
  calc
    originalCompactThirdCorrection ≤ q80 408775553472567672 +
        ((∫ t in leafRegion row10, compactKernel t) +
          ((fixedRows.drop 11).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) := hprev
    _ ≤ q80 408775553472567672 +
        (q80 15937485957185360 +
          ((fixedRows.drop 11).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) :=
      _root_.add_le_add le_rfl (_root_.add_le_add originalRow10_numeric le_rfl)
    _ = _ := by rw [← add_assoc, hsum]

end
end ImbalancedChen.P4AOriginalCompactPrefix11Split
