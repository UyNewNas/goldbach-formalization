import ImbalancedChen.P4AOriginalCompactPrefix15Split
import ImbalancedChen.P2OriginalCompactPrimitive2DRow14D10

/-!
F031 only. Original source row 14 is the sixteenth fixed DFS entry.
Its final raw path bounds equal the normalized literal row. The existing
fixed partition supplies all original region semantics. This module adds
only that actual leaf after prefix15 and retains all 11,292 remaining
actual integrals, with the same compactRegion and compactKernel.
-/
namespace ImbalancedChen.P4AOriginalCompactPrefix16Split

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
open P2OriginalCompactPrimitive2DRow11D7D9
open P2OriginalCompactPrimitive2DRow17D10
open P2OriginalCompactPrimitive2DRow13D10
open P2OriginalCompactPrimitive2DRow53D10
open P2OriginalCompactPrimitive2DRow14D10
open P4AOriginalCompactPartitionGeometry
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P4AOriginalCompactPrefix15Split

/-- Original literal XY row 14, at zero-based DFS position 15. -/
def row14Bounds : Bounds :=
  ⟨45361397760, 64015564800, 17380147200, 26707230720⟩

theorem fixedRows_drop15_take1 :
    (fixedRows.drop 15).take 1 = [row14Bounds] := by rfl

/-- Append source ID14 in its original DFS position. -/
theorem fixedRows_take16 :
    fixedRows.take 16 = fixedRows.take 15 ++ [row14Bounds] := by rfl

theorem fixedRows_drop15_eq_row14_append_drop16 :
    fixedRows.drop 15 = [row14Bounds] ++ fixedRows.drop 16 := by rfl

theorem fixedRows_drop16_length : (fixedRows.drop 16).length = 11292 := by
  rw [List.length_drop, fixedRows_length]

theorem row14_bounds_region : regionBounds row14Bounds = leafRegion row14 := by
  ext t
  norm_num [regionBounds, xyRegion, coord, coordinateDenominator,
    row14Bounds, leafRegion, row14]

/-- The bridge identifies XY only; all original C, ordering, cube and
z-cut conditions stay in compactRegion. No equality of full Rects is used. -/
theorem row14_toRect_region :
    leafRegion (toRect row14Bounds) = leafRegion row14 :=
  (regionBounds_eq_leafRegion_toRect row14Bounds).symm.trans row14_bounds_region

theorem row14Integral_eq_fixed_dfs_slice :
    (∫ t in leafRegion row14, compactKernel t) =
      (((fixedRows.drop 15).take 1).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_drop15_take1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row14_toRect_region, add_zero]

/-- Split the unchanged actual remainder before bounding the selected leaf. -/
theorem fixed_dfs_drop15_integrals_eq_row14_add_drop16 :
    ((fixedRows.drop 15).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum =
        (∫ t in leafRegion row14, compactKernel t) +
          ((fixedRows.drop 16).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hsplit := congrArg
    (fun rows : List Bounds =>
      (rows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    fixedRows_drop15_eq_row14_append_drop16
  simp only [List.map_append, List.sum_append] at hsplit
  have hrow := row14Integral_eq_fixed_dfs_slice
  rw [fixedRows_drop15_take1] at hrow
  exact hsplit.trans (congrArg
    (fun value : ℝ => value + ((fixedRows.drop 16).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    hrow.symm)

/-- Nine actual contributions equal the first sixteen original DFS terms.
Source IDs are 0,1,2,3,4,5,7,8,9,6,10,11,17,13,53,14 in this exact order. -/
theorem prefix16Integral_eq_fixed_dfs_take16 :
    ((((((((∫ t in leafRegion prefix6, compactKernel t) +
      (∫ t in leafRegion next3, compactKernel t)) +
        (∫ t in leafRegion row6, compactKernel t)) +
          (∫ t in leafRegion row10, compactKernel t)) +
            (∫ t in leafRegion row11, compactKernel t)) +
              (∫ t in leafRegion row17, compactKernel t)) +
                (∫ t in leafRegion row13, compactKernel t)) +
                  (∫ t in leafRegion row53, compactKernel t)) +
                    (∫ t in leafRegion row14, compactKernel t) =
                      ((fixedRows.take 16).map
                        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_take16, List.map_append, List.sum_append,
    ← prefix15Integral_eq_fixed_dfs_take15]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row14_toRect_region, add_zero]

/-- Keep the original whole integral as an independent exact equality. -/
theorem originalCompactThird_eq_prefix16_add_fixed_dfs_drop16 :
    originalCompactThirdCorrection =
      (((((((((∫ t in leafRegion prefix6, compactKernel t) +
        (∫ t in leafRegion next3, compactKernel t)) +
          (∫ t in leafRegion row6, compactKernel t)) +
            (∫ t in leafRegion row10, compactKernel t)) +
              (∫ t in leafRegion row11, compactKernel t)) +
                (∫ t in leafRegion row17, compactKernel t)) +
                  (∫ t in leafRegion row13, compactKernel t)) +
                    (∫ t in leafRegion row53, compactKernel t)) +
                      (∫ t in leafRegion row14, compactKernel t)) +
                        ((fixedRows.drop 16).map
                          (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [originalCompactThird_eq_prefix15_add_fixed_dfs_drop15,
    fixed_dfs_drop15_integrals_eq_row14_add_drop16]
  exact (add_assoc _ _ _).symm

/-- Reuse prefix15 and the new actual bound for original ID14 only. -/
theorem originalCompactThird_le_prefix16_add_fixed_dfs_drop16 :
    originalCompactThirdCorrection ≤ q80 2371039833412920970 +
      ((fixedRows.drop 16).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hprev := originalCompactThird_le_prefix15_add_fixed_dfs_drop15
  rw [fixed_dfs_drop15_integrals_eq_row14_add_drop16] at hprev
  have hsum : q80 2306537186517263442 + q80 64502646895657528 =
      q80 2371039833412920970 := by norm_num [q80]
  calc
    originalCompactThirdCorrection ≤ q80 2306537186517263442 +
        ((∫ t in leafRegion row14, compactKernel t) +
          ((fixedRows.drop 16).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) := hprev
    _ ≤ q80 2306537186517263442 +
        (q80 64502646895657528 +
          ((fixedRows.drop 16).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) :=
      _root_.add_le_add le_rfl (_root_.add_le_add originalRow14_numeric le_rfl)
    _ = _ := by rw [← add_assoc, hsum]

end
end ImbalancedChen.P4AOriginalCompactPrefix16Split
