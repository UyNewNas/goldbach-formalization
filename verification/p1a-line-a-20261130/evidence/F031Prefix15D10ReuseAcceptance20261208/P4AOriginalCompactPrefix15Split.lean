import ImbalancedChen.P4AOriginalCompactPrefix14Split
import ImbalancedChen.P2OriginalCompactPrimitive2DRow53D10

/-!
F031 only. Original source row 53 is the fifteenth fixed DFS entry.
Its final raw path bounds equal the normalized literal row. The existing
fixed partition supplies all original region semantics. This module adds
only that actual leaf after prefix14 and retains all 11,293 remaining
actual integrals, with the same compactRegion and compactKernel.
-/
namespace ImbalancedChen.P4AOriginalCompactPrefix15Split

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
open P4AOriginalCompactPartitionGeometry
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P4AOriginalCompactPrefix14Split

/-- Original literal XY row 53, at zero-based DFS position 14. -/
def row53Bounds : Bounds :=
  ⟨64015564800, 82669731840, 12716605440, 17380147200⟩

theorem fixedRows_drop14_take1 :
    (fixedRows.drop 14).take 1 = [row53Bounds] := by rfl

/-- Append source ID53 in its original DFS position. -/
theorem fixedRows_take15 :
    fixedRows.take 15 = fixedRows.take 14 ++ [row53Bounds] := by rfl

theorem fixedRows_drop14_eq_row53_append_drop15 :
    fixedRows.drop 14 = [row53Bounds] ++ fixedRows.drop 15 := by rfl

theorem fixedRows_drop15_length : (fixedRows.drop 15).length = 11293 := by
  rw [List.length_drop, fixedRows_length]

theorem row53_bounds_region : regionBounds row53Bounds = leafRegion row53 := by
  ext t
  norm_num [regionBounds, xyRegion, coord, coordinateDenominator,
    row53Bounds, leafRegion, row53]

/-- The bridge identifies XY only; all original C, ordering, cube and
z-cut conditions stay in compactRegion. No equality of full Rects is used. -/
theorem row53_toRect_region :
    leafRegion (toRect row53Bounds) = leafRegion row53 :=
  (regionBounds_eq_leafRegion_toRect row53Bounds).symm.trans row53_bounds_region

theorem row53Integral_eq_fixed_dfs_slice :
    (∫ t in leafRegion row53, compactKernel t) =
      (((fixedRows.drop 14).take 1).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_drop14_take1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row53_toRect_region, add_zero]

/-- Split the unchanged actual remainder before bounding the selected leaf. -/
theorem fixed_dfs_drop14_integrals_eq_row53_add_drop15 :
    ((fixedRows.drop 14).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum =
        (∫ t in leafRegion row53, compactKernel t) +
          ((fixedRows.drop 15).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hsplit := congrArg
    (fun rows : List Bounds =>
      (rows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    fixedRows_drop14_eq_row53_append_drop15
  simp only [List.map_append, List.sum_append] at hsplit
  have hrow := row53Integral_eq_fixed_dfs_slice
  rw [fixedRows_drop14_take1] at hrow
  exact hsplit.trans (congrArg
    (fun value : ℝ => value + ((fixedRows.drop 15).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    hrow.symm)

/-- Eight actual contributions equal the first fifteen original DFS terms.
Source IDs are 0,1,2,3,4,5,7,8,9,6,10,11,17,13,53 in this exact order. -/
theorem prefix15Integral_eq_fixed_dfs_take15 :
    (((((((∫ t in leafRegion prefix6, compactKernel t) +
      (∫ t in leafRegion next3, compactKernel t)) +
        (∫ t in leafRegion row6, compactKernel t)) +
          (∫ t in leafRegion row10, compactKernel t)) +
            (∫ t in leafRegion row11, compactKernel t)) +
              (∫ t in leafRegion row17, compactKernel t)) +
                (∫ t in leafRegion row13, compactKernel t)) +
                  (∫ t in leafRegion row53, compactKernel t) =
                    ((fixedRows.take 15).map
                      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_take15, List.map_append, List.sum_append,
    ← prefix14Integral_eq_fixed_dfs_take14]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row53_toRect_region, add_zero]

/-- Keep the original whole integral as an independent exact equality. -/
theorem originalCompactThird_eq_prefix15_add_fixed_dfs_drop15 :
    originalCompactThirdCorrection =
      ((((((((∫ t in leafRegion prefix6, compactKernel t) +
        (∫ t in leafRegion next3, compactKernel t)) +
          (∫ t in leafRegion row6, compactKernel t)) +
            (∫ t in leafRegion row10, compactKernel t)) +
              (∫ t in leafRegion row11, compactKernel t)) +
                (∫ t in leafRegion row17, compactKernel t)) +
                  (∫ t in leafRegion row13, compactKernel t)) +
                    (∫ t in leafRegion row53, compactKernel t)) +
                      ((fixedRows.drop 15).map
                        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [originalCompactThird_eq_prefix14_add_fixed_dfs_drop14,
    fixed_dfs_drop14_integrals_eq_row53_add_drop15]
  exact (add_assoc _ _ _).symm

/-- Reuse prefix14 and the new actual bound for original ID53 only. -/
theorem originalCompactThird_le_prefix15_add_fixed_dfs_drop15 :
    originalCompactThirdCorrection ≤ q80 2306537186517263442 +
      ((fixedRows.drop 15).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hprev := originalCompactThird_le_prefix14_add_fixed_dfs_drop14
  rw [fixed_dfs_drop14_integrals_eq_row53_add_drop15] at hprev
  have hsum : q80 2242034539621605914 + q80 64502646895657528 =
      q80 2306537186517263442 := by norm_num [q80]
  calc
    originalCompactThirdCorrection ≤ q80 2242034539621605914 +
        ((∫ t in leafRegion row53, compactKernel t) +
          ((fixedRows.drop 15).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) := hprev
    _ ≤ q80 2242034539621605914 +
        (q80 64502646895657528 +
          ((fixedRows.drop 15).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) :=
      _root_.add_le_add le_rfl (_root_.add_le_add originalRow53_numeric le_rfl)
    _ = _ := by rw [← add_assoc, hsum]

end
end ImbalancedChen.P4AOriginalCompactPrefix15Split
