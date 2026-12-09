import ImbalancedChen.P4AOriginalCompactPrefix16Split
import ImbalancedChen.P2OriginalCompactPrimitive2DRow54D10

/-!
F031 only. Original source row 54 is the seventeenth fixed DFS entry.
Its final raw path bounds equal the normalized literal row. The existing
fixed partition supplies all original region semantics. This module adds
only that actual leaf after prefix16 and retains all 11,291 remaining
actual integrals, with the same compactRegion and compactKernel.
-/
namespace ImbalancedChen.P4AOriginalCompactPrefix17Split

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
open P2OriginalCompactPrimitive2DRow54D10
open P4AOriginalCompactPartitionGeometry
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P4AOriginalCompactPrefix16Split

/-- Original literal XY row 54, at zero-based DFS position 16. -/
def row54Bounds : Bounds :=
  ⟨64015564800, 82669731840, 17380147200, 26707230720⟩

theorem fixedRows_drop16_take1 :
    (fixedRows.drop 16).take 1 = [row54Bounds] := by rfl

/-- Append source ID54 in its original DFS position. -/
theorem fixedRows_take17 :
    fixedRows.take 17 = fixedRows.take 16 ++ [row54Bounds] := by rfl

theorem fixedRows_drop16_eq_row54_append_drop17 :
    fixedRows.drop 16 = [row54Bounds] ++ fixedRows.drop 17 := by rfl

theorem fixedRows_drop17_length : (fixedRows.drop 17).length = 11291 := by
  rw [List.length_drop, fixedRows_length]

theorem row54_bounds_region : regionBounds row54Bounds = leafRegion row54 := by
  ext t
  norm_num [regionBounds, xyRegion, coord, coordinateDenominator,
    row54Bounds, leafRegion, row54]

/-- The bridge identifies XY only; all original C, ordering, cube and
z-cut conditions stay in compactRegion. No equality of full Rects is used. -/
theorem row54_toRect_region :
    leafRegion (toRect row54Bounds) = leafRegion row54 :=
  (regionBounds_eq_leafRegion_toRect row54Bounds).symm.trans row54_bounds_region

theorem row54Integral_eq_fixed_dfs_slice :
    (∫ t in leafRegion row54, compactKernel t) =
      (((fixedRows.drop 16).take 1).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_drop16_take1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row54_toRect_region, add_zero]

/-- Split the unchanged actual remainder before bounding the selected leaf. -/
theorem fixed_dfs_drop16_integrals_eq_row54_add_drop17 :
    ((fixedRows.drop 16).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum =
        (∫ t in leafRegion row54, compactKernel t) +
          ((fixedRows.drop 17).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hsplit := congrArg
    (fun rows : List Bounds =>
      (rows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    fixedRows_drop16_eq_row54_append_drop17
  simp only [List.map_append, List.sum_append] at hsplit
  have hrow := row54Integral_eq_fixed_dfs_slice
  rw [fixedRows_drop16_take1] at hrow
  exact hsplit.trans (congrArg
    (fun value : ℝ => value + ((fixedRows.drop 17).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    hrow.symm)

/-- Ten actual contributions equal the first seventeen original DFS terms.
Source IDs are 0,1,2,3,4,5,7,8,9,6,10,11,17,13,53,14,54 in this exact order. -/
theorem prefix17Integral_eq_fixed_dfs_take17 :
    (((((((((∫ t in leafRegion prefix6, compactKernel t) +
      (∫ t in leafRegion next3, compactKernel t)) +
        (∫ t in leafRegion row6, compactKernel t)) +
          (∫ t in leafRegion row10, compactKernel t)) +
            (∫ t in leafRegion row11, compactKernel t)) +
              (∫ t in leafRegion row17, compactKernel t)) +
                (∫ t in leafRegion row13, compactKernel t)) +
                  (∫ t in leafRegion row53, compactKernel t)) +
                    (∫ t in leafRegion row14, compactKernel t)) +
                      (∫ t in leafRegion row54, compactKernel t) =
                        ((fixedRows.take 17).map
                          (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_take17, List.map_append, List.sum_append,
    ← prefix16Integral_eq_fixed_dfs_take16]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row54_toRect_region, add_zero]

/-- Keep the original whole integral as an independent exact equality. -/
theorem originalCompactThird_eq_prefix17_add_fixed_dfs_drop17 :
    originalCompactThirdCorrection =
      ((((((((((∫ t in leafRegion prefix6, compactKernel t) +
        (∫ t in leafRegion next3, compactKernel t)) +
          (∫ t in leafRegion row6, compactKernel t)) +
            (∫ t in leafRegion row10, compactKernel t)) +
              (∫ t in leafRegion row11, compactKernel t)) +
                (∫ t in leafRegion row17, compactKernel t)) +
                  (∫ t in leafRegion row13, compactKernel t)) +
                    (∫ t in leafRegion row53, compactKernel t)) +
                      (∫ t in leafRegion row14, compactKernel t)) +
                        (∫ t in leafRegion row54, compactKernel t)) +
                          ((fixedRows.drop 17).map
                            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [originalCompactThird_eq_prefix16_add_fixed_dfs_drop16,
    fixed_dfs_drop16_integrals_eq_row54_add_drop17]
  exact (add_assoc _ _ _).symm

/-- Reuse prefix16 and the new actual bound for original ID54 only. -/
theorem originalCompactThird_le_prefix17_add_fixed_dfs_drop17 :
    originalCompactThirdCorrection ≤ q80 2435542480308578498 +
      ((fixedRows.drop 17).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hprev := originalCompactThird_le_prefix16_add_fixed_dfs_drop16
  rw [fixed_dfs_drop16_integrals_eq_row54_add_drop17] at hprev
  have hsum : q80 2371039833412920970 + q80 64502646895657528 =
      q80 2435542480308578498 := by norm_num [q80]
  calc
    originalCompactThirdCorrection ≤ q80 2371039833412920970 +
        ((∫ t in leafRegion row54, compactKernel t) +
          ((fixedRows.drop 17).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) := hprev
    _ ≤ q80 2371039833412920970 +
        (q80 64502646895657528 +
          ((fixedRows.drop 17).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) :=
      _root_.add_le_add le_rfl (_root_.add_le_add originalRow54_numeric le_rfl)
    _ = _ := by rw [← add_assoc, hsum]

end
end ImbalancedChen.P4AOriginalCompactPrefix17Split
