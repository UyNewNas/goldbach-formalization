import ImbalancedChen.P4AOriginalCompactPrefix17Split
import ImbalancedChen.P2OriginalCompactPrimitive2DRow15D9

/-!
F031 only. Original source row 15 is the eighteenth fixed DFS entry.
Its final raw path bounds equal the normalized literal row. The existing
fixed partition supplies all original region semantics. This module adds
only that actual leaf after prefix17 and retains all 11,290 remaining
actual integrals, with the same compactRegion and compactKernel.
-/
namespace ImbalancedChen.P4AOriginalCompactPrefix18Split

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
open P2OriginalCompactPrimitive2DRow15D9
open P4AOriginalCompactPartitionGeometry
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P4AOriginalCompactPrefix17Split

/-- Original literal XY row 15, at zero-based DFS position 17. -/
def row15Bounds : Bounds :=
  ⟨45361397760, 64015564800, 26707230720, 36034314240⟩

theorem fixedRows_drop17_take1 :
    (fixedRows.drop 17).take 1 = [row15Bounds] := by rfl

/-- Append source ID15 in its original DFS position. -/
theorem fixedRows_take18 :
    fixedRows.take 18 = fixedRows.take 17 ++ [row15Bounds] := by rfl

theorem fixedRows_drop17_eq_row15_append_drop18 :
    fixedRows.drop 17 = [row15Bounds] ++ fixedRows.drop 18 := by rfl

theorem fixedRows_drop18_length : (fixedRows.drop 18).length = 11290 := by
  rw [List.length_drop, fixedRows_length]

theorem row15_bounds_region : regionBounds row15Bounds = leafRegion row15 := by
  ext t
  norm_num [regionBounds, xyRegion, coord, coordinateDenominator,
    row15Bounds, leafRegion, row15]

/-- The bridge identifies XY only; all original C, ordering, cube and
z-cut conditions stay in compactRegion. No equality of full Rects is used. -/
theorem row15_toRect_region :
    leafRegion (toRect row15Bounds) = leafRegion row15 :=
  (regionBounds_eq_leafRegion_toRect row15Bounds).symm.trans row15_bounds_region

theorem row15Integral_eq_fixed_dfs_slice :
    (∫ t in leafRegion row15, compactKernel t) =
      (((fixedRows.drop 17).take 1).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_drop17_take1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row15_toRect_region, add_zero]

/-- Split the unchanged actual remainder before bounding the selected leaf. -/
theorem fixed_dfs_drop17_integrals_eq_row15_add_drop18 :
    ((fixedRows.drop 17).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum =
        (∫ t in leafRegion row15, compactKernel t) +
          ((fixedRows.drop 18).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hsplit := congrArg
    (fun rows : List Bounds =>
      (rows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    fixedRows_drop17_eq_row15_append_drop18
  simp only [List.map_append, List.sum_append] at hsplit
  have hrow := row15Integral_eq_fixed_dfs_slice
  rw [fixedRows_drop17_take1] at hrow
  exact hsplit.trans (congrArg
    (fun value : ℝ => value + ((fixedRows.drop 18).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    hrow.symm)

/-- Eleven actual contributions equal the first eighteen original DFS terms.
Source IDs are 0,1,2,3,4,5,7,8,9,6,10,11,17,13,53,14,54,15 in this exact order. -/
theorem prefix18Integral_eq_fixed_dfs_take18 :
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
                        (∫ t in leafRegion row15, compactKernel t) =
                          ((fixedRows.take 18).map
                            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_take18, List.map_append, List.sum_append,
    ← prefix17Integral_eq_fixed_dfs_take17]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row15_toRect_region, add_zero]

/-- Keep the original whole integral as an independent exact equality. -/
theorem originalCompactThird_eq_prefix18_add_fixed_dfs_drop18 :
    originalCompactThirdCorrection =
      (((((((((((∫ t in leafRegion prefix6, compactKernel t) +
        (∫ t in leafRegion next3, compactKernel t)) +
          (∫ t in leafRegion row6, compactKernel t)) +
            (∫ t in leafRegion row10, compactKernel t)) +
              (∫ t in leafRegion row11, compactKernel t)) +
                (∫ t in leafRegion row17, compactKernel t)) +
                  (∫ t in leafRegion row13, compactKernel t)) +
                    (∫ t in leafRegion row53, compactKernel t)) +
                      (∫ t in leafRegion row14, compactKernel t)) +
                        (∫ t in leafRegion row54, compactKernel t)) +
                          (∫ t in leafRegion row15, compactKernel t)) +
                            ((fixedRows.drop 18).map
                              (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [originalCompactThird_eq_prefix17_add_fixed_dfs_drop17,
    fixed_dfs_drop17_integrals_eq_row15_add_drop18]
  exact (add_assoc _ _ _).symm

/-- Reuse prefix17 and the new actual bound for original ID15 only. -/
theorem originalCompactThird_le_prefix18_add_fixed_dfs_drop18 :
    originalCompactThirdCorrection ≤ q80 2725804391339037374 +
      ((fixedRows.drop 18).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hprev := originalCompactThird_le_prefix17_add_fixed_dfs_drop17
  rw [fixed_dfs_drop17_integrals_eq_row15_add_drop18] at hprev
  have hsum : q80 2435542480308578498 + q80 290261911030458876 =
      q80 2725804391339037374 := by norm_num [q80]
  calc
    originalCompactThirdCorrection ≤ q80 2435542480308578498 +
        ((∫ t in leafRegion row15, compactKernel t) +
          ((fixedRows.drop 18).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) := hprev
    _ ≤ q80 2435542480308578498 +
        (q80 290261911030458876 +
          ((fixedRows.drop 18).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) :=
      _root_.add_le_add le_rfl (_root_.add_le_add originalRow15_numeric le_rfl)
    _ = _ := by rw [← add_assoc, hsum]

end
end ImbalancedChen.P4AOriginalCompactPrefix18Split
