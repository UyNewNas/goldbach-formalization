import ImbalancedChen.P4AOriginalCompactPrefix13Split
import ImbalancedChen.P2OriginalCompactPrimitive2DRow13D10

/-!
F031 only. Original source row 13 is the fourteenth fixed DFS entry.
Its final raw path bounds equal the normalized literal row. The existing
fixed partition supplies all original region semantics. This module adds
only that actual leaf after prefix13 and retains all 11,294 remaining
actual integrals, with the same compactRegion and compactKernel.
-/
namespace ImbalancedChen.P4AOriginalCompactPrefix14Split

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
open P4AOriginalCompactPartitionGeometry
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P4AOriginalCompactPrefix13Split

/-- Original literal XY row 13, at zero-based DFS position 13. -/
def row13Bounds : Bounds :=
  ⟨45361397760, 64015564800, 12716605440, 17380147200⟩

theorem fixedRows_drop13_take1 :
    (fixedRows.drop 13).take 1 = [row13Bounds] := by rfl

/-- Append source ID13 in its original DFS position. -/
theorem fixedRows_take14 :
    fixedRows.take 14 = fixedRows.take 13 ++ [row13Bounds] := by rfl

theorem fixedRows_drop13_eq_row13_append_drop14 :
    fixedRows.drop 13 = [row13Bounds] ++ fixedRows.drop 14 := by rfl

theorem fixedRows_drop14_length : (fixedRows.drop 14).length = 11294 := by
  rw [List.length_drop, fixedRows_length]

theorem row13_bounds_region : regionBounds row13Bounds = leafRegion row13 := by
  ext t
  norm_num [regionBounds, xyRegion, coord, coordinateDenominator,
    row13Bounds, leafRegion, row13]

/-- The bridge identifies XY only; all original C, ordering, cube and
z-cut conditions stay in compactRegion. No equality of full Rects is used. -/
theorem row13_toRect_region :
    leafRegion (toRect row13Bounds) = leafRegion row13 :=
  (regionBounds_eq_leafRegion_toRect row13Bounds).symm.trans row13_bounds_region

theorem row13Integral_eq_fixed_dfs_slice :
    (∫ t in leafRegion row13, compactKernel t) =
      (((fixedRows.drop 13).take 1).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_drop13_take1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row13_toRect_region, add_zero]

/-- Split the unchanged actual remainder before bounding the selected leaf. -/
theorem fixed_dfs_drop13_integrals_eq_row13_add_drop14 :
    ((fixedRows.drop 13).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum =
        (∫ t in leafRegion row13, compactKernel t) +
          ((fixedRows.drop 14).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hsplit := congrArg
    (fun rows : List Bounds =>
      (rows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    fixedRows_drop13_eq_row13_append_drop14
  simp only [List.map_append, List.sum_append] at hsplit
  have hrow := row13Integral_eq_fixed_dfs_slice
  rw [fixedRows_drop13_take1] at hrow
  exact hsplit.trans (congrArg
    (fun value : ℝ => value + ((fixedRows.drop 14).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    hrow.symm)

/-- Seven actual contributions equal the first fourteen original DFS terms.
Source IDs are 0,1,2,3,4,5,7,8,9,6,10,11,17,13 in this exact order. -/
theorem prefix14Integral_eq_fixed_dfs_take14 :
    ((((((∫ t in leafRegion prefix6, compactKernel t) +
      (∫ t in leafRegion next3, compactKernel t)) +
        (∫ t in leafRegion row6, compactKernel t)) +
          (∫ t in leafRegion row10, compactKernel t)) +
            (∫ t in leafRegion row11, compactKernel t)) +
              (∫ t in leafRegion row17, compactKernel t)) +
                (∫ t in leafRegion row13, compactKernel t) =
                  ((fixedRows.take 14).map
                    (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_take14, List.map_append, List.sum_append,
    ← prefix13Integral_eq_fixed_dfs_take13]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row13_toRect_region, add_zero]

/-- Keep the original whole integral as an independent exact equality. -/
theorem originalCompactThird_eq_prefix14_add_fixed_dfs_drop14 :
    originalCompactThirdCorrection =
      (((((((∫ t in leafRegion prefix6, compactKernel t) +
        (∫ t in leafRegion next3, compactKernel t)) +
          (∫ t in leafRegion row6, compactKernel t)) +
            (∫ t in leafRegion row10, compactKernel t)) +
              (∫ t in leafRegion row11, compactKernel t)) +
                (∫ t in leafRegion row17, compactKernel t)) +
                  (∫ t in leafRegion row13, compactKernel t)) +
                    ((fixedRows.drop 14).map
                      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [originalCompactThird_eq_prefix13_add_fixed_dfs_drop13,
    fixed_dfs_drop13_integrals_eq_row13_add_drop14]
  exact (add_assoc _ _ _).symm

/-- Reuse prefix13 and the new actual bound for original ID13 only. -/
theorem originalCompactThird_le_prefix14_add_fixed_dfs_drop14 :
    originalCompactThirdCorrection ≤ q80 2242034539621605914 +
      ((fixedRows.drop 14).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hprev := originalCompactThird_le_prefix13_add_fixed_dfs_drop13
  rw [fixed_dfs_drop13_integrals_eq_row13_add_drop14] at hprev
  have hsum : q80 2177531892725948386 + q80 64502646895657528 =
      q80 2242034539621605914 := by norm_num [q80]
  calc
    originalCompactThirdCorrection ≤ q80 2177531892725948386 +
        ((∫ t in leafRegion row13, compactKernel t) +
          ((fixedRows.drop 14).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) := hprev
    _ ≤ q80 2177531892725948386 +
        (q80 64502646895657528 +
          ((fixedRows.drop 14).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) :=
      _root_.add_le_add le_rfl (_root_.add_le_add originalRow13_numeric le_rfl)
    _ = _ := by rw [← add_assoc, hsum]

end
end ImbalancedChen.P4AOriginalCompactPrefix14Split
