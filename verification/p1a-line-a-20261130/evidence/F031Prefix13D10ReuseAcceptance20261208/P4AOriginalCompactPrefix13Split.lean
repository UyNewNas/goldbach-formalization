import ImbalancedChen.P4AOriginalCompactPrefix12Split
import ImbalancedChen.P2OriginalCompactPrimitive2DRow17D10

/-!
F031 only. Original source row 17 is the thirteenth fixed DFS entry.
Its final raw path bounds equal the normalized literal row. The existing
fixed partition supplies all original region semantics. This module adds
only that actual leaf after prefix12 and retains all 11,295 remaining
actual integrals, with the same compactRegion and compactKernel.
-/
namespace ImbalancedChen.P4AOriginalCompactPrefix13Split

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
open P4AOriginalCompactPartitionGeometry
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P4AOriginalCompactPrefix12Split

/-- Original literal XY row 17, at zero-based DFS position 12. -/
def row17Bounds : Bounds :=
  ⟨45361397760, 82669731840, 8053063680, 12716605440⟩

theorem fixedRows_drop12_take1 :
    (fixedRows.drop 12).take 1 = [row17Bounds] := by rfl

/-- Append source ID17 in its original DFS position. -/
theorem fixedRows_take13 :
    fixedRows.take 13 = fixedRows.take 12 ++ [row17Bounds] := by rfl

theorem fixedRows_drop12_eq_row17_append_drop13 :
    fixedRows.drop 12 = [row17Bounds] ++ fixedRows.drop 13 := by rfl

theorem fixedRows_drop13_length : (fixedRows.drop 13).length = 11295 := by
  rw [List.length_drop, fixedRows_length]

theorem row17_bounds_region : regionBounds row17Bounds = leafRegion row17 := by
  ext t
  norm_num [regionBounds, xyRegion, coord, coordinateDenominator,
    row17Bounds, leafRegion, row17]

/-- The bridge identifies XY only; all original C, ordering, cube and
z-cut conditions stay in compactRegion. No equality of full Rects is used. -/
theorem row17_toRect_region :
    leafRegion (toRect row17Bounds) = leafRegion row17 :=
  (regionBounds_eq_leafRegion_toRect row17Bounds).symm.trans row17_bounds_region

theorem row17Integral_eq_fixed_dfs_slice :
    (∫ t in leafRegion row17, compactKernel t) =
      (((fixedRows.drop 12).take 1).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_drop12_take1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row17_toRect_region, add_zero]

/-- Split the unchanged actual remainder before bounding the selected leaf. -/
theorem fixed_dfs_drop12_integrals_eq_row17_add_drop13 :
    ((fixedRows.drop 12).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum =
        (∫ t in leafRegion row17, compactKernel t) +
          ((fixedRows.drop 13).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hsplit := congrArg
    (fun rows : List Bounds =>
      (rows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    fixedRows_drop12_eq_row17_append_drop13
  simp only [List.map_append, List.sum_append] at hsplit
  have hrow := row17Integral_eq_fixed_dfs_slice
  rw [fixedRows_drop12_take1] at hrow
  exact hsplit.trans (congrArg
    (fun value : ℝ => value + ((fixedRows.drop 13).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    hrow.symm)

/-- Six actual contributions equal the first thirteen original DFS terms.
Source IDs are 0,1,2,3,4,5,7,8,9,6,10,11,17 in this exact order. -/
theorem prefix13Integral_eq_fixed_dfs_take13 :
    (((((∫ t in leafRegion prefix6, compactKernel t) +
      (∫ t in leafRegion next3, compactKernel t)) +
        (∫ t in leafRegion row6, compactKernel t)) +
          (∫ t in leafRegion row10, compactKernel t)) +
            (∫ t in leafRegion row11, compactKernel t)) +
              (∫ t in leafRegion row17, compactKernel t) =
                ((fixedRows.take 13).map
                  (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_take13, List.map_append, List.sum_append,
    ← prefix12Integral_eq_fixed_dfs_take12]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row17_toRect_region, add_zero]

/-- Keep the original whole integral as an independent exact equality. -/
theorem originalCompactThird_eq_prefix13_add_fixed_dfs_drop13 :
    originalCompactThirdCorrection =
      ((((((∫ t in leafRegion prefix6, compactKernel t) +
        (∫ t in leafRegion next3, compactKernel t)) +
          (∫ t in leafRegion row6, compactKernel t)) +
            (∫ t in leafRegion row10, compactKernel t)) +
              (∫ t in leafRegion row11, compactKernel t)) +
                (∫ t in leafRegion row17, compactKernel t)) +
                  ((fixedRows.drop 13).map
                    (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [originalCompactThird_eq_prefix12_add_fixed_dfs_drop12,
    fixed_dfs_drop12_integrals_eq_row17_add_drop13]
  exact (add_assoc _ _ _).symm

/-- Reuse prefix12 and the new actual bound for original ID17 only. -/
theorem originalCompactThird_le_prefix13_add_fixed_dfs_drop13 :
    originalCompactThirdCorrection ≤ q80 2177531892725948386 +
      ((fixedRows.drop 13).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hprev := originalCompactThird_le_prefix12_add_fixed_dfs_drop12
  rw [fixed_dfs_drop12_integrals_eq_row17_add_drop13] at hprev
  have hsum : q80 2113029245830290858 + q80 64502646895657528 =
      q80 2177531892725948386 := by norm_num [q80]
  calc
    originalCompactThirdCorrection ≤ q80 2113029245830290858 +
        ((∫ t in leafRegion row17, compactKernel t) +
          ((fixedRows.drop 13).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) := hprev
    _ ≤ q80 2113029245830290858 +
        (q80 64502646895657528 +
          ((fixedRows.drop 13).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) :=
      _root_.add_le_add le_rfl (_root_.add_le_add originalRow17_numeric le_rfl)
    _ = _ := by rw [← add_assoc, hsum]

end
end ImbalancedChen.P4AOriginalCompactPrefix13Split
