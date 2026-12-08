import ImbalancedChen.P4AOriginalCompactPrefix11Split
import ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9

/-!
F031 only. Source row 11 is the twelfth entry of the unchanged fixed DFS
list. This module identifies that original leaf and consumes its actual
bound after the accepted eleven-term prefix. All 11,296 remaining actual
integrals are retained. The original y <= x normalization is reused;
no new split tree or remainder domain is introduced.
-/
namespace ImbalancedChen.P4AOriginalCompactPrefix12Split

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
open P4AOriginalCompactPartitionGeometry
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P4AOriginalCompactPrefix11Split

/-- Literal normalized original XY row 11 at zero-based DFS position 11. -/
def row11Bounds : Bounds :=
  ⟨36034314240, 45361397760, 36034314240, 45361397760⟩

/-- The original raw path retains rho as its upper y bound. -/
def row11RawBounds : Bounds :=
  ⟨36034314240, 45361397760, 36034314240, 159383552000⟩

theorem row11RawBounds_normalize :
    normalizeBounds row11RawBounds = row11Bounds := by decide

/-- This is equality of represented regions, not literal raw Bounds.
The accepted normalization theorem uses y <= x inside compactRegion. -/
theorem row11_raw_bounds_region :
    regionBounds row11RawBounds = regionBounds row11Bounds := by
  simpa only [row11RawBounds_normalize] using (region_normalize row11RawBounds).symm

theorem fixedRows_drop11_take1 :
    (fixedRows.drop 11).take 1 = [row11Bounds] := by rfl

/-- Append source row 11 while retaining the original DFS order. -/
theorem fixedRows_take12 :
    fixedRows.take 12 = fixedRows.take 11 ++ [row11Bounds] := by rfl

theorem fixedRows_drop11_eq_row11_append_drop12 :
    fixedRows.drop 11 = [row11Bounds] ++ fixedRows.drop 12 := by rfl

theorem fixedRows_drop12_length : (fixedRows.drop 12).length = 11296 := by
  rw [List.length_drop, fixedRows_length]

theorem row11_bounds_region : regionBounds row11Bounds = leafRegion row11 := by
  ext t
  norm_num [regionBounds, xyRegion, coord, coordinateDenominator,
    row11Bounds, leafRegion, row11]

/-- Only XY fields identify leafRegion. The actual z cutoff and all
original ordering and own-cube conditions remain in compactRegion. -/
theorem row11_toRect_region :
    leafRegion (toRect row11Bounds) = leafRegion row11 :=
  (regionBounds_eq_leafRegion_toRect row11Bounds).symm.trans row11_bounds_region

theorem row11Integral_eq_fixed_dfs_slice :
    (∫ t in leafRegion row11, compactKernel t) =
      (((fixedRows.drop 11).take 1).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_drop11_take1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row11_toRect_region, add_zero]

/-- Split the previous actual DFS remainder exactly, before applying
the new numerical inequality. -/
theorem fixed_dfs_drop11_integrals_eq_row11_add_drop12 :
    ((fixedRows.drop 11).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum =
        (∫ t in leafRegion row11, compactKernel t) +
          ((fixedRows.drop 12).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hsplit := congrArg
    (fun rows : List Bounds =>
      (rows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    fixedRows_drop11_eq_row11_append_drop12
  simp only [List.map_append, List.sum_append] at hsplit
  have hrow := row11Integral_eq_fixed_dfs_slice
  rw [fixedRows_drop11_take1] at hrow
  exact hsplit.trans (congrArg
    (fun value : ℝ => value + ((fixedRows.drop 12).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    hrow.symm)

/-- Five actual contributions equal the first twelve fixed DFS integrals.
Source IDs remain 0,1,2,3,4,5,7,8,9,6,10,11 in this exact order. -/
theorem prefix12Integral_eq_fixed_dfs_take12 :
    ((((∫ t in leafRegion prefix6, compactKernel t) +
      (∫ t in leafRegion next3, compactKernel t)) +
        (∫ t in leafRegion row6, compactKernel t)) +
          (∫ t in leafRegion row10, compactKernel t)) +
            (∫ t in leafRegion row11, compactKernel t) =
              ((fixedRows.take 12).map
                (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_take12, List.map_append, List.sum_append,
    ← prefix11Integral_eq_fixed_dfs_take11]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row11_toRect_region, add_zero]

/-- Retain the original whole integral as an independent exact equality. -/
theorem originalCompactThird_eq_prefix12_add_fixed_dfs_drop12 :
    originalCompactThirdCorrection =
      (((((∫ t in leafRegion prefix6, compactKernel t) +
        (∫ t in leafRegion next3, compactKernel t)) +
          (∫ t in leafRegion row6, compactKernel t)) +
            (∫ t in leafRegion row10, compactKernel t)) +
              (∫ t in leafRegion row11, compactKernel t)) +
                ((fixedRows.drop 12).map
                  (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [originalCompactThird_eq_prefix11_add_fixed_dfs_drop11,
    fixed_dfs_drop11_integrals_eq_row11_add_drop12]
  exact (add_assoc _ _ _).symm

/-- Reuse the accepted eleven-term upper bound and bound only source
row 11. All other terms remain the same actual integrals. -/
theorem originalCompactThird_le_prefix12_add_fixed_dfs_drop12 :
    originalCompactThirdCorrection ≤ q80 2113029245830290858 +
      ((fixedRows.drop 12).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hprev := originalCompactThird_le_prefix11_add_fixed_dfs_drop11
  rw [fixed_dfs_drop11_integrals_eq_row11_add_drop12] at hprev
  have hsum : q80 424713039429753032 + q80 1688316206400537826 =
      q80 2113029245830290858 := by norm_num [q80]
  calc
    originalCompactThirdCorrection ≤ q80 424713039429753032 +
        ((∫ t in leafRegion row11, compactKernel t) +
          ((fixedRows.drop 12).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) := hprev
    _ ≤ q80 424713039429753032 +
        (q80 1688316206400537826 +
          ((fixedRows.drop 12).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) :=
      _root_.add_le_add le_rfl (_root_.add_le_add originalRow11_numeric le_rfl)
    _ = _ := by rw [← add_assoc, hsum]

end
end ImbalancedChen.P4AOriginalCompactPrefix12Split
