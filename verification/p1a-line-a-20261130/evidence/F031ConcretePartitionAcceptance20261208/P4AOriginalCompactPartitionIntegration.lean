import ImbalancedChen.P4AOriginalCompactIntegerPartition
import ImbalancedChen.P4AOriginalCompactLeaf0Split

/-!
F031 integration candidate only. The final concrete source module must supply
its fixed tree's xyCuts proof and exact pathBounds equality. No numerical bound,
coverage assertion, or source-row permutation is assumed here. The bounds list
stays in the source tree's DFS order.
-/
namespace ImbalancedChen.P4AOriginalCompactPartitionIntegration

noncomputable section
open Set MeasureTheory
open OriginalThirdCompactPartitionSourceOnly
open OriginalThirdFiniteReserveSourceOnly
open P4AOriginalCompactIntegerPartition
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DLeaf0Tail
open P4AOriginalCompactLeaf0Split

/-- Exact four XY integers of source row0. Its Rect z fields are irrelevant
for leafRegion, and this module does not assert equality of whole Rect values. -/
def firstBounds : Bounds :=
  ⟨8053063680, 12716605440, 8053063680, 12716605440⟩

theorem firstBounds_leafRegion :
    leafRegion (toRect firstBounds) = leafRegion leaf0 := by
  ext t
  norm_num [leafRegion, toRect, firstBounds, leaf0]

/-- The existing exact tree integral is read in its DFS source-row order.
This is the necessary consumer of the finite, concrete pathBounds certificate. -/
theorem originalCompactThird_eq_dfs_integrals
    (tree : ClosedCutTree) (rows : List Bounds)
    (hxy : xyCuts tree = true)
    (hpaths : pathBounds tree rootBounds = rows) :
    originalCompactThirdCorrection =
      (rows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hleaves := closedLeaves_eq_map_pathBounds tree rootBounds hxy
  rw [region_rootBounds, hpaths] at hleaves
  have hregion : regionBounds = fun b : Bounds => leafRegion (toRect b) :=
    funext regionBounds_eq_leafRegion_toRect
  rw [hregion] at hleaves
  simpa only [hleaves, List.map_map, Function.comp_def] using
    originalCompactThirdCorrection_eq_sum_closedLeaves tree

/-- Cancel the same actual first integral from two exact equalities.
The complete remainder remains a sum of actual leaf integrals, not upper bounds. -/
theorem leaf0Remainder_eq_dfs_tail
    (tree : ClosedCutTree) (tailRows : List Bounds)
    (hxy : xyCuts tree = true)
    (hpaths : pathBounds tree rootBounds = firstBounds :: tailRows) :
    (∫ t in leaf0RemainderRegion, compactKernel t) =
      (tailRows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hwhole := originalCompactThird_eq_dfs_integrals tree
    (firstBounds :: tailRows) hxy hpaths
  simp only [List.map_cons, List.sum_cons, firstBounds_leafRegion] at hwhole
  exact _root_.add_left_cancel
    (originalCompactThird_eq_leaf0_add_remainder.symm.trans hwhole)

end
end ImbalancedChen.P4AOriginalCompactPartitionIntegration
