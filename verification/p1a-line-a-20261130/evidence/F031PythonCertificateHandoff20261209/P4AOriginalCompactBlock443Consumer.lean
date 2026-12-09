import ImbalancedChen.P4AOriginalCompactPrefix18Split

/-!
F031 fixed original block consumer; numerical block bound remains an explicit premise.

Original subtree ref443 is the complete fixed DFS slice [260,447), with
187 leaves. All tree, path, axis and length certificates are imported.
The accepted prefix18 is retained, together with the actual gap [18,260)
and actual suffix [447,11308). The only numerical premise is an explicit
bound for this one actual block integral; this file supplies no such bound.
No original tree, numeric checker, mesh, cap or error reserve is replaced.
-/
namespace ImbalancedChen.P4AOriginalCompactBlock443Consumer

noncomputable section
open Set MeasureTheory
open OriginalThirdCompactPartitionSourceOnly
open OriginalThirdFiniteReserveSourceOnly
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DSoundness
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P4AOriginalCompactPrefix18Split

set_option maxRecDepth 20000

/-- The original concrete list already contains this complete 187-leaf block. -/
theorem fixedRows_drop260_take187 :
    (fixedRows.drop 260).take 187 = rows_443 := by rfl

def block443BeforeRows : List Bounds := (fixedRows.drop 18).take 242

def block443AfterRows : List Bounds := fixedRows.drop 447

/-- These are the remaining actual terms, in their original relative order. -/
def block443RemainderRows : List Bounds :=
  block443BeforeRows ++ block443AfterRows

/-- This only reduces the first 447 list entries, not the original cut tree. -/
theorem fixedRows_drop18_eq_before_block443_after :
    fixedRows.drop 18 =
      block443BeforeRows ++ rows_443 ++ block443AfterRows := by rfl

theorem block443BeforeRows_length : block443BeforeRows.length = 242 := by
  norm_num [block443BeforeRows, List.length_take, List.length_drop,
    fixedRows_length]

theorem block443AfterRows_length : block443AfterRows.length = 10861 := by
  rw [block443AfterRows, List.length_drop, fixedRows_length]

theorem block443RemainderRows_length : block443RemainderRows.length = 11103 := by
  rw [block443RemainderRows, List.length_append,
    block443BeforeRows_length, block443AfterRows_length]

/-- Reuse the accepted original tree and its integer path certificate verbatim. -/
theorem block443_closedLeaves :
    closedLeaves tree_443 (leafRegion (toRect bounds_443)) =
      rows_443.map (fun b => leafRegion (toRect b)) := by
  have hleaves := closedLeaves_eq_map_pathBounds tree_443 bounds_443 xy_443
  rw [paths_443] at hleaves
  have hregion : regionBounds = fun b : Bounds => leafRegion (toRect b) :=
    funext regionBounds_eq_leafRegion_toRect
  rw [hregion] at hleaves
  exact hleaves

/-- Existing closed-face-null aggregation groups all 187 actual integrals. -/
theorem block443Integral_eq_rows :
    (∫ t in leafRegion (toRect bounds_443), compactKernel t) =
      (rows_443.map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hs : MeasurableSet (leafRegion (toRect bounds_443)) := by
    rw [leaf_eq_slab]
    exact measurableSet_compactRegion.inter measurableSet_Icc
  simpa only [block443_closedLeaves, List.map_map, Function.comp_def] using
    integral_eq_sum_closedLeaves tree_443 hs (fun _ ht => ht.1)

theorem block443Integral_eq_fixed_dfs_slice :
    (∫ t in leafRegion (toRect bounds_443), compactKernel t) =
      (((fixedRows.drop 260).take 187).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_drop260_take187]
  exact block443Integral_eq_rows

/-- The actual pre-gap and post-gap are retained before using any bound. -/
theorem fixed_dfs_drop18_integrals_eq_block443_add_remainder :
    ((fixedRows.drop 18).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum =
        (∫ t in leafRegion (toRect bounds_443), compactKernel t) +
          (block443RemainderRows.map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_drop18_eq_before_block443_after]
  simp only [block443RemainderRows, List.map_append, List.sum_append]
  rw [← block443Integral_eq_rows]
  ring

/-- The original full integral remains an exact equality. The imported
prefix18 identity identifies its unchanged eleven actual contributions. -/
theorem originalCompactThird_eq_take18_block443_add_remainder :
    originalCompactThirdCorrection =
      ((fixedRows.take 18).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum +
        ((∫ t in leafRegion (toRect bounds_443), compactKernel t) +
          (block443RemainderRows.map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) := by
  have hwhole := originalCompactThird_eq_prefix18_add_fixed_dfs_drop18
  rw [prefix18Integral_eq_fixed_dfs_take18,
    fixed_dfs_drop18_integrals_eq_block443_add_remainder] at hwhole
  exact hwhole

/-- Conditional interface only. A separately accepted numeric supplier for
the complete original block is still required to instantiate this theorem. -/
theorem originalCompactThird_le_prefix18_block443_add_remainder
    (N : ℤ)
    (hblock : (∫ t in leafRegion (toRect bounds_443), compactKernel t) ≤ q80 N) :
    originalCompactThirdCorrection ≤ q80 (2725804391339037374 + N) +
      (block443RemainderRows.map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hprev := originalCompactThird_le_prefix18_add_fixed_dfs_drop18
  rw [fixed_dfs_drop18_integrals_eq_block443_add_remainder] at hprev
  have hsum : q80 2725804391339037374 + q80 N =
      q80 (2725804391339037374 + N) := by
    simp only [q80, Int.cast_add, add_div]
  calc
    originalCompactThirdCorrection ≤ q80 2725804391339037374 +
        ((∫ t in leafRegion (toRect bounds_443), compactKernel t) +
          (block443RemainderRows.map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) := hprev
    _ ≤ q80 2725804391339037374 +
        (q80 N + (block443RemainderRows.map
          (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum) :=
      _root_.add_le_add le_rfl (_root_.add_le_add hblock le_rfl)
    _ = _ := by rw [← add_assoc, hsum]

end
end ImbalancedChen.P4AOriginalCompactBlock443Consumer

#print axioms ImbalancedChen.P4AOriginalCompactBlock443Consumer.block443Integral_eq_fixed_dfs_slice
#print axioms ImbalancedChen.P4AOriginalCompactBlock443Consumer.originalCompactThird_le_prefix18_block443_add_remainder
