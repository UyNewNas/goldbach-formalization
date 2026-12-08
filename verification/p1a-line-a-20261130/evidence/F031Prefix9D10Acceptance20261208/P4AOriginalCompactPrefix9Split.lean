import ImbalancedChen.P4AOriginalCompactPrefix6Split
import ImbalancedChen.P2OriginalCompactPrimitive2DNext3D10

/-!
F031 only. The original ref6 subtree is the next three DFS rows, whose
source IDs are 7, 8, 9. Its two original y cuts are kept literally below.
The already accepted prefix6 is consumed once, followed by this actual
three-row integral. All 11,299 remaining DFS integrals are retained.
The nine-row prefix is not asserted to be a single x-cut region.
-/
namespace ImbalancedChen.P4AOriginalCompactPrefix9Split

noncomputable section
open Set MeasureTheory
open OriginalThirdCompactPartitionSourceOnly
open OriginalThirdFiniteReserveSourceOnly
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DPrefix6D10
open P2OriginalCompactPrimitive2DNext3D10
open P4AOriginalCompactPartitionGeometry
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P4AOriginalCompactPrefix6Split

/-- The two original y cuts in ref6; no additional subdivision is made. -/
def next3Tree : ClosedCutTree :=
  .split 1 17380147200 (.split 1 12716605440 .leaf .leaf) .leaf

def next3Bounds : Bounds :=
  ⟨26707230720, 45361397760, 8053063680, 26707230720⟩

/-- Literal original XY rows at DFS positions 6, 7, 8 (zero based). -/
def next3Rows : List Bounds := [
  ⟨26707230720, 45361397760, 8053063680, 12716605440⟩,
  ⟨26707230720, 45361397760, 12716605440, 17380147200⟩,
  ⟨26707230720, 45361397760, 17380147200, 26707230720⟩]

theorem next3_xyCuts : xyCuts next3Tree = true := by decide

theorem next3_pathBounds :
    pathBounds next3Tree next3Bounds = next3Rows := by decide

/-- Reduction uses only the original left spine and its first nine entries. -/
theorem fixedRows_drop6_take3 :
    (fixedRows.drop 6).take 3 = next3Rows := by rfl

theorem fixedRows_take9 :
    fixedRows.take 9 = prefix6Rows ++ next3Rows := by rfl

/-- An exact list decomposition, prior to applying any numerical estimate. -/
theorem fixedRows_drop6_eq_next3_append_drop9 :
    fixedRows.drop 6 = next3Rows ++ fixedRows.drop 9 := by rfl

theorem fixedRows_drop9_length : (fixedRows.drop 9).length = 11299 := by
  rw [List.length_drop, fixedRows_length]

theorem next3_bounds_region : regionBounds next3Bounds = leafRegion next3 := by
  ext t
  norm_num [regionBounds, xyRegion, coord, coordinateDenominator,
    next3Bounds, leafRegion, next3]

theorem next3_closedLeaves :
    closedLeaves next3Tree (leafRegion next3) =
      next3Rows.map (fun b => leafRegion (toRect b)) := by
  have hleaves := closedLeaves_eq_map_pathBounds
    next3Tree next3Bounds next3_xyCuts
  rw [next3_bounds_region, next3_pathBounds] at hleaves
  have hregion : regionBounds = fun b : Bounds => leafRegion (toRect b) :=
    funext regionBounds_eq_leafRegion_toRect
  rw [hregion] at hleaves
  exact hleaves

/-- The actual ref6 integral equals exactly the next three fixed DFS terms. -/
theorem next3Integral_eq_fixed_dfs_slice :
    (∫ t in leafRegion next3, compactKernel t) =
      (((fixedRows.drop 6).take 3).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hs : MeasurableSet (leafRegion next3) := by
    rw [next3_region]
    exact measurableSet_compactRegion.inter measurableSet_Icc
  rw [fixedRows_drop6_take3]
  simpa only [next3_closedLeaves, List.map_map, Function.comp_def] using
    integral_eq_sum_closedLeaves next3Tree hs (fun _ ht => ht.1)

/-- Two actual grouped integrals, identified with the original first nine
DFS terms. Source row 6 is not among these terms. -/
theorem prefix9Integral_eq_fixed_dfs_take9 :
    (∫ t in leafRegion prefix6, compactKernel t) +
      (∫ t in leafRegion next3, compactKernel t) =
        ((fixedRows.take 9).map
          (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [fixedRows_take9, List.map_append, List.sum_append]
  have h6 := prefix6Integral_eq_fixed_dfs_take6
  rw [fixedRows_take6] at h6
  have h3 := next3Integral_eq_fixed_dfs_slice
  rw [fixedRows_drop6_take3] at h3
  exact congrArg₂ (fun a b : ℝ => a + b) h6 h3

/-- The previous actual remainder splits into the ref6 integral and the
untouched fixed DFS tail. Only an exact equality is used here. -/
theorem prefix6Remainder_eq_next3_add_fixed_dfs_drop9 :
    (∫ t in prefix6RemainderRegion, compactKernel t) =
      (∫ t in leafRegion next3, compactKernel t) +
        ((fixedRows.drop 9).map
          (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [prefix6Remainder_eq_fixed_dfs_drop6]
  have hsplit := congrArg
    (fun rows : List Bounds =>
      (rows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    fixedRows_drop6_eq_next3_append_drop9
  simp only [List.map_append, List.sum_append] at hsplit
  have h3 := next3Integral_eq_fixed_dfs_slice
  rw [fixedRows_drop6_take3] at h3
  exact hsplit.trans (congrArg
    (fun value : ℝ => value + ((fixedRows.drop 9).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    h3.symm)

/-- Exact whole-integral equality. Neither an upper-bound subtraction nor
an unproved estimate of the remaining 11,299 terms is used. -/
theorem originalCompactThird_eq_prefix9_add_fixed_dfs_drop9 :
    originalCompactThirdCorrection =
      ((∫ t in leafRegion prefix6, compactKernel t) +
        (∫ t in leafRegion next3, compactKernel t)) +
          ((fixedRows.drop 9).map
            (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [originalCompactThird_eq_prefix6_add_remainder,
    prefix6Remainder_eq_next3_add_fixed_dfs_drop9]
  exact (add_assoc _ _ _).symm

/-- Consume each accepted grouped numerical certificate once, keeping all
remaining original terms as actual integrals. -/
theorem originalCompactThird_le_prefix9_add_fixed_dfs_drop9 :
    originalCompactThirdCorrection ≤ q80 398406129132453894 +
      ((fixedRows.drop 9).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [originalCompactThird_eq_prefix9_add_fixed_dfs_drop9]
  have hboth := _root_.add_le_add originalPrefix6_numeric originalNext3_numeric
  have hsum : q80 211501668934407565 + q80 186904460198046329 =
      q80 398406129132453894 := by norm_num [q80]
  rw [hsum] at hboth
  exact _root_.add_le_add hboth le_rfl

end
end ImbalancedChen.P4AOriginalCompactPrefix9Split
