import ImbalancedChen.P4AOriginalCompactConcretePartition
import ImbalancedChen.P2OriginalCompactPrimitive2DPrefix6D10

/-!
F031 only: the original subtree ref4 consists of source rows 0 through 5.
The five original split constructors below certify that this precise prefix
is the original compact region with x <= 849/25600. The remaining 11,302
DFS terms stay as actual integrals. No new numerical grid is introduced.
-/
namespace ImbalancedChen.P4AOriginalCompactPrefix6Split

noncomputable section
open Set MeasureTheory
open OriginalThirdCompactPartitionSourceOnly
open OriginalThirdFiniteReserveSourceOnly
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DPrefix6D10
open P4AOriginalCompactPartitionGeometry
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition

/-- The exact original ref4 subtree, with its five original cut integers. -/
def prefix6Tree : ClosedCutTree :=
  .split 0 17380147200
    (.split 0 12716605440 .leaf (.split 1 12716605440 .leaf .leaf))
    (.split 1 17380147200 (.split 1 12716605440 .leaf .leaf) .leaf)

def prefix6Bounds : Bounds :=
  ⟨8053063680, 26707230720, 8053063680, 26707230720⟩

/-- Literal original XY rows; the previously accepted first row is retained. -/
def prefix6Rows : List Bounds := [
  ⟨8053063680, 12716605440, 8053063680, 12716605440⟩,
  ⟨12716605440, 17380147200, 8053063680, 12716605440⟩,
  ⟨12716605440, 17380147200, 12716605440, 17380147200⟩,
  ⟨17380147200, 26707230720, 8053063680, 12716605440⟩,
  ⟨17380147200, 26707230720, 12716605440, 17380147200⟩,
  ⟨17380147200, 26707230720, 17380147200, 26707230720⟩]

theorem prefix6_xyCuts : xyCuts prefix6Tree = true := by decide

theorem prefix6_pathBounds :
    pathBounds prefix6Tree prefix6Bounds = prefix6Rows := by decide

/-- Only the original left spine and its first six list constructors reduce. -/
theorem fixedRows_take6 : fixedRows.take 6 = prefix6Rows := by rfl

theorem fixedRows_eq_prefix6_append_drop6 :
    fixedRows = prefix6Rows ++ fixedRows.drop 6 := by
  simpa only [fixedRows_take6] using (List.take_append_drop 6 fixedRows).symm

theorem fixedRows_drop6_length : (fixedRows.drop 6).length = 11302 := by
  rw [List.length_drop, fixedRows_length]

theorem prefix6_bounds_region : regionBounds prefix6Bounds = leafRegion prefix6 := by
  ext t
  norm_num [regionBounds, xyRegion, coord, coordinateDenominator,
    prefix6Bounds, leafRegion, prefix6]

/-- The other coordinate bounds follow from the original ordering and z cut. -/
theorem prefix6_region_eq_xcut :
    leafRegion prefix6 =
      compactRegion ∩ {t : Point | t 0 ≤ (849 / 25600 : ℝ)} := by
  ext t
  change
    (t ∈ compactRegion ∧
      ((prefix6.x0 : ℝ) ≤ t 0 ∧ t 0 ≤ (prefix6.x1 : ℝ)) ∧
      ((prefix6.y0 : ℝ) ≤ t 1 ∧ t 1 ≤ (prefix6.y1 : ℝ))) ↔
    (t ∈ compactRegion ∧ t 0 ≤ (849 / 25600 : ℝ))
  norm_num [prefix6]
  intro ht
  constructor
  · rintro ⟨hx, _hy⟩
    exact hx.2
  · intro hx
    have hcut : (1 / 100 : ℝ) ≤ t 2 := ht.2
    have hzy : t 2 ≤ t 1 := ht.1.1.2.2.1
    have hyx : t 1 ≤ t 0 := ht.1.1.2.2.2.1
    exact ⟨⟨hcut.trans (hzy.trans hyx), hx⟩,
      ⟨hcut.trans hzy, hyx.trans hx⟩⟩

theorem prefix6_closedLeaves :
    closedLeaves prefix6Tree (leafRegion prefix6) =
      prefix6Rows.map (fun b => leafRegion (toRect b)) := by
  have hleaves := closedLeaves_eq_map_pathBounds
    prefix6Tree prefix6Bounds prefix6_xyCuts
  rw [prefix6_bounds_region, prefix6_pathBounds] at hleaves
  have hregion : regionBounds = fun b : Bounds => leafRegion (toRect b) :=
    funext regionBounds_eq_leafRegion_toRect
  rw [hregion] at hleaves
  exact hleaves

/-- Exact integral over all six original regions, with closed faces handled
by the already accepted original tree aggregation theorem. -/
theorem prefix6Integral_eq_fixed_dfs_take6 :
    (∫ t in leafRegion prefix6, compactKernel t) =
      ((fixedRows.take 6).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hs : MeasurableSet (leafRegion prefix6) := by
    rw [prefix6_region]
    exact measurableSet_compactRegion.inter measurableSet_Icc
  rw [fixedRows_take6]
  simpa only [prefix6_closedLeaves, List.map_map, Function.comp_def] using
    integral_eq_sum_closedLeaves prefix6Tree hs (fun _ ht => ht.1)

/-- The original whole integral loses exactly six DFS terms, not an estimate
of their difference, when the actual prefix integral is grouped. -/
theorem originalCompactThird_eq_prefix6_add_fixed_dfs_drop6 :
    originalCompactThirdCorrection =
      (∫ t in leafRegion prefix6, compactKernel t) +
        ((fixedRows.drop 6).map
          (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  have hsplit := congrArg
    (fun rows : List Bounds =>
      (rows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
    fixedRows_eq_prefix6_append_drop6
  simp only [List.map_append, List.sum_append] at hsplit
  have hprefix := prefix6Integral_eq_fixed_dfs_take6
  rw [fixedRows_take6] at hprefix
  exact originalCompactThird_eq_fixed_dfs_integrals.trans
    (hsplit.trans (congrArg
      (fun value : ℝ => value + ((fixedRows.drop 6).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum)
      hprefix.symm))

def prefix6RemainderRegion : Set Point :=
  compactRegion ∩ {t : Point | (849 / 25600 : ℝ) ≤ t 0}

theorem originalCompactThird_eq_prefix6_add_remainder :
    originalCompactThirdCorrection =
      (∫ t in leafRegion prefix6, compactKernel t) +
        (∫ t in prefix6RemainderRegion, compactKernel t) := by
  calc
    originalCompactThirdCorrection = ∫ t in compactRegion, compactKernel t :=
      OriginalThirdCompactEndpointSourceOnly.originalCompactThirdCorrection_eq_literal_closed_compact
    _ = _ := by
      have hsplit := compact_integral_closed_split
        measurableSet_compactRegion (fun _ ht => ht) 0 (849 / 25600 : ℝ)
      rw [← prefix6_region_eq_xcut] at hsplit
      exact hsplit

theorem prefix6Remainder_eq_fixed_dfs_drop6 :
    (∫ t in prefix6RemainderRegion, compactKernel t) =
      ((fixedRows.drop 6).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  exact _root_.add_left_cancel
    (originalCompactThird_eq_prefix6_add_remainder.symm.trans
      originalCompactThird_eq_prefix6_add_fixed_dfs_drop6)

/-- Consume the new bounded D10 prefix certificate once. Every other original
leaf remains present as its actual integral. -/
theorem originalCompactThird_le_prefix6_add_fixed_dfs_drop6 :
    originalCompactThirdCorrection ≤ q80 211501668934407565 +
      ((fixedRows.drop 6).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  rw [originalCompactThird_eq_prefix6_add_fixed_dfs_drop6]
  exact _root_.add_le_add originalPrefix6_numeric le_rfl

end
end ImbalancedChen.P4AOriginalCompactPrefix6Split
