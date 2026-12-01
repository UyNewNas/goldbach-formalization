import ImbalancedChen.P2OriginalSaving19Direct01LiftChecks
import ImbalancedChen.P2OriginalSaving19Direct01CellGate

/-! Original G19 cell 01: exact max-pulling supporting planes from the
original vertices imply pairwise null overlap. This is the separating-wall
argument of P2OriginalSaving19PullingOwnership with a concrete common lift,
not a new coverage or disjointness assumption. -/
namespace ImbalancedChen.P2OriginalSaving19Direct01Overlap
open Set MeasureTheory
open scoped BigOperators
open P2OriginalSaving19Original28918 P2OriginalSaving19RowNumerics
open P2OriginalSaving19DirectRowIntegral P2OriginalSaving19SimplexMoments
open P2OriginalThirdMinorantLogDictionarySourceOnly
open OriginalDescendingFifteenLiteralAffineRows (evaluateCoefficients)
open P2OriginalSaving19Direct01VertexBank P2OriginalSaving19Direct01LiftChecks
noncomputable section
private theorem eval_cast (a : Fin 9 → ℚ) (x : QPoint) :
    evaluateCoefficients a (realPoint x) = (evalQ a x : ℝ) := by
  simp [evalQ, evaluateCoefficients, realPoint]

private theorem eval_interpolate (a : Fin 9 → ℚ) (v : Fin 9 → Point) (x : Point) :
    evaluateCoefficients a (pointInterpolate v x) =
      interpolate (fun k => evaluateCoefficients a (v k)) x := by
  simp only [evaluateCoefficients, pointInterpolate_apply]
  rw [interpolate_add, interpolate_const, interpolate_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [interpolate, Finset.mul_sum, mul_assoc, mul_left_comm]

private def linearPart (a : Fin 9 → ℚ) : Point →L[ℝ] ℝ :=
  ∑ j : Fin 8, (a j.succ : ℝ) • ContinuousLinearMap.proj j

private theorem eval_eq_affine (a : Fin 9 → ℚ) (x : Point) :
    evaluateCoefficients a x = (a 0 : ℝ) + linearPart a x := by
  simp [evaluateCoefficients, linearPart]

private theorem real_vertex (r : Fin 144) (hd : (edgeOf (rowVertices r)).det ≠ 0) (i : Fin 9) :
    P2OriginalSaving19SimplexMoments.vertices (linear (rowVertices r) hd) (base (rowVertices r)) i =
      realPoint (rowVertices r i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · ext k
    simp [P2OriginalSaving19SimplexMoments.vertices, base, linear, edgeMap,
      Matrix.toLin'_apply, edgeR, edgeOf, realPoint]


private theorem lift_below_vertex (r s : Fin 144)
    (hs : (edgeOf (rowVertices s)).det ≠ 0) (k : Fin 9) :
    evaluateCoefficients (planeQ r)
      (P2OriginalSaving19SimplexMoments.vertices (linear (rowVertices s) hs) (base (rowVertices s)) k) ≤
    evaluateCoefficients (planeQ s)
      (P2OriginalSaving19SimplexMoments.vertices (linear (rowVertices s) hs) (base (rowVertices s)) k) := by
  rw [real_vertex s hs k, eval_cast, eval_cast, own_vertex_lift]
  exact_mod_cast all_vertex_lift r (rowIds s k)

def actualSupport (r : Fin 144) (hd : (edgeOf (rowVertices r)).det ≠ 0) : Set Point :=
  support (linear (rowVertices r) hd) (base (rowVertices r))

private theorem lift_below_on_support (r s : Fin 144)
    (hs : (edgeOf (rowVertices s)).det ≠ 0) {x : Point}
    (hx : x ∈ actualSupport s hs) :
    evaluateCoefficients (planeQ r) x ≤ evaluateCoefficients (planeQ s) x := by
  obtain ⟨y, hy, rfl⟩ := hx
  change evaluateCoefficients (planeQ r) (base (rowVertices s) + linear (rowVertices s) hs y) ≤
    evaluateCoefficients (planeQ s) (base (rowVertices s) + linear (rowVertices s) hs y)
  rw [← vertices_interpolate, eval_interpolate, eval_interpolate]
  unfold interpolate
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (bary_nonneg hy k)
  exact lift_below_vertex r s hs k

def separatingRow (r s : Fin 144) : Fin 9 → ℚ := planeQ r - planeQ s

private theorem eval_sub (a b : Fin 9 → ℚ) (x : Point) :
    evaluateCoefficients (a - b) x =
      evaluateCoefficients a x - evaluateCoefficients b x := by
  simp [evaluateCoefficients, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem separating_nonzero (r s : Fin 144) (hrs : r ≠ s) :
    ∃ x : Point, evaluateCoefficients (separatingRow r s) x ≠ 0 := by
  refine ⟨realPoint testPointQ, ?_⟩
  rw [separatingRow, eval_sub, eval_cast, eval_cast, sub_ne_zero]
  have h : testValue r ≠ testValue s := fun e => hrs (testValue_injective e)
  change (testValue r : ℝ) ≠ (testValue s : ℝ)
  exact_mod_cast h

private theorem affine_zero_volume (a : Fin 9 → ℚ)
    (h : ∃ x : Point, evaluateCoefficients a x ≠ 0) :
    volume {x | evaluateCoefficients a x = 0} = 0 := by
  by_cases hL : linearPart a = 0
  · obtain ⟨x, hx⟩ := h
    have hc : (a 0 : ℝ) ≠ 0 := by simpa [eval_eq_affine, hL] using hx
    have he : {x : Point | evaluateCoefficients a x = 0} = ∅ := by
      ext y
      simp [eval_eq_affine, hL, hc]
    rw [he, measure_empty]
  · have he : {x | evaluateCoefficients a x = 0} = {x | linearPart a x = -(a 0 : ℝ)} := by
      ext x
      simp only [Set.mem_setOf_eq, eval_eq_affine]
      constructor <;> intro hx <;> linarith
    rw [he]
    exact affinePrimeWall_volume_zero (linearPart a) hL _

theorem intersection_on_separating_wall (r s : Fin 144)
    (hr : (edgeOf (rowVertices r)).det ≠ 0)
    (hs : (edgeOf (rowVertices s)).det ≠ 0) :
    actualSupport r hr ∩ actualSupport s hs ⊆
      {x | evaluateCoefficients (separatingRow r s) x = 0} := by
  rintro x ⟨hx, hy⟩
  change evaluateCoefficients (separatingRow r s) x = 0
  rw [separatingRow, eval_sub]
  exact sub_eq_zero.mpr (le_antisymm
    (lift_below_on_support r s hs hy) (lift_below_on_support s r hr hx))

/-- Original 144 row supports are pairwise disjoint modulo volume-null
sets whenever their separately checked determinants are nonzero. -/
theorem within_cell_null_overlap (r s : Fin 144) (hrs : r ≠ s)
    (hr : (edgeOf (rowVertices r)).det ≠ 0)
    (hs : (edgeOf (rowVertices s)).det ≠ 0) :
    volume (actualSupport r hr ∩ actualSupport s hs) = 0 :=
  measure_mono_null (intersection_on_separating_wall r s hr hs)
    (affine_zero_volume (separatingRow r s) (separating_nonzero r s hrs))

#print axioms within_cell_null_overlap
end
end ImbalancedChen.P2OriginalSaving19Direct01Overlap
