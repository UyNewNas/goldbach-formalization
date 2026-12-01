import ImbalancedChen.P2OriginalSaving19Direct01GateChecks
import ImbalancedChen.P2OriginalSaving19GateProper
import ImbalancedChen.AffinePrimeGates

/-! G19 actual cell 01: the original 40 vertices and the original 144
ordered simplex records. Shared physical and closed-gate checks.
No claim of pairwise disjointness or full integral sum is made here. -/
namespace ImbalancedChen.P2OriginalSaving19Direct01CellGate
open Set MeasureTheory
open scoped BigOperators
open P2OriginalSaving19Original28918 P2OriginalSaving19RowNumerics
open P2OriginalSaving19DirectRowIntegral P2OriginalSaving19SimplexMoments
open P2OriginalThirdMinorantLogDictionarySourceOnly
open OriginalAscendingThirteenCellOwnership OriginalAscendingThirteenLiteralAffineRows
open OriginalAscendingThirteenExportOwnershipJoin
open OriginalDescendingFifteenLiteralAffineRows (evaluateCoefficients)
open P2OriginalSaving19GateProper
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

open P2OriginalSaving19Direct01VertexBank

open P2OriginalSaving19Direct01GateChecks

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

def sourceWalls : Set Point :=
  ⋃ j : Fin 97, {x | evaluateCoefficients (exportedCoefficients 1 j) x = 0}

theorem sourceWalls_null : volume sourceWalls = 0 := by
  apply measure_iUnion_null
  intro j
  let a := exportedCoefficients 1 j
  obtain ⟨k, hk⟩ := original_gate_normals_nonzero 1 j
  have hn : linearPart a ≠ 0 := by
    intro h
    have he := congrArg (fun L : Point →L[ℝ] ℝ => L (Pi.single k 1)) h
    have hv : linearPart a (Pi.single k 1) = (a k.succ : ℝ) := by
      simp [linearPart, Pi.single_apply]
    rw [hv] at he
    have hzero : (a k.succ : ℝ) = 0 := by simpa using he
    exact hk (by exact_mod_cast hzero)
  change volume {x | evaluateCoefficients a x = 0} = 0
  have hs : {x | evaluateCoefficients a x = 0} =
      {x | linearPart a x = -(a 0 : ℝ)} := by
    ext x
    simp only [mem_setOf_eq, eval_eq_affine]
    constructor <;> intro hx <;> linarith
  rw [hs]
  exact affinePrimeWall_volume_zero (linearPart a) hn _

private theorem real_vertex (r : Fin 144) (hd : (edgeOf (rowVertices r)).det ≠ 0) (i : Fin 9) :
    P2OriginalSaving19SimplexMoments.vertices (linear (rowVertices r) hd) (base (rowVertices r)) i =
      realPoint (rowVertices r i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · ext k
    simp [P2OriginalSaving19SimplexMoments.vertices, base, linear, edgeMap,
      Matrix.toLin'_apply, edgeR, edgeOf, realPoint]

/-- All 144 original simplex supports are contained in their actual
strict source cell away from the common null walls. Nondegeneracy
is supplied by the independently checked row determinant. -/
theorem support_off_walls_in_cell (r : Fin 144) (hd : (edgeOf (rowVertices r)).det ≠ 0) :
    support (linear (rowVertices r) hd) (base (rowVertices r)) \ sourceWalls ⊆
      cell (1 : Fin 13) := by
  rintro x ⟨hx, hw⟩
  apply (strictExportedRows_iff_StrictRows 1 x).mp
  intro j
  have hge : 0 ≤ evaluateCoefficients (exportedCoefficients 1 j) x := by
    obtain ⟨y, hy, rfl⟩ := hx
    change 0 ≤ evaluateCoefficients (exportedCoefficients 1 j) (base (rowVertices r) + linear (rowVertices r) hd y)
    rw [← vertices_interpolate, eval_interpolate]
    unfold interpolate
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg (bary_nonneg hy k)
    change 0 ≤ evaluateCoefficients (exportedCoefficients 1 j) (P2OriginalSaving19SimplexMoments.vertices (linear (rowVertices r) hd) (base (rowVertices r)) k)
    rw [real_vertex r hd k, eval_cast]
    change (0 : ℝ) ≤ (evalQ (exportedCoefficients 1 j) (vertexBank (rowIds r k)) : ℝ)
    exact_mod_cast all_closed_gates (rowIds r k) j
  have hne : evaluateCoefficients (exportedCoefficients 1 j) x ≠ 0 :=
    fun he => hw (mem_iUnion.mpr ⟨j, he⟩)
  exact lt_of_le_of_ne hge (Ne.symm hne)

#print axioms all_physical
#print axioms all_closed_gates
#print axioms sourceWalls_null
#print axioms support_off_walls_in_cell
end
end ImbalancedChen.P2OriginalSaving19Direct01CellGate
