import ImbalancedChen.P2OriginalSaving16Cell00Numerics
import ImbalancedChen.P2OriginalSaving19DirectRowIntegral

/-!
The original eight cell00 simplices, with the literal coordinates already
checked in Cell00Numerics, now instantiate the original G16 Jensen theorem.
The original 96 affine rows supply vertex membership. The neutral affine
map and determinant interface are reused from DirectRowIntegral; no G19
gap, density, finite row or integral endpoint is consumed.

This is an actual per-simplex integral statement. It asserts neither the
parsed archive equality nor within-cell non-overlap nor the full G16 bound.
-/
namespace ImbalancedChen.P2OriginalSaving16Cell00Integral

noncomputable section
open Set MeasureTheory
open scoped BigOperators
open P2OriginalAscendingEighthCapDictionary
open P2OriginalSaving16FourteenPhysicalAtlas
open P2OriginalSaving16CellOwnership
open P2OriginalSaving16JensenFloor
open P2OriginalSaving16OriginalArchive
open P2OriginalSaving16Cell00Numerics

namespace Affine
export P2OriginalSaving19DirectRowIntegral
  (realPoint edgeR edgeMap edgeMap_det linear base)
end Affine

def sourceCell : Cell := .inl 0

/-- The original rational affine evaluation, with the original row order. -/
def evalQ (a : Fin 9 → ℚ) (x : QPoint) : ℚ :=
  a 0 + ∑ j : Fin 8, a j.succ * x j

/-- Same deterministic center as the original archive candidate: the
average of the nine vertices of its first nondegenerate simplex. -/
def interiorCandidate : QPoint := fun j =>
  (∑ k : Fin 9, rowVertices 0 k j) / 9

theorem original_strict_center : ∀ k : Fin 96,
    0 < evalQ (rows sourceCell k).2 interiorCandidate := by
  decide +kernel

theorem original_vertices_all96 : ∀ (v : Fin 16) (k : Fin 96),
    0 ≤ evalQ (rows sourceCell k).2 (point literalCell v.val) := by
  decide +kernel

theorem evalQ_cast (a : Fin 9 → ℚ) (x : QPoint) :
    evalRow a (Affine.realPoint x) = (evalQ a x : ℝ) := by
  simp [evalRow, P4AOriginalSeed7Unequal15Literal.evalAffine,
    Affine.realPoint, evalQ, Rat.cast_sum, Rat.cast_add, Rat.cast_mul]

theorem original_vertex_mem_closure (v : Fin 16) :
    Affine.realPoint (point literalCell v.val) ∈ closure (cell sourceCell) := by
  apply closedRows_mem_closure sourceCell (Affine.realPoint interiorCandidate)
  · intro k
    rw [evalQ_cast]
    exact_mod_cast original_strict_center k
  · intro k
    rw [evalQ_cast]
    exact_mod_cast original_vertices_all96 v k

theorem row_det_ne_zero (s : Fin 8) :
    (P2OriginalSaving19RowNumerics.edgeOf (rowVertices s)).det ≠ 0 :=
  (P2OriginalSaving19RowCertificate.lu_sound (rowVertices s)
    (certificate s) (original_lu_checked s)).1

def rowMap (s : Fin 8) : Point ≃L[ℝ] Point :=
  Affine.linear (rowVertices s) (row_det_ne_zero s)

def rowBase (s : Fin 8) : Point := Affine.base (rowVertices s)

def rowSupport (s : Fin 8) : Set Point := Bary.support (rowMap s) (rowBase s)

/-- The existing map's column convention preserves all nine ordered
original physical vertices. -/
theorem row_vertices (s : Fin 8) :
    Bary.vertices (rowMap s) (rowBase s) =
      fun i => Affine.realPoint (rowVertices s i) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · ext k
    simp [Bary.vertices, rowBase, rowMap, Affine.base, Affine.linear,
      Affine.edgeMap, Matrix.toLin'_apply, Affine.edgeR,
      P2OriginalSaving19RowNumerics.edgeOf, Affine.realPoint]

theorem row_vertex_mem_closure (s : Fin 8) (k : Fin 9) :
    Affine.realPoint (rowVertices s k) ∈ closure (cell sourceCell) := by
  have h := literal_simplex_operations s
  rcases h with ⟨_, _, hids, _⟩
  exact original_vertex_mem_closure
    ⟨literalRows[s].vertexIds.getD k.val 0, hids k⟩

theorem rowSupport_subset_closure (s : Fin 8) :
    rowSupport s ⊆ closure (cell sourceCell) := by
  apply support_subset_closure
  intro k
  rw [row_vertices]
  exact row_vertex_mem_closure s k

theorem gapQ_cast (x : QPoint) : (gapQ x : ℝ) = gap (Affine.realPoint x) := by
  norm_num [gapQ, capQ, comparisonQ, gap, ascendingCap,
    P2OriginalAscendingEighthCapDictionary.R, VariableEnvelope.C,
    VariableEnvelope.A, selectedSum, eta, d, Affine.realPoint]

theorem factorsQ_cast (x : QPoint) (j : Fin 10) :
    (factorsQ x j : ℝ) = factors (Affine.realPoint x) j := by
  fin_cases j <;>
    norm_num [factorsQ, comparisonQ, capQ, factors,
      P2OriginalAscendingEighthCapDictionary.R, d,
      P2OriginalAscendingEighthCapDictionary.S, ascendingCap,
      VariableEnvelope.C, VariableEnvelope.A, selectedSum, eta, Affine.realPoint]

theorem gapTotalQ_cast (v : Fin 9 → QPoint) :
    (gapTotalQ v : ℝ) = gapTotal (fun i => Affine.realPoint (v i)) := by
  simp [gapTotalQ, gapTotal, gapQ_cast]

theorem meansQ_cast (v : Fin 9 → QPoint) (j : Fin 10) :
    (meansQ v j : ℝ) = factorMean (fun i => Affine.realPoint (v i)) j := by
  simp [meansQ, factorMean, gapTotalQ_cast, gapQ_cast, factorsQ_cast]

theorem row_volume_cast (s : Fin 8) :
    (physicalVolumeQ (rowVertices s) : ℝ) = Bary.physicalVolume (rowMap s) := by
  have ht : P2OriginalSaving19RowNumerics.edgeOf (rowVertices s) =
      (edgeMatrix (rowVertices s)).transpose := rfl
  simp only [physicalVolumeQ, Bary.physicalVolume, Bary.jacobian, rowMap,
    Affine.linear, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero,
    Affine.edgeMap_det, ht, Matrix.det_transpose,
    Rat.cast_div, Rat.cast_abs, Rat.cast_natCast]

theorem row_jensen_cast (s : Fin 8) :
    (jensenQ (rowVertices s) : ℝ) =
      4 * Bary.physicalVolume (rowMap s) *
        (gapTotal (Bary.vertices (rowMap s) (rowBase s)) / 9) /
          ∏ j : Fin 10, factorMean (Bary.vertices (rowMap s) (rowBase s)) j := by
  rw [row_vertices]
  simp [jensenQ, row_volume_cast, gapTotalQ_cast, meansQ_cast]

theorem original_row_q96 (s : Fin 8) :
    (q96Floor (jensenQ (rowVertices s)) : ℝ) / (2 : ℝ) ^ 96 ≤
      ∫ t in rowSupport s, sourceDensity t := by
  apply original_simplex_q96 sourceCell (rowMap s) (rowBase s)
  · intro k
    rw [row_vertices]
    exact row_vertex_mem_closure s k
  · rw [row_vertices, ← gapTotalQ_cast]
    have h := (literal_simplex_operations s).2.2.2.2.1
    exact_mod_cast h
  · exact row_jensen_cast s

/-- The original eight floors bound the sum of these eight actual
simplex integrals. No assertion of disjointness is hidden in this sum. -/
theorem cell00_floor_le_sum_simplex_integrals :
    (13236428172062120 : ℝ) / (2 : ℝ) ^ 96 ≤
      ∑ s : Fin 8, ∫ t in rowSupport s, sourceDensity t := by
  have hsum : (∑ s : Fin 8, q96Floor (jensenQ (rowVertices s))) =
      13236428172062120 := literal_q96_aggregate
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) hsum
  have hleft : (13236428172062120 : ℝ) / (2 : ℝ) ^ 96 =
      ∑ s : Fin 8, (q96Floor (jensenQ (rowVertices s)) : ℝ) /
        (2 : ℝ) ^ 96 := by
    rw [← Finset.sum_div]
    congr 1
    simpa only [Int.cast_sum, Int.cast_ofNat] using hcast.symm
  rw [hleft]
  exact Finset.sum_le_sum (fun s _ => original_row_q96 s)

end
end ImbalancedChen.P2OriginalSaving16Cell00Integral

#print axioms ImbalancedChen.P2OriginalSaving16Cell00Integral.original_vertices_all96
#print axioms ImbalancedChen.P2OriginalSaving16Cell00Integral.original_vertex_mem_closure
#print axioms ImbalancedChen.P2OriginalSaving16Cell00Integral.original_row_q96
#print axioms ImbalancedChen.P2OriginalSaving16Cell00Integral.cell00_floor_le_sum_simplex_integrals
