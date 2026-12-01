import ImbalancedChen.P2OriginalSaving19RowNumerics
import ImbalancedChen.P2OriginalSaving19HigherMoments
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Shared original G19 row-to-integral supplier. The input is the exact
original finite row guard and original moment formulas; no analytic premise
or certificate claim is added. The concrete rows are checked separately. -/
namespace ImbalancedChen.P2OriginalSaving19DirectRowIntegral
open Set MeasureTheory
open scoped BigOperators
open P2OriginalThirdMinorantLogDictionarySourceOnly
open P2OriginalSaving19SourceMeasure P2OriginalSaving19SimplexMoments
open P2OriginalSaving19MomentFloorConsumer P2OriginalSaving19Archive
open P2OriginalSaving19Original28918 P2OriginalSaving19RowNumerics
open P2OriginalSaving19HigherMoments P2OriginalLogMomentQ96CheckerSourceOnly
noncomputable section
def realPoint (t : QPoint) : Point := fun j => (t j : ℝ)

theorem comparison_cast (t : QPoint) :
    (comparisonQ t : ℝ) = comparisonCap (realPoint t) := by
  norm_num [comparisonQ, comparisonCap, VariableEnvelope.A, realPoint]
  <;> ring

theorem new_cast (t : QPoint) : (newQ t : ℝ) = newCap (realPoint t) := by
  norm_num [newQ, newCap, selectedSum, VariableEnvelope.A, eta, realPoint]
  <;> ring

theorem third_cast (t : QPoint) : (thirdQ t : ℝ) = thirdMinorant (realPoint t) := by
  norm_num [thirdQ, thirdMinorant, VariableEnvelope.A, realPoint]
  <;> ring

theorem total_cast (t : QPoint) : (totalQ t : ℝ) = total (realPoint t) := by
  simp [totalQ, total, realPoint]

theorem gap_cast (t : QPoint) : (gapQ t : ℝ) = gap (realPoint t) := by
  simp only [gapQ, Rat.cast_sub, comparison_cast, new_cast, gap]

theorem factors_cast (t : QPoint) (j : Fin 10) :
    (factorsQ t j : ℝ) = factors (realPoint t) j := by
  fin_cases j <;>
    simp [factorsQ, factors, realPoint, Rat.cast_sub, comparison_cast, new_cast, total_cast]

theorem physical_cast {t : QPoint} (h : PhysicalQ t) : PhysicalRows (realPoint t) := by
  have castLE {a b : ℚ} (hab : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  rcases h with ⟨ho, h8, h3, hm, ha3, haR, haM, h1, hh3, hh5, hh7, hBR, hRM, hres⟩
  constructor
  · intro i j hij
    simpa [realPoint] using castLE (ho i j hij)
  · simpa [realPoint, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div] using castLE h8
  · simpa [realPoint, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div] using castLE h3
  · change (t 0 : ℝ) ≤ 25 / 128
    simpa [realPoint, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div] using castLE hm
  · change (t 1 : ℝ) + (t 2 : ℝ) ≤ 25 / 128
    simpa [realPoint, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div] using castLE ha3
  · change (t 0 : ℝ) + (t 3 : ℝ) ≤ 25 / 128
    simpa [realPoint, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div] using castLE haR
  · change (t 1 : ℝ) + (t 3 : ℝ) + (t 7 : ℝ) ≤ 25 / 128
    simpa [realPoint, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div] using castLE haM
  · rw [← third_cast]
    simpa [realPoint, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div] using castLE h1
  · rw [← third_cast]
    dsimp only [history3, realPoint]
    exact_mod_cast hh3
  · rw [← third_cast]
    dsimp only [history5, realPoint]
    exact_mod_cast hh5
  · rw [← third_cast]
    dsimp only [history7, realPoint]
    exact_mod_cast hh7
  · rw [← third_cast, ← comparison_cast]
    exact_mod_cast hBR
  · rw [← comparison_cast, ← new_cast]
    exact_mod_cast hRM
  · rw [← new_cast, ← total_cast]
    simpa [realPoint, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div] using castLE hres


def momentQOf (v : Fin 9 → QPoint) (g : GeometryRow) (j : Fin 10) (k : ℕ) : ℚ :=
  rationalMoment (fun i => gapQ (v i))
    (fun i => 1 - factorsQ (v i) j / topsOf g j) k

def edgeR (v : Fin 9 → QPoint) : Matrix (Fin 8) (Fin 8) ℝ :=
  (edgeOf v).map (algebraMap ℚ ℝ)
def edgeMap (v : Fin 9 → QPoint) : Point →L[ℝ] Point :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (edgeR v))

theorem edgeMap_det (v : Fin 9 → QPoint) : (edgeMap v).det = ((edgeOf v).det : ℝ) := by
  change LinearMap.det (Matrix.toLin' (edgeR v)) = _
  rw [LinearMap.det_toLin']
  exact ((algebraMap ℚ ℝ).map_det (edgeOf v)).symm

def linear (v : Fin 9 → QPoint) (hd : (edgeOf v).det ≠ 0) : Point ≃L[ℝ] Point :=
  (edgeMap v).toContinuousLinearEquivOfDetNeZero (by
    rw [edgeMap_det]
    exact_mod_cast hd)
def base (v : Fin 9 → QPoint) : Point := realPoint (v 0)

section
variable (v : Fin 9 → QPoint) (hd : (edgeOf v).det ≠ 0)
private theorem vertex_binding (i : Fin 9) : (P2OriginalSaving19SimplexMoments.vertices (linear v hd) (base v)) i = realPoint (v i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · ext k
    simp [P2OriginalSaving19SimplexMoments.vertices, base, linear, edgeMap,
      Matrix.toLin'_apply, edgeR, edgeOf, realPoint]

private theorem gaps_binding (i : Fin 9) : (gapQ (v i) : ℝ) = gap ((P2OriginalSaving19SimplexMoments.vertices (linear v hd) (base v)) i) := by
  rw [vertex_binding v hd]
  exact gap_cast _

private theorem factors_binding (i : Fin 9) (j : Fin 10) :
    (factorsQ (v i) j : ℝ) = factors ((P2OriginalSaving19SimplexMoments.vertices (linear v hd) (base v)) i) j := by
  rw [vertex_binding v hd]
  exact factors_cast _ _

private theorem gap_sum_binding : (gapSumOf v : ℝ) = gapTotal (P2OriginalSaving19SimplexMoments.vertices (linear v hd) (base v)) := by
  simp only [gapSumOf, Rat.cast_sum, gapTotal, gaps_binding v hd]

variable (g : GeometryRow) (guard : RowDataChecksFor v g)
include guard

private theorem volume_binding : (g.physicalVolume : ℝ) = physicalVolume (linear v hd) := by
  rw [guard.2.2.2.1]
  simp only [physicalVolume, jacobian, linear,
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero, edgeMap_det]
  push_cast
  rfl

private theorem mass_binding : (massOf g : ℝ) = physicalVolume (linear v hd) * gapTotal (P2OriginalSaving19SimplexMoments.vertices (linear v hd) (base v)) / 9 := by
  have hm := guard.2.2.2.2.1
  simp only [massOf, hm, Rat.cast_mul, Rat.cast_div, volume_binding v hd g guard, gap_sum_binding v hd]
  ring

private theorem means_binding (j : Fin 10) : (meansOf g j : ℝ) = factorMean (P2OriginalSaving19SimplexMoments.vertices (linear v hd) (base v)) j := by
  rw [guard.2.2.2.2.2.1 j]
  simp only [computedMeanOf, factorMean, Rat.cast_div, Rat.cast_add, Rat.cast_sum,
    Rat.cast_mul, gaps_binding v hd, factors_binding v hd, gap_sum_binding v hd]
  norm_num

private theorem tops_binding (j : Fin 10) : (topsOf g j : ℝ) = vertexTop (P2OriginalSaving19SimplexMoments.vertices (linear v hd) (base v)) j := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := guard.2.2.2.2.2.2.2.1 j
    rw [← hi, factors_binding v hd]
    exact factor_le_vertexTop _ i j
  · apply Finset.sup'_le
    intro i _
    rw [← factors_binding v hd]
    exact_mod_cast guard.2.2.2.2.2.2.1 i j

/-- The original moment interface, specialized only to a checked row. -/
def algebraicRow (hFirst : ∀ j, momentQOf v g j 1 = 1 - meansOf g j / topsOf g j) : AlgebraicMomentRow where
  linear := (linear v hd)
  base := (base v)
  physicalVertices := fun i => by
    rw [vertex_binding v hd]
    exact physical_cast (guard.2.1 i)
  positiveGapTotal := by
    rw [← gap_sum_binding v hd]
    exact_mod_cast guard.2.2.1
  massQ := massOf g
  meansQ := meansOf g
  topsQ := topsOf g
  momentsQ := momentQOf v g
  gapsQ := fun i => gapQ (v i)
  factorsQ := fun i j => factorsQ (v i) j
  massEncoding := mass_binding v hd g guard
  meansEncoding := means_binding v hd g guard
  topsEncoding := tops_binding v hd g guard
  gapsEncoding := gaps_binding v hd
  factorsEncoding := factors_binding v hd
  firstMomentEncoding := hFirst
  higherMomentEncoding := fun _ _ _ _ => rfl

/-- One proof for every original row. All premises are exact finite
checks, not assumed analytic estimates. -/
theorem floor_le_simplex_integral
    (hFirst : ∀ j, momentQOf v g j 1 = 1 - meansOf g j / topsOf g j)
    (q : ℤ) (hq : q = max (oldFloorQ96 (massOf g) (meansOf g))
      (newFloorQ96 (massOf g) (meansOf g) (momentQOf v g))) :
    (q : ℝ) / (2 : ℝ)^96 ≤ ∫ t in support (linear v hd) (base v), conservativeDensity t := by
  have h := algebraicRowFloor_sound (algebraicRow v hd g guard hFirst)
  have he : originalRowFloor (algebraicRow v hd g guard hFirst).toMomentRow = (q : ℚ) / (2 : ℚ)^96 := by
    change ((max (oldFloorQ96 (massOf g) (meansOf g))
      (newFloorQ96 (massOf g) (meansOf g) (momentQOf v g)) : ℤ) : ℚ) / (2 : ℚ)^96 = _
    rw [← hq]
  rw [he] at h
  change (((q : ℚ) / (2 : ℚ)^96 : ℚ) : ℝ) ≤ ∫ t in support (linear v hd) (base v), conservativeDensity t at h
  simpa [Rat.cast_div, Rat.cast_pow] using h
end
#print axioms floor_le_simplex_integral
end
end ImbalancedChen.P2OriginalSaving19DirectRowIntegral
