import ImbalancedChen.P2OriginalSaving19Direct00Moments
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Actual original G19 cell 00 simplex 0. Reuse the manuscript's existing
rational-to-physical encoding proof and its checked higher moment consumer.
No new numerical bound or integration hypothesis is introduced. -/
namespace ImbalancedChen.P2OriginalSaving19Direct00
open Set MeasureTheory
open scoped BigOperators
open P2OriginalThirdMinorantLogDictionarySourceOnly
open P2OriginalSaving19SourceMeasure
open P2OriginalSaving19SimplexMoments
open P2OriginalSaving19MomentFloorConsumer
open P2OriginalSaving19Original28918 P2OriginalSaving19RowNumerics
open P2OriginalSaving19HigherMoments P2OriginalLogMomentQ96CheckerSourceOnly
noncomputable section
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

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


def edgeR : Matrix (Fin 8) (Fin 8) ℝ :=
  (edgeOf vertices).map (algebraMap ℚ ℝ)
def edgeMap : Point →L[ℝ] Point :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' edgeR)

theorem edgeMap_det : edgeMap.det = ((edgeOf vertices).det : ℝ) := by
  change LinearMap.det (Matrix.toLin' edgeR) = _
  rw [LinearMap.det_toLin']
  exact ((algebraMap ℚ ℝ).map_det (edgeOf vertices)).symm

def linear : Point ≃L[ℝ] Point :=
  edgeMap.toContinuousLinearEquivOfDetNeZero (by
    rw [edgeMap_det]
    exact_mod_cast row_data_checks.1)
def base : Point := realPoint (vertices 0)

abbrev simplexVertices := P2OriginalSaving19SimplexMoments.vertices linear base

theorem vertex_binding (i : Fin 9) : simplexVertices i = realPoint (vertices i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · ext k
    simp [simplexVertices, P2OriginalSaving19SimplexMoments.vertices, base, linear, edgeMap,
      Matrix.toLin'_apply, Matrix.mulVec_single_one, edgeR, edgeOf, realPoint]

theorem gaps_binding (i : Fin 9) : (gapQ (vertices i) : ℝ) = gap (simplexVertices i) := by
  rw [vertex_binding]
  exact gap_cast _

theorem factors_binding (i : Fin 9) (j : Fin 10) :
    (factorsQ (vertices i) j : ℝ) = factors (simplexVertices i) j := by
  rw [vertex_binding]
  exact factors_cast _ _

theorem gap_sum_binding : (gapSumOf vertices : ℝ) = gapTotal simplexVertices := by
  simp only [gapSumOf, Rat.cast_sum, gapTotal, gaps_binding]

theorem volume_binding : (row.physicalVolume : ℝ) = physicalVolume linear := by
  rw [row_volume]
  simp only [physicalVolume, jacobian, linear,
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero, edgeMap_det]
  push_cast
  rfl

theorem mass_binding : (massOf row : ℝ) = physicalVolume linear * gapTotal simplexVertices / 9 := by
  have hm := row_data_checks.2.2.2.2.1
  simp only [massOf, hm, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, volume_binding, gap_sum_binding]
  ring

theorem means_binding (j : Fin 10) : (meansOf row j : ℝ) = factorMean simplexVertices j := by
  rw [row_data_checks.2.2.2.2.2.1 j]
  simp only [computedMeanOf, factorMean, Rat.cast_div, Rat.cast_add, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_natCast, gaps_binding, factors_binding, gap_sum_binding]
  norm_num

theorem tops_binding (j : Fin 10) : (topsOf row j : ℝ) = vertexTop simplexVertices j := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := row_data_checks.2.2.2.2.2.2.2.1 j
    rw [← hi, factors_binding]
    exact factor_le_vertexTop _ i j
  · apply Finset.sup'_le
    intro i _
    rw [← factors_binding]
    exact_mod_cast row_data_checks.2.2.2.2.2.2.1 i j

def algebraicRow : AlgebraicMomentRow where
  linear := linear
  base := base
  physicalVertices := fun i => by
    change PhysicalRows (simplexVertices i)
    rw [vertex_binding]
    exact physical_cast (row_data_checks.2.1 i)
  positiveGapTotal := by
    rw [← gap_sum_binding]
    exact_mod_cast row_data_checks.2.2.1
  massQ := massOf row
  meansQ := meansOf row
  topsQ := topsOf row
  momentsQ := momentQ
  gapsQ := fun i => gapQ (vertices i)
  factorsQ := fun i j => factorsQ (vertices i) j
  massEncoding := mass_binding
  meansEncoding := means_binding
  topsEncoding := tops_binding
  gapsEncoding := gaps_binding
  factorsEncoding := factors_binding
  firstMomentEncoding := firstMoment
  higherMomentEncoding := fun _ _ _ _ => rfl

/-- Exact published Q96 floor is a lower bound on the genuine integral
of the original kernel over the simplex with the nine original vertices. -/
theorem saved_floor_le_simplex_integral :
    (6729532351297 : ℝ) / (2 : ℝ)^96 ≤ ∫ t in support linear base, conservativeDensity t := by
  have h := algebraicRowFloor_sound algebraicRow
  have he : originalRowFloor algebraicRow.toMomentRow = (6729532351297 : ℚ) / (2 : ℚ)^96 := by
    change ((max (oldFloorQ96 (massOf row) (meansOf row))
      (newFloorQ96 (massOf row) (meansOf row) momentQ) : ℤ) : ℚ) / (2 : ℚ)^96 = _
    rw [← saved_q96]
    rfl
  rw [he] at h
  change (((6729532351297 : ℚ) / (2 : ℚ)^96 : ℚ) : ℝ) ≤ ∫ t in support linear base, conservativeDensity t at h
  simpa [Rat.cast_div, Rat.cast_pow] using h

#print axioms saved_floor_le_simplex_integral
end
end ImbalancedChen.P2OriginalSaving19Direct00
