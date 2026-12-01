import ImbalancedChen.P2OriginalSaving19FastMoment
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Original G19 row certificate checker, shared by all 13 cells.
All analytic conclusions are derived from kernel-checked finite guards.
The producer is not a source of mathematical assumptions. -/
namespace ImbalancedChen.P2OriginalSaving19RowCertificate
open P2OriginalSaving19Archive P2OriginalSaving19Original28918
open P2OriginalSaving19RowNumerics P2OriginalSaving19DirectRowIntegral
open P2OriginalSaving19FastMoment P2OriginalLogMomentQ96CheckerSourceOnly
open P2OriginalSaving19SimplexMoments P2OriginalThirdMinorantLogDictionarySourceOnly
open P2OriginalSaving19SourceMeasure
open scoped BigOperators
open Set MeasureTheory

structure Certificate where
  geometry : GeometryRow
  perm : Fin 8 → Fin 8
  lower : Matrix (Fin 8) (Fin 8) ℚ
  upper : Matrix (Fin 8) (Fin 8) ℚ
  weights : Fin 9 → ℕ
  weightDen : ℕ
  deviations : Fin 10 → Fin 9 → ℕ
  deviationDen : Fin 10 → ℕ
  savedQ80 : Fin 10 → ℤ
  savedQ96 : ℤ
  deriving Inhabited

def LUCheck (v : Fin 9 → QPoint) (c : Certificate) : Prop :=
  (∀ i j : Fin 8, (if c.perm i = c.perm j then i else j) = j) ∧
  (∀ j : Fin 8, ∃ i : Fin 8, c.perm i = j) ∧
  (∀ i j : Fin 8, edgeOf v (c.perm i) j = (c.lower * c.upper) i j) ∧
  (∀ i j : Fin 8, (if i.val < j.val then c.lower i j else 0) = 0) ∧
  (∀ i j : Fin 8, (if j.val < i.val then c.upper i j else 0) = 0) ∧
  c.geometry.physicalVolume =
    |(∏ i : Fin 8, c.lower i i) * (∏ i : Fin 8, c.upper i i)| / (Nat.factorial 8 : ℚ) ∧
  0 < c.geometry.physicalVolume
instance (v : Fin 9 → QPoint) (c : Certificate) : Decidable (LUCheck v c) := by
  unfold LUCheck
  infer_instance

def GeometryCheck (v : Fin 9 → QPoint) (g : GeometryRow) : Prop :=
  0 < gapSumOf v ∧
  g.meanGap = gapSumOf v / 9 ∧
  (∀ j, meansOf g j = computedMeanOf v j) ∧
  (∀ i j, factorsQ (v i) j ≤ topsOf g j) ∧
  (∀ j, ∃ i : Fin 9, factorsQ (v i) j = topsOf g j) ∧
  g.jensenBound = oldEvaluator (massOf g) (meansOf g) ∧
  g.jensenFloorQ96 = oldFloorQ96 (massOf g) (meansOf g)
instance (v : Fin 9 → QPoint) (g : GeometryRow) : Decidable (GeometryCheck v g) := by
  unfold GeometryCheck
  infer_instance

def MomentCheck (v : Fin 9 → QPoint) (c : Certificate) : Prop :=
  c.weightDen ≠ 0 ∧
  (∀ j, c.deviationDen j ≠ 0) ∧
  (∀ i, gapQ (v i) = (c.weights i : ℚ)/(c.weightDen : ℚ)) ∧
  (∀ j i, 1 - factorsQ (v i) j / topsOf c.geometry j =
    (c.deviations j i : ℚ)/(c.deviationDen j : ℚ)) ∧
  (∀ j, momentQOf v c.geometry j 1 = 1 - meansOf c.geometry j / topsOf c.geometry j) ∧
  (∀ j, c.savedQ80 j = factorFloorQ80 (fastMoment c.weights (c.deviations j) (c.deviationDen j))) ∧
  c.savedQ96 = max (oldFloorQ96 (massOf c.geometry) (meansOf c.geometry))
    (fixedNumerator 96 (oldEvaluator (massOf c.geometry) (meansOf c.geometry) *
      cubicQ (((∑ j : Fin 10, c.savedQ80 j : ℤ) : ℚ)/(2 : ℚ)^80)))
instance (v : Fin 9 → QPoint) (c : Certificate) : Decidable (MomentCheck v c) := by
  unfold MomentCheck
  infer_instance

/-- The expected original ordinal and ordered vertex IDs are separate from the
row fields. Shapes are explicit: no default array value can satisfy a missing field. -/
def BindingCheck {n : ℕ} (ordinal : ℕ) (ids : Fin 9 → Fin n) (c : Certificate) : Prop :=
  c.geometry.simplexId = ordinal ∧
  c.geometry.vertexIds.size = 9 ∧
  c.geometry.factorMaxima.size = 10 ∧
  c.geometry.gapWeightedMeans.size = 10 ∧
  (∀ i : Fin 9, c.geometry.vertexIds[i.val]! = (ids i).val)
instance {n : ℕ} (ordinal : ℕ) (ids : Fin 9 → Fin n) (c : Certificate) :
    Decidable (BindingCheck ordinal ids c) := by
  unfold BindingCheck
  infer_instance

def Check {n : ℕ} (bank : Fin n → QPoint) (ordinal : ℕ)
    (ids : Fin 9 → Fin n) (c : Certificate) : Prop :=
  BindingCheck ordinal ids c ∧ LUCheck (fun i => bank (ids i)) c ∧
    GeometryCheck (fun i => bank (ids i)) c.geometry ∧
    MomentCheck (fun i => bank (ids i)) c
instance {n : ℕ} (bank : Fin n → QPoint) (ordinal : ℕ)
    (ids : Fin 9 → Fin n) (c : Certificate) :
    Decidable (Check bank ordinal ids c) := by
  unfold Check
  infer_instance

theorem lu_sound (v : Fin 9 → QPoint) (c : Certificate) (h : LUCheck v c) :
    (edgeOf v).det ≠ 0 ∧
      c.geometry.physicalVolume = |(edgeOf v).det| / (Nat.factorial 8 : ℚ) := by
  rcases h with ⟨hi, hs, hmul, hl, hu, hvol, hpos⟩
  have hinj : Function.Injective c.perm := by
    intro i j e
    simpa only [if_pos e] using hi i j
  let e : Fin 8 ≃ Fin 8 := Equiv.ofBijective c.perm ⟨hinj, hs⟩
  have hm : (edgeOf v).submatrix e (Equiv.refl (Fin 8)) = c.lower * c.upper :=
    Matrix.ext hmul
  have hld : c.lower.det = ∏ i : Fin 8, c.lower i i := by
    apply Matrix.det_of_lowerTriangular
    intro i j hij
    change i.val < j.val at hij
    simpa only [if_pos hij] using hl i j
  have hud : c.upper.det = ∏ i : Fin 8, c.upper i i := by
    apply Matrix.det_of_upperTriangular
    intro i j hij
    change j.val < i.val at hij
    simpa only [if_pos hij] using hu i j
  have hv : c.geometry.physicalVolume = |(edgeOf v).det| / (Nat.factorial 8 : ℚ) := by
    rw [← Matrix.abs_det_submatrix_equiv_equiv e (Equiv.refl (Fin 8)) (edgeOf v),
      hm, Matrix.det_mul, hld, hud]
    exact hvol
  refine ⟨?_, hv⟩
  intro hz
  rw [hv, hz, abs_zero, zero_div] at hpos
  exact (lt_irrefl 0) hpos

theorem row_data_sound {n : ℕ} (bank : Fin n → QPoint) (ordinal : ℕ)
    (ids : Fin 9 → Fin n) (c : Certificate) (h : Check bank ordinal ids c)
    (hp : ∀ i, PhysicalQ (bank i)) :
    RowDataChecksFor (fun i => bank (ids i)) c.geometry := by
  have hl := lu_sound _ c h.2.1
  exact ⟨hl.1, fun i => hp (ids i), h.2.2.1.1, hl.2, h.2.2.1.2⟩

theorem q96_sound (v : Fin 9 → QPoint) (c : Certificate) (h : MomentCheck v c) :
    c.savedQ96 = max (oldFloorQ96 (massOf c.geometry) (meansOf c.geometry))
      (newFloorQ96 (massOf c.geometry) (meansOf c.geometry) (momentQOf v c.geometry)) := by
  rcases h with ⟨ha, hd, hw, hz, hf, h80, h96⟩
  have he (j : Fin 10) :
      c.savedQ80 j = factorFloorQ80 (momentQOf v c.geometry j) :=
    (h80 j).trans (factorFloor_fast_eq v c.geometry j c.weights (c.deviations j)
      c.weightDen (c.deviationDen j) ha (hd j) hw (hz j))
  unfold newFloorQ96 newEvaluator
  rw [totalLowerQ80_integer_formula]
  simp_rw [← he]
  exact h96

/-- The exact original row lower bound, not a surrogate numerical estimate. -/
theorem checked_floor_le_integral {n : ℕ} (bank : Fin n → QPoint) (ordinal : ℕ)
    (ids : Fin 9 → Fin n) (c : Certificate) (h : Check bank ordinal ids c)
    (hp : ∀ i, PhysicalQ (bank i)) :
    (c.savedQ96 : ℝ) / (2 : ℝ)^96 ≤
      ∫ t in support (linear (fun i => bank (ids i)) (row_data_sound bank ordinal ids c h hp).1)
        (base (fun i => bank (ids i))), conservativeDensity t := by
  exact floor_le_simplex_integral _ (row_data_sound bank ordinal ids c h hp).1
    c.geometry (row_data_sound bank ordinal ids c h hp)
    h.2.2.2.2.2.2.2.1 c.savedQ96 (q96_sound _ c h.2.2.2)

#print axioms lu_sound
#print axioms row_data_sound
#print axioms q96_sound
#print axioms checked_floor_le_integral
end ImbalancedChen.P2OriginalSaving19RowCertificate
