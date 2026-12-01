import ImbalancedChen.P2OriginalSaving19IntegerGap
import ImbalancedChen.P2OriginalSaving19SequentialCheck

/-! Exact integer Q80 checker instantiated in the existing original G19
row certificate. All original guards, including first moments, are retained. -/
namespace ImbalancedChen.P2OriginalSaving19IntegerRowCheck
open P2OriginalSaving19Archive P2OriginalSaving19Original28918
open P2OriginalSaving19RowNumerics P2OriginalSaving19DirectRowIntegral
open P2OriginalSaving19FastMoment P2OriginalLogMomentQ96CheckerSourceOnly
open P2OriginalSaving19RowCertificate P2OriginalSaving19IntegerGap
open P2OriginalSaving19SimplexMoments P2OriginalThirdMinorantLogDictionarySourceOnly
open P2OriginalSaving19SourceMeasure
open scoped BigOperators
open Set MeasureTheory

def IntegerMomentCheck (v : Fin 9 → QPoint) (c : Certificate) : Prop :=
  c.weightDen ≠ 0 ∧
  (∀ j, c.deviationDen j ≠ 0) ∧
  (∀ i, gapQ (v i) = (c.weights i : ℚ)/(c.weightDen : ℚ)) ∧
  (∀ j i, 1 - factorsQ (v i) j / topsOf c.geometry j =
    (c.deviations j i : ℚ)/(c.deviationDen j : ℚ)) ∧
  (∀ j, fastMoment c.weights (c.deviations j) (c.deviationDen j) 1 = 1 - meansOf c.geometry j / topsOf c.geometry j) ∧
  (∀ j, IntegerFloorCheck c.weights (c.deviations j) (c.deviationDen j) (c.savedQ80 j)) ∧
  c.savedQ96 = max (oldFloorQ96 (massOf c.geometry) (meansOf c.geometry))
    (fixedNumerator 96 (oldEvaluator (massOf c.geometry) (meansOf c.geometry) *
      cubicQ (((∑ j : Fin 10, c.savedQ80 j : ℤ) : ℚ)/(2 : ℚ)^80)))
instance (v : Fin 9 → QPoint) (c : Certificate) : Decidable (IntegerMomentCheck v c) := by
  unfold IntegerMomentCheck
  infer_instance

theorem integer_moment_sound (v : Fin 9 → QPoint) (c : Certificate)
    (h : IntegerMomentCheck v c) : MomentCheck v c := by
  rcases h with ⟨ha,hd,hw,hz,hfirst,hfloor,h96⟩
  refine ⟨ha,hd,hw,hz,?_,?_,h96⟩
  · intro j
    rw [← fastMomentOf_eq v c.geometry j c.weights (c.deviations j)
      c.weightDen (c.deviationDen j) ha (hd j) hw (hz j) 1 (by decide)]
    exact hfirst j
  · intro j
    exact integer_floor_sound _ _ _ _ (hfloor j)

#print axioms integer_moment_sound
end ImbalancedChen.P2OriginalSaving19IntegerRowCheck
