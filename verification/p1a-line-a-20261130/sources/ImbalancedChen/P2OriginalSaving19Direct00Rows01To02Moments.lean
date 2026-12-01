import ImbalancedChen.P2OriginalSaving19Direct00Rows01To02
namespace ImbalancedChen.P2OriginalSaving19Direct00Rows01To02
open P2OriginalSaving19RowNumerics P2OriginalSaving19DirectRowIntegral
open P2OriginalLogMomentQ96CheckerSourceOnly
open P2OriginalThirdMinorantLogDictionarySourceOnly P2OriginalSaving19SourceMeasure
open P2OriginalSaving19SimplexMoments
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000

theorem firstMoment (r : Fin 2) : ∀ j : Fin 10,
    momentQOf (v r) (g r) j 1 = 1 - meansOf (g r) j / topsOf (g r) j := by
  fin_cases r <;> decide +kernel

theorem factorFloors (r : Fin 2) : ∀ j : Fin 10,
    savedQ80 r j = factorFloorQ80 (momentQOf (v r) (g r) j) := by
  fin_cases r <;> decide +kernel

theorem saved_q96 (r : Fin 2) : savedQ96 r =
    max (oldFloorQ96 (massOf (g r)) (meansOf (g r)))
      (newFloorQ96 (massOf (g r)) (meansOf (g r)) (momentQOf (v r) (g r))) := by
  unfold newFloorQ96 newEvaluator
  rw [totalLowerQ80_integer_formula]
  simp_rw [← factorFloors r]
  fin_cases r <;> decide +kernel

theorem row_floor_le_integral (r : Fin 2) :
    (savedQ96 r : ℝ) / (2 : ℝ)^96 ≤
      ∫ t in support (linear (v r) (row_data_checks r).1) (base (v r)), conservativeDensity t :=
  floor_le_simplex_integral (v r) (row_data_checks r).1 (g r) (row_data_checks r)
    (firstMoment r) (savedQ96 r) (saved_q96 r)

#print axioms firstMoment
#print axioms factorFloors
#print axioms saved_q96
#print axioms row_floor_le_integral
end ImbalancedChen.P2OriginalSaving19Direct00Rows01To02
