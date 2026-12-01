import ImbalancedChen.P2OriginalSaving19FiniteCheck
import ImbalancedChen.P2OriginalSaving19Direct00AllRows
import ImbalancedChen.P2OriginalSaving19Direct00CellGate
import ImbalancedChen.P2OriginalSaving19Direct00LiftChecks

/-! Regression: the shared theorem consumes the already certified original
cell-00 data and reproduces exactly its original endpoint. No new rows. -/
namespace ImbalancedChen.P2OriginalSaving19AutoCell00Regression
open Set MeasureTheory
open scoped BigOperators
open P2OriginalSaving19Direct00VertexBank
open P2OriginalSaving19Direct00AllRows
open P2OriginalSaving19Direct00GateChecks
open P2OriginalSaving19Direct00LiftChecks
open P2OriginalSaving19CellSoundness
open P2OriginalThirdMinorantLogDictionarySourceOnly P2OriginalSaving19SourceMeasure
open OriginalAscendingThirteenCellOwnership
theorem exact_original_endpoint :
    (1055527309463438251 : ℝ)/(2 : ℝ)^96 ≤
      ∫ x in cell (0 : Fin 13), conservativeDensity x := by
  have h := original_cell_endpoint 0 vertexBank rowIds all_nondegenerate
    all_closed_gates planeQ height testPointQ all_vertex_lift own_vertex_lift
    testValue_injective savedQ96 all_saved_floor_le_integral
  rw [exact_saved_total] at h
  exact h
#print axioms exact_original_endpoint
end ImbalancedChen.P2OriginalSaving19AutoCell00Regression
