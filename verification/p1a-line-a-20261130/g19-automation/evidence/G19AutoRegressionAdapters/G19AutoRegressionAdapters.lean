import ImbalancedChen.P2OriginalSaving19SequentialCheck
import ImbalancedChen.P2OriginalSaving19Direct00AllRows
import ImbalancedChen.P2OriginalSaving19Direct00LiftChecks
import ImbalancedChen.P2OriginalSaving19Direct00CellGate
open Set MeasureTheory
open ImbalancedChen
open ImbalancedChen.P2OriginalSaving19Original28918 ImbalancedChen.P2OriginalSaving19RowNumerics
open ImbalancedChen.P2OriginalSaving19DirectRowIntegral ImbalancedChen.P2OriginalSaving19SimplexMoments
open ImbalancedChen.P2OriginalSaving19CellSoundness ImbalancedChen.P2OriginalSaving19SourceMeasure
open ImbalancedChen.P2OriginalThirdMinorantLogDictionarySourceOnly
open ImbalancedChen.OriginalAscendingThirteenLiteralAffineRows
namespace ImbalancedChen.G19AutoRegressionCell00Bank
def bank := P2OriginalSaving19Direct00VertexBank.vertexBank
def ids := P2OriginalSaving19Direct00VertexBank.rowIds
def savedQ96 := P2OriginalSaving19Direct00AllRows.savedQ96
end ImbalancedChen.G19AutoRegressionCell00Bank
namespace ImbalancedChen.G19AutoRegressionCell00Gates
open G19AutoRegressionCell00Bank
theorem all_closed_gates (i : Fin 28) (j : Fin 97) :
    0 ≤ evalQ (exportedCoefficients 0 j) (bank i) :=
  P2OriginalSaving19Direct00GateChecks.all_closed_gates i j
#print axioms all_closed_gates
end ImbalancedChen.G19AutoRegressionCell00Gates
namespace ImbalancedChen.G19AutoRegressionCell00LiftBank
def plane (r : Fin 56) : ScaledPlane :=
  ⟨P2OriginalSaving19Direct00LiftChecks.planeNum r, P2OriginalSaving19Direct00LiftChecks.planeDen r⟩
def height := P2OriginalSaving19Direct00LiftChecks.height
def testPoint := P2OriginalSaving19Direct00LiftChecks.testPointQ
theorem planes_distinct : Function.Injective (fun i : Fin 56 => evalQ (plane i).value testPoint) :=
  P2OriginalSaving19Direct00LiftChecks.testValue_injective
#print axioms planes_distinct
end ImbalancedChen.G19AutoRegressionCell00LiftBank
namespace ImbalancedChen.G19AutoRegressionCell00Rows0000To0027
open G19AutoRegressionCell00Bank G19AutoRegressionCell00LiftBank
def index (i : Fin 28) : Fin 56 := ⟨0+i.val, by omega⟩
theorem row_data (i : Fin 28) :
    (edgeOf (fun k => bank (ids (index i) k))).det ≠ 0 ∧ True :=
  ⟨P2OriginalSaving19Direct00AllRows.all_nondegenerate (index i), trivial⟩
theorem row_floor (i : Fin 28) :
    (savedQ96 (index i) : ℝ)/(2 : ℝ)^96 ≤
      ∫ x in support (linear (fun k => bank (ids (index i) k)) (row_data i).1)
        (base (fun k => bank (ids (index i) k))), conservativeDensity x :=
  P2OriginalSaving19Direct00AllRows.all_saved_floor_le_integral (index i)
theorem all_vertex_lift (i : Fin 28) (j : Fin 28) :
    evalQ (plane (index i)).value (bank j) ≤ (height j : ℚ) :=
  P2OriginalSaving19Direct00LiftChecks.all_vertex_lift (index i) j
theorem own_vertex_lift (i : Fin 28) (j : Fin 9) :
    evalQ (plane (index i)).value (bank (ids (index i) j)) = (height (ids (index i) j) : ℚ) :=
  P2OriginalSaving19Direct00LiftChecks.own_vertex_lift (index i) j
#print axioms row_floor
#print axioms all_vertex_lift
#print axioms own_vertex_lift
end ImbalancedChen.G19AutoRegressionCell00Rows0000To0027
namespace ImbalancedChen.G19AutoRegressionCell00Rows0028To0055
open G19AutoRegressionCell00Bank G19AutoRegressionCell00LiftBank
def index (i : Fin 28) : Fin 56 := ⟨28+i.val, by omega⟩
theorem row_data (i : Fin 28) :
    (edgeOf (fun k => bank (ids (index i) k))).det ≠ 0 ∧ True :=
  ⟨P2OriginalSaving19Direct00AllRows.all_nondegenerate (index i), trivial⟩
theorem row_floor (i : Fin 28) :
    (savedQ96 (index i) : ℝ)/(2 : ℝ)^96 ≤
      ∫ x in support (linear (fun k => bank (ids (index i) k)) (row_data i).1)
        (base (fun k => bank (ids (index i) k))), conservativeDensity x :=
  P2OriginalSaving19Direct00AllRows.all_saved_floor_le_integral (index i)
theorem all_vertex_lift (i : Fin 28) (j : Fin 28) :
    evalQ (plane (index i)).value (bank j) ≤ (height j : ℚ) :=
  P2OriginalSaving19Direct00LiftChecks.all_vertex_lift (index i) j
theorem own_vertex_lift (i : Fin 28) (j : Fin 9) :
    evalQ (plane (index i)).value (bank (ids (index i) j)) = (height (ids (index i) j) : ℚ) :=
  P2OriginalSaving19Direct00LiftChecks.own_vertex_lift (index i) j
#print axioms row_floor
#print axioms all_vertex_lift
#print axioms own_vertex_lift
end ImbalancedChen.G19AutoRegressionCell00Rows0028To0055
