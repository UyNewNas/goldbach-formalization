import ImbalancedChen.G19AutoRegressionAdapters

namespace ImbalancedChen.G19AutoRegressionCell00Endpoint
open P2OriginalSaving19Archive P2OriginalSaving19Original28918 P2OriginalSaving19RowNumerics
open P2OriginalSaving19DirectRowIntegral P2OriginalSaving19RowCertificate
open P2OriginalSaving19CellSoundness P2OriginalSaving19FiniteCheck
open P2OriginalSaving19PackedRowCertificate P2OriginalSaving19SequentialCheck
open P2OriginalSaving19SimplexMoments P2OriginalThirdMinorantLogDictionarySourceOnly
open P2OriginalSaving19SourceMeasure OriginalAscendingThirteenCellOwnership
open OriginalAscendingThirteenLiteralAffineRows
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 50000000

open G19AutoRegressionCell00Bank G19AutoRegressionCell00Gates G19AutoRegressionCell00LiftBank
private theorem rowCases {P : Fin 56 → Prop}
    (h0 : ∀ i : Fin 28, P (G19AutoRegressionCell00Rows0000To0027.index i))
    (h28 : ∀ i : Fin 28, P (G19AutoRegressionCell00Rows0028To0055.index i))
    (r : Fin 56) : P r := by
  by_cases h0' : r.val < 28
  · let i : Fin 28 := ⟨r.val - 0, by omega⟩
    have he : r = G19AutoRegressionCell00Rows0000To0027.index i := by
      apply Fin.ext
      change r.val = 0 + (r.val - 0)
      omega
    rw [he]
    exact h0 i
  · let i : Fin 28 := ⟨r.val - 28, by omega⟩
    have he : r = G19AutoRegressionCell00Rows0028To0055.index i := by
      apply Fin.ext
      change r.val = 28 + (r.val - 28)
      omega
    rw [he]
    exact h28 i
theorem all_nondegenerate (r : Fin 56) : (edgeOf (fun k => bank (ids r k))).det ≠ 0 := by
  apply rowCases (r := r)
  · exact fun i => (G19AutoRegressionCell00Rows0000To0027.row_data i).1
  · exact fun i => (G19AutoRegressionCell00Rows0028To0055.row_data i).1
theorem all_floor (r : Fin 56) :
    (savedQ96 r : ℝ)/(2 : ℝ)^96 ≤
      ∫ x in support (linear (fun k => bank (ids r k)) (all_nondegenerate r))
        (base (fun k => bank (ids r k))), conservativeDensity x := by
  apply rowCases (r := r)
  · exact G19AutoRegressionCell00Rows0000To0027.row_floor
  · exact G19AutoRegressionCell00Rows0028To0055.row_floor
theorem all_lift (r : Fin 56) : ∀ j : Fin 28,
    evalQ (plane r).value (bank j) ≤ (height j : ℚ) := by
  apply rowCases (r := r)
  · exact G19AutoRegressionCell00Rows0000To0027.all_vertex_lift
  · exact G19AutoRegressionCell00Rows0028To0055.all_vertex_lift
theorem own_lift (r : Fin 56) : ∀ k : Fin 9,
    evalQ (plane r).value (bank (ids r k)) = (height (ids r k) : ℚ) := by
  apply rowCases (r := r)
  · exact G19AutoRegressionCell00Rows0000To0027.own_vertex_lift
  · exact G19AutoRegressionCell00Rows0028To0055.own_vertex_lift
theorem exact_total : (∑ r : Fin 56, savedQ96 r) = 1055527309463438251 := by decide +kernel
theorem endpoint : (1055527309463438251 : ℝ)/(2 : ℝ)^96 ≤ ∫ x in cell (0 : Fin 13), conservativeDensity x := by
  have h := P2OriginalSaving19CellSoundness.original_cell_endpoint 0 bank ids all_nondegenerate
    all_closed_gates (fun r => (plane r).value) height testPoint all_lift own_lift planes_distinct savedQ96 all_floor
  rw [exact_total] at h
  exact h
#print axioms exact_total
#print axioms endpoint

end ImbalancedChen.G19AutoRegressionCell00Endpoint
