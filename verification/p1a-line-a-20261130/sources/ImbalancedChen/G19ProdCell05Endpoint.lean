import ImbalancedChen.G19ProdCell05Gates
import ImbalancedChen.G19ProdCell05LiftBank
import ImbalancedChen.G19ProdCell05LocalRows0000To0015
import ImbalancedChen.G19ProdCell05LocalRows0016To0031
import ImbalancedChen.G19ProdCell05LocalRows0032To0047
import ImbalancedChen.G19ProdCell05LocalRows0048To0055

namespace ImbalancedChen.G19ProdCell05Endpoint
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

open G19ProdCell05Bank G19ProdCell05Gates G19ProdCell05LiftBank
private theorem rowCases {P : Fin 56 → Prop}
    (h0 : ∀ i : Fin 16, P (G19ProdCell05LocalRows0000To0015.index i))
    (h16 : ∀ i : Fin 16, P (G19ProdCell05LocalRows0016To0031.index i))
    (h32 : ∀ i : Fin 16, P (G19ProdCell05LocalRows0032To0047.index i))
    (h48 : ∀ i : Fin 8, P (G19ProdCell05LocalRows0048To0055.index i))
    (r : Fin 56) : P r := by
  by_cases h0' : r.val < 16
  · let i : Fin 16 := ⟨r.val - 0, by omega⟩
    have he : r = G19ProdCell05LocalRows0000To0015.index i := by
      apply Fin.ext
      change r.val = 0 + (r.val - 0)
      omega
    rw [he]
    exact h0 i
  · by_cases h16' : r.val < 32
    · let i : Fin 16 := ⟨r.val - 16, by omega⟩
      have he : r = G19ProdCell05LocalRows0016To0031.index i := by
        apply Fin.ext
        change r.val = 16 + (r.val - 16)
        omega
      rw [he]
      exact h16 i
    · by_cases h32' : r.val < 48
      · let i : Fin 16 := ⟨r.val - 32, by omega⟩
        have he : r = G19ProdCell05LocalRows0032To0047.index i := by
          apply Fin.ext
          change r.val = 32 + (r.val - 32)
          omega
        rw [he]
        exact h32 i
      · let i : Fin 8 := ⟨r.val - 48, by omega⟩
        have he : r = G19ProdCell05LocalRows0048To0055.index i := by
          apply Fin.ext
          change r.val = 48 + (r.val - 48)
          omega
        rw [he]
        exact h48 i
theorem all_nondegenerate (r : Fin 56) : (edgeOf (fun k => bank (ids r k))).det ≠ 0 := by
  apply rowCases (r := r)
  · exact G19ProdCell05LocalRows0000To0015.nondegenerate
  · exact G19ProdCell05LocalRows0016To0031.nondegenerate
  · exact G19ProdCell05LocalRows0032To0047.nondegenerate
  · exact G19ProdCell05LocalRows0048To0055.nondegenerate
theorem all_floor (r : Fin 56) :
    (savedQ96 r : ℝ)/(2 : ℝ)^96 ≤
      ∫ x in support (linear (fun k => bank (ids r k)) (all_nondegenerate r))
        (base (fun k => bank (ids r k))), conservativeDensity x := by
  apply rowCases (r := r)
  · exact G19ProdCell05LocalRows0000To0015.row_floor
  · exact G19ProdCell05LocalRows0016To0031.row_floor
  · exact G19ProdCell05LocalRows0032To0047.row_floor
  · exact G19ProdCell05LocalRows0048To0055.row_floor
theorem all_lift (r : Fin 56) : ∀ j : Fin 28,
    evalQ (plane r).value (bank j) ≤ (height j : ℚ) := by
  apply rowCases (r := r)
  · exact G19ProdCell05LocalRows0000To0015.all_vertex_lift
  · exact G19ProdCell05LocalRows0016To0031.all_vertex_lift
  · exact G19ProdCell05LocalRows0032To0047.all_vertex_lift
  · exact G19ProdCell05LocalRows0048To0055.all_vertex_lift
theorem own_lift (r : Fin 56) : ∀ k : Fin 9,
    evalQ (plane r).value (bank (ids r k)) = (height (ids r k) : ℚ) := by
  apply rowCases (r := r)
  · exact G19ProdCell05LocalRows0000To0015.own_vertex_lift
  · exact G19ProdCell05LocalRows0016To0031.own_vertex_lift
  · exact G19ProdCell05LocalRows0032To0047.own_vertex_lift
  · exact G19ProdCell05LocalRows0048To0055.own_vertex_lift
theorem exact_total : (∑ r : Fin 56, savedQ96 r) = 269254868222475389 := by decide +kernel
theorem endpoint : (269254868222475389 : ℝ)/(2 : ℝ)^96 ≤ ∫ x in cell (5 : Fin 13), conservativeDensity x := by
  have h := P2OriginalSaving19CellSoundness.original_cell_endpoint 5 bank ids all_nondegenerate
    all_closed_gates (fun r => (plane r).value) height testPoint all_lift own_lift planes_distinct savedQ96 all_floor
  rw [exact_total] at h
  exact h
#print axioms exact_total
#print axioms endpoint

end ImbalancedChen.G19ProdCell05Endpoint
