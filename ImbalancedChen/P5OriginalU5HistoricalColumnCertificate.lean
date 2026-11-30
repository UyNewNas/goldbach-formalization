import ImbalancedChen.P5OriginalU5HistoricalArrayEvaluation

/-! Exact column partition of the original triangular Q80 mesh.
Each column may be checked independently against the same sieve and
logarithm inputs. There is no omission of the diagonal. -/
namespace ImbalancedChen.P5OriginalU5HistoricalColumnCertificate

open Certificates.P2HistoricQ80DefectLookup (I80)
open P2HistoricSieveTableSemantics (sf)
open P2HistoricSieveArrayEval
open P5OriginalU5PairMesh P5OriginalU5HistoricalMoments P5OriginalU5HistoricalGeometry
open P5OriginalU5HistoricalArrayEvaluation
open scoped BigOperators

def columnNumeratorWith {m : ℕ} (query : ℚ → I80) (logs : Fin m → I80)
    (j : Fin m) : ℤ :=
  ∑ i ∈ Finset.Iic j, cellNumeratorWith query logs (i,j)

/-- The triangular sum uses each pair exactly once, in its second-index
column, with the original i ≤ j condition. -/
theorem sum_cells_eq_sum_columns {m : ℕ} (query : ℚ → I80) (logs : Fin m → I80) :
    (∑ p ∈ orderedIndices m, cellNumeratorWith query logs p) =
      ∑ j : Fin m, columnNumeratorWith query logs j := by
  exact Finset.sum_finset_product_right (orderedIndices m) Finset.univ Finset.Iic
    (fun p => by simp)

def arrayColumnNumerator (m : ℕ) (sieve : Array P2HistoricSieveTableSemantics.HistoricNode)
    (logs : Array I80) (j : Fin m) : ℤ :=
  columnNumeratorWith (sfWithArray 16384 8 sieve) (logFromArray logs) j

theorem arrayNumerator_eq_sum_columns (m : ℕ) :
    arrayNumerator m =
      ∑ j : Fin m, arrayColumnNumerator m
        (arrayState 16384 (8 * 16384)) (Array.ofFn (cellLog m)) j := by
  exact sum_cells_eq_sum_columns _ _

/-- Separate certificates for the original columns imply the exact
original total, without evaluating the complete mesh in one reduction. -/
theorem totalNumerator_eq_of_column_certificates (m : ℕ) (value : Fin m → ℤ)
    (h : ∀ j : Fin m, arrayColumnNumerator m
      (arrayState 16384 (8 * 16384)) (Array.ofFn (cellLog m)) j = value j) :
    totalNumerator m = ∑ j : Fin m, value j := by
  rw [← arrayNumerator_eq_totalNumerator, arrayNumerator_eq_sum_columns]
  exact Finset.sum_congr rfl (fun j _ => h j)

end ImbalancedChen.P5OriginalU5HistoricalColumnCertificate
