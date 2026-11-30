import ImbalancedChen.P1HistoricalFifthCommonSourceData

namespace ImbalancedChen.P1HistoricalFifthFiniteFallbackArchiveGeometry
noncomputable section
open scoped Classical
open VariableEnvelope
open P1HistoricalFifthCommonSourceData P1OriginalFifthGrid400RefinedFullBoxCover
open P1OriginalPrefixRowDecodeSoundness
open P1HistoricalFifthIndexBridge (ArchiveIndex)
open P1OpaqueRowBoundary (sourceRow)
open P2OriginalFourthCapProducerInterface

attribute [local irreducible] P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

private theorem wire_point_below (raw : FifthWireRow)
    (hg : P1HistoricalFifthIndexPartition.baseGeometry raw)
    (m : ℕ) (r : P1OriginalVariableFifthContinuation.FifthRow m)
    (hr : r ∈ decodeFifthRows raw m)
    (t : Fin 5 → ℝ) (ht : t ∈ logPrimeMeshCell 0 (19/96) m r.cell) :
    t 0 < mu := by
  have hb := (decodeFifthRows_source_geometry raw m r hr t ht).2.2.2
  have hgrid : raw.grid = 400 := hg.1
  have hlo : (raw.lo 0 : ℝ) ≤ 77 := by exact_mod_cast hg.2.2.2
  have htop : t 0 < ((raw.lo 0 : ℝ)+1)/400 := by
    have hh : t 0 < (raw.upper 0 : ℝ) := (hb 0).2
    simpa only [FifthWireRow.upper,hgrid,Rat.cast_div,Rat.cast_add,Rat.cast_one,
      Rat.cast_ofNat,Rat.cast_intCast,Int.cast_ofNat] using hh
  unfold mu
  linarith


private theorem sourceRow_point_below
    (i : ArchiveIndex) (m : ℕ)
    (r : P1OriginalVariableFifthContinuation.FifthRow m)
    (hr : r ∈ decodeFifthRows (sourceRow i) m)
    (t : Fin 5 → ℝ) (ht : t ∈ logPrimeMeshCell 0 (19/96) m r.cell) :
    t 0 < mu := by
  have hgeo : P1HistoricalFifthIndexPartition.baseGeometry (sourceRow i) := by
    rw [P1OpaqueRowBoundary.sourceRow_eq]
    exact P1HistoricalFifthBaseGeometryClosure.archiveRow_baseGeometry i
  exact wire_point_below (sourceRow i) hgeo m r hr t ht


theorem indexed_eligible_below
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (r : P1OriginalVariableFifthContinuation.FifthRow (refinedMesh q))
    (hr : r ∈ P1HistoricalFifthGlobalOwnerGate.licensedRows e q chi omega)
    (t : Fin 5 → ℝ)
    (he : P1OriginalVariableFifthContinuation.eligible e chi (refinedMesh q) omega
      (P1HistoricalFifthGlobalOwnerGate.globalOwners e q chi omega) r t) :
    t 0 < mu := by
  obtain ⟨i,_,_,_,hd⟩ := P1HistoricalFifthGlobalOwnerGate.licensedRows_source_index e q chi omega r hr
  exact sourceRow_point_below i (refinedMesh q) r hd t he.2.2


end
end ImbalancedChen.P1HistoricalFifthFiniteFallbackArchiveGeometry
