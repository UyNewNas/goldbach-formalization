import ImbalancedChen.P1HistoricalFifthCommonSourceData
import ImbalancedChen.P1OriginalFifthAdoptedOwnerBank

/-!
P1.4 -> P1.5 actual common-row eligibility, with the original selected
third-coarse/rough gate, one source row's original mask, and gateCheck e.
The index belongs to the full original typed archive; the fourth
source rows/licences remain independent explicit inputs.
This is not a positivity or full Full87 policy existence theorem.
-/

namespace ImbalancedChen.P1HistoricalFifthCommonSourceEligibility
noncomputable section
open scoped Classical
open ImbalancedChen.P1OriginalVariableFifthContinuation
open ImbalancedChen.P1OriginalFifthGrid400RefinedFullBoxCover
open ImbalancedChen.P1OriginalCoarseFifthContinuation hiding Label5
open ImbalancedChen.P1OriginalFifthAdoptedOwnerBank
open ImbalancedChen.P1OriginalPrefixRowDecodeSoundness
open ImbalancedChen.P2OriginalFourthCapProducerInterface

theorem archive_candidate_eligible
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (i : P1HistoricalFifthIndexBridge.ArchiveIndex)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (j : Label5 (refinedMesh q))
    (hj : j ∈ P1HistoricalFifthLicensedOwnerGate.licensedOwners i e q chi omega)
    (t : Fin 5 → ℝ)
    (ht : t ∈ logPrimeMeshCell 0 (19 / 96) (refinedMesh q) j) :
    eligible e chi (refinedMesh q) omega
      (P1HistoricalFifthCommonSourceData.sourceData rows4 licensed4 e q chi omega).J5
      (P1HistoricalFifthLicensedOwnerGate.sourceOwnerRow i q j) t := by
  have hi : i ∈ P1HistoricalFifthGlobalOwnerGate.indexedLicensed := by
    rw [P1HistoricalFifthGlobalOwnerGate.indexedLicensed_eq,
      P1HistoricalFifthBaseGeometryClosure.licensedIndices_eq_univ]
    exact Finset.mem_univ _
  have hjGlobal :
      j ∈ P1HistoricalFifthGlobalOwnerGate.globalOwners e q chi omega := by
    change j ∈ P1HistoricalFifthGlobalOwnerGate.indexedLicensed.biUnion
      (fun i => P1HistoricalFifthLicensedOwnerGate.licensedOwners i e q chi omega)
    exact Finset.mem_biUnion.mpr ⟨i, hi, hj⟩
  have hadopt := P1HistoricalFifthLicensedOwnerGate.licensedOwner_adopted
    i e q chi omega j hj
  have hselectedOld := adoptedOwners_selected_buffer
    (P1OpaqueRowBoundary.sourceRow i) e q chi omega j hadopt
  have hgatePred :=
    ((mem_selectedFifthCells e chi (refinedMesh q) omega
      (adoptedOwners (P1OpaqueRowBoundary.sourceRow i) e q chi omega) j).mp
      hselectedOld).2
  have hselectedGlobal :
      j ∈ selectedFifthCells e chi (refinedMesh q) omega
        (P1HistoricalFifthGlobalOwnerGate.globalOwners e q chi omega) :=
    (mem_selectedFifthCells e chi (refinedMesh q) omega
      (P1HistoricalFifthGlobalOwnerGate.globalOwners e q chi omega) j).mpr
      ⟨hjGlobal, hgatePred⟩
  change j ∈ selectedFifthCells e chi (refinedMesh q) omega
    (P1HistoricalFifthGlobalOwnerGate.globalOwners e q chi omega) ∧
    gateCheck e (refinedMesh q)
      (P1HistoricalFifthLicensedOwnerGate.sourceOwnerRow i q j) = true ∧
      t ∈ logPrimeMeshCell 0 (19 / 96) (refinedMesh q) j
  exact ⟨hselectedGlobal,
    P1HistoricalFifthLicensedOwnerGate.licensedOwner_gate_buffer i e q chi omega j hj,
    ht⟩

end
end ImbalancedChen.P1HistoricalFifthCommonSourceEligibility

