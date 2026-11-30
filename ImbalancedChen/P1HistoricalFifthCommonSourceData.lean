import ImbalancedChen.P1HistoricalFifthBaseGeometryClosure
import ImbalancedChen.P5OriginalCommonRefinedConstructor

/-!
P1.4 -> P1.5 actual common-source interface.
Extracts the exact sourceData constructor from the existing, uncompiled
P1HistoricalFifthCommonPolicyInputs module, with certified indexed fifth
bank and original arbitrary fourth source kept unchanged.

No claim of dynamic Q3/Q4 owner, Full87 action existence, signed gain,
or full source certified PP.
-/

namespace ImbalancedChen.P1HistoricalFifthCommonSourceData
noncomputable section
open scoped Classical
open ImbalancedChen.P2OriginalFourthCapProducerInterface
open ImbalancedChen.P1OriginalVariableFifthContinuation
open ImbalancedChen.P1OriginalFifthGrid400RefinedFullBoxCover

def sourceData (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ) :
    ImbalancedChen.P5OriginalCommonRefinedConstructor.OriginalData :=
  ⟨e, chi, refinedMesh q, omega, rows4, licensed4,
    ImbalancedChen.P1HistoricalFifthGlobalOwnerGate.globalOwners e q chi omega,
    ImbalancedChen.P1HistoricalFifthGlobalOwnerGate.licensedRows e q chi omega⟩

theorem original_fourth_inputs_preserved
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ) :
    (sourceData rows4 licensed4 e q chi omega).rows4 = rows4 ∧
      (sourceData rows4 licensed4 e q chi omega).licensed4 = licensed4 :=
  ⟨rfl, rfl⟩

theorem original_fifth_J5
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ) :
    (sourceData rows4 licensed4 e q chi omega).J5 =
      ImbalancedChen.P1HistoricalFifthGlobalOwnerGate.globalOwners e q chi omega :=
  rfl

theorem common_rows5_eq_full_index_bank
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ) :
    (sourceData rows4 licensed4 e q chi omega).rows5 =
      Finset.univ.biUnion (fun i : ImbalancedChen.P1HistoricalFifthIndexBridge.ArchiveIndex =>
        (ImbalancedChen.P1HistoricalFifthLicensedOwnerGate.licensedOwners i e q chi omega).image
          (ImbalancedChen.P1HistoricalFifthLicensedOwnerGate.sourceOwnerRow i q)) := by
  change ImbalancedChen.P1HistoricalFifthGlobalOwnerGate.licensedRows e q chi omega =
    Finset.univ.biUnion (fun i : ImbalancedChen.P1HistoricalFifthIndexBridge.ArchiveIndex =>
      (ImbalancedChen.P1HistoricalFifthLicensedOwnerGate.licensedOwners i e q chi omega).image
        (ImbalancedChen.P1HistoricalFifthLicensedOwnerGate.sourceOwnerRow i q))
  rw [ImbalancedChen.P1HistoricalFifthGlobalOwnerGate.licensedRows,
      ImbalancedChen.P1HistoricalFifthGlobalOwnerGate.indexedLicensed_eq,
      ImbalancedChen.P1HistoricalFifthBaseGeometryClosure.licensedIndices_eq_univ]

theorem common_rows5_source_index
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (r : FifthRow (refinedMesh q))
    (hr : r ∈ (sourceData rows4 licensed4 e q chi omega).rows5) :
    ∃ i : ImbalancedChen.P1HistoricalFifthIndexBridge.ArchiveIndex,
      r.cell ∈ ImbalancedChen.P1HistoricalFifthLicensedOwnerGate.licensedOwners i e q chi omega ∧
      r = ImbalancedChen.P1HistoricalFifthLicensedOwnerGate.sourceOwnerRow i q r.cell ∧
      r ∈ ImbalancedChen.P1OriginalPrefixRowDecodeSoundness.decodeFifthRows
        (ImbalancedChen.P1OpaqueRowBoundary.sourceRow i) (refinedMesh q) := by
  have h : r ∈ ImbalancedChen.P1HistoricalFifthGlobalOwnerGate.licensedRows e q chi omega := hr
  obtain ⟨i, _hi, hc, heq, hd⟩ :=
    ImbalancedChen.P1HistoricalFifthGlobalOwnerGate.licensedRows_source_index
      e q chi omega r h
  exact ⟨i, hc, heq, hd⟩

end
end ImbalancedChen.P1HistoricalFifthCommonSourceData

