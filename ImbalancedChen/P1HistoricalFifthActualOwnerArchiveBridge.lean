import ImbalancedChen.P1HistoricalFifthGlobalOwnerGate
import ImbalancedChen.P1HistoricalFifthSourceArchiveMembership

/-!
P1.4: original source-indexed licensed owner rows in the complete typed archive.
No assertion of full Full87 coverage, positive actual signed gain or reserves.
No evaluation of 292633 source literals while elaborating owner proofs.
-/
namespace ImbalancedChen.P1HistoricalFifthActualOwnerArchiveBridge
noncomputable section
attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

open ImbalancedChen.P1HistoricalFifthIndexBridge
open ImbalancedChen.P1OpaqueRowBoundary
open ImbalancedChen.P1HistoricalFifthGlobalOwnerGate
open ImbalancedChen.P1HistoricalFifthSourceArchiveMembership
open ImbalancedChen.P1HistoricalFifthLicensedOwnerGate
open ImbalancedChen.P1OriginalFifthGrid400RefinedFullBoxCover
open ImbalancedChen.P1OriginalVariableFifthContinuation
open ImbalancedChen.P1OriginalPrefixRowDecodeSoundness
open ImbalancedChen.P1HistoricalFifthTableParser

theorem licensedRows_in_actual_archive
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (r : FifthRow (refinedMesh q))
    (hr : r ∈ licensedRows e q chi omega) :
    r ∈ decodeTableAt ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows
      (refinedMesh q) := by
  obtain ⟨i, _hi, _hcell, _hrow, hdecoded⟩ :=
    licensedRows_source_index e q chi omega r hr
  exact sourceDecoded_in_actualArchive (refinedMesh q) i r hdecoded

/-- An actual source index, mask and both gate checks are retained together. -/
theorem licensedRows_real_source_and_gates
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (r : FifthRow (refinedMesh q))
    (hr : r ∈ licensedRows e q chi omega) :
    ∃ i ∈ indexedLicensed,
      r ∈ decodeFifthRows (archiveRow i) (refinedMesh q) ∧
      r.selected = maskSlots 5 (archiveRow i).mask.toNat ∧
      gateCheck 0 (refinedMesh q) r = true ∧
      gateCheck e (refinedMesh q) r = true := by
  obtain ⟨i, hi, hcell, hrow, hdecoded⟩ :=
    licensedRows_source_index e q chi omega r hr
  have hmask : r.selected = maskSlots 5 (sourceRow i).mask.toNat := by
    rw [hrow]
    rfl
  have hg0 : gateCheck 0 (refinedMesh q) r = true := by
    rw [hrow]
    exact licensedOwner_gate_zero i e q chi omega r.cell hcell
  have hge : gateCheck e (refinedMesh q) r = true := by
    rw [hrow]
    exact licensedOwner_gate_buffer i e q chi omega r.cell hcell
  rw [sourceRow_eq i] at hdecoded hmask
  exact ⟨i, hi, hdecoded, hmask, hg0, hge⟩

/-- Every global licensed owner has one row in the full original decoder
satisfying both gate checks (no claim of nonempty global owners). -/
theorem globalOwner_actual_archive_gate_witness
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (j : Label5 (refinedMesh q))
    (hj : j ∈ globalOwners e q chi omega) :
    ∃ r ∈ decodeTableAt ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows
        (refinedMesh q),
      r.cell = j ∧
      gateCheck 0 (refinedMesh q) r = true ∧
      gateCheck e (refinedMesh q) r = true := by
  obtain ⟨i, _hi, r, hdecoded, hcell, _hmask, hg0, hge⟩ :=
    globalOwner_source_and_gates e q chi omega j hj
  exact ⟨r, sourceDecoded_in_actualArchive (refinedMesh q) i r hdecoded,
    hcell, hg0, hge⟩

end
end ImbalancedChen.P1HistoricalFifthActualOwnerArchiveBridge
