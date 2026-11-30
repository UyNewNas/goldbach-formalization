import ImbalancedChen.P1AdoptedOwnerMaskedIndex

/-!
P1.4: extracted original indexed owner gate leaf.
This is the same licensedOwners filter definition as in the original
SOURCE_ONLY IndexedOwnerArchive, but now based on the opaque indexed typed row
with its kernel-proved sourceRow_eq bridge.

It certifies only conditional gate membership for an actually selected owner;
it does not assert that every archived row satisfies the gates or supplies
the dynamic Full87 policy and signed gain.
-/

namespace ImbalancedChen.P1HistoricalFifthLicensedOwnerGate
noncomputable section
open ImbalancedChen.P1HistoricalFifthIndexBridge
open ImbalancedChen.P1OpaqueRowBoundary
open ImbalancedChen.P1AdoptedOwnerMaskedIndex
open ImbalancedChen.P1OriginalFifthAdoptedOwnerBank
open ImbalancedChen.P1OriginalFifthGrid400RefinedFullBoxCover
open ImbalancedChen.P1OriginalVariableFifthContinuation
open ImbalancedChen.P1OriginalPrefixRowDecodeSoundness

def sourceOwnerRow (i : ArchiveIndex) (q : ℕ)
    (j : Label5 (refinedMesh q)) : FifthRow (refinedMesh q) :=
  ⟨j, maskSlots 5 (sourceRow i).mask.toNat⟩

def licensedOwners (i : ArchiveIndex) (e : ℚ) (q : ℕ) (chi omega : ℝ) :
    Finset (Label5 (refinedMesh q)) :=
  (adoptedOwners (sourceRow i) e q chi omega).filter
    (fun j =>
      gateCheck 0 (refinedMesh q) (sourceOwnerRow i q j) = true ∧
      gateCheck e (refinedMesh q) (sourceOwnerRow i q j) = true)

theorem licensedOwner_adopted (i : ArchiveIndex) (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (j : Label5 (refinedMesh q)) (hj : j ∈ licensedOwners i e q chi omega) :
    j ∈ adoptedOwners (sourceRow i) e q chi omega :=
  (Finset.mem_filter.mp hj).1

theorem licensedOwner_gate_zero (i : ArchiveIndex) (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (j : Label5 (refinedMesh q)) (hj : j ∈ licensedOwners i e q chi omega) :
    gateCheck 0 (refinedMesh q) (sourceOwnerRow i q j) = true :=
  (Finset.mem_filter.mp hj).2.1

theorem licensedOwner_gate_buffer (i : ArchiveIndex) (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (j : Label5 (refinedMesh q)) (hj : j ∈ licensedOwners i e q chi omega) :
    gateCheck e (refinedMesh q) (sourceOwnerRow i q j) = true :=
  (Finset.mem_filter.mp hj).2.2

theorem licensedOwner_decoded (i : ArchiveIndex) (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (j : Label5 (refinedMesh q)) (hj : j ∈ licensedOwners i e q chi omega) :
    sourceOwnerRow i q j ∈ decodeFifthRows (sourceRow i) (refinedMesh q) := by
  obtain ⟨r, hr, hcell, hmask⟩ :=
    adopted_owner_retains_original_mask i e q chi omega j
      (licensedOwner_adopted i e q chi omega j hj)
  have heq : r = sourceOwnerRow i q j := by
    cases r
    simp only [sourceOwnerRow, FifthRow.mk.injEq] at *
    exact ⟨hcell, hmask⟩
  exact heq ▸ hr

theorem licensedOwner_same_row_both_gates
    (i : ArchiveIndex) (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (j : Label5 (refinedMesh q)) (hj : j ∈ licensedOwners i e q chi omega) :
    ∃ r ∈ decodeFifthRows (sourceRow i) (refinedMesh q),
      r.cell = j ∧
      r.selected = maskSlots 5 (sourceRow i).mask.toNat ∧
      gateCheck 0 (refinedMesh q) r = true ∧
      gateCheck e (refinedMesh q) r = true := by
  refine ⟨sourceOwnerRow i q j, licensedOwner_decoded i e q chi omega j hj, rfl, rfl,
    licensedOwner_gate_zero i e q chi omega j hj,
    licensedOwner_gate_buffer i e q chi omega j hj⟩

end
end ImbalancedChen.P1HistoricalFifthLicensedOwnerGate

