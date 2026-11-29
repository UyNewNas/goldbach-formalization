import ImbalancedChen.P1HistoricalFifthIndexPartition
import ImbalancedChen.P1HistoricalFifthLicensedOwnerGate

/-!
P1.4: combine all base-geometry-licensed source indices into the finite
original-owner bank without discarding the source index or original mask.

No claim that every archive index is licensed, that every candidate owner
passes the full policy, or that signed gain is positive.
-/

namespace ImbalancedChen.P1HistoricalFifthGlobalOwnerGate
noncomputable section
open scoped Classical
open ImbalancedChen.P1HistoricalFifthIndexBridge
open ImbalancedChen.P1HistoricalFifthIndexPartition hiding archiveRow
open ImbalancedChen.P1OpaqueRowBoundary
open ImbalancedChen.P1HistoricalFifthLicensedOwnerGate
open ImbalancedChen.P1OriginalFifthGrid400RefinedFullBoxCover
open ImbalancedChen.P1OriginalVariableFifthContinuation
open ImbalancedChen.P1OriginalPrefixRowDecodeSoundness

@[irreducible] def indexedLicensed : Finset ImbalancedChen.P1HistoricalFifthIndexBridge.ArchiveIndex := licensedIndices

theorem indexedLicensed_eq : indexedLicensed = licensedIndices := by
  unfold indexedLicensed
  exact Eq.refl licensedIndices

def globalOwners (e : ℚ) (q : ℕ) (chi omega : ℝ) :
    Finset (Label5 (refinedMesh q)) :=
  indexedLicensed.biUnion (fun i => licensedOwners i e q chi omega)

def licensedRows (e : ℚ) (q : ℕ) (chi omega : ℝ) :
    Finset (FifthRow (refinedMesh q)) :=
  indexedLicensed.biUnion (fun i =>
    (licensedOwners i e q chi omega).image (sourceOwnerRow i q))

theorem globalOwner_source_and_gates
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (j : Label5 (refinedMesh q)) (hj : j ∈ globalOwners e q chi omega) :
    ∃ i ∈ indexedLicensed, ∃ r ∈ decodeFifthRows (sourceRow i) (refinedMesh q),
      r.cell = j ∧
      r.selected = maskSlots 5 (sourceRow i).mask.toNat ∧
      gateCheck 0 (refinedMesh q) r = true ∧
      gateCheck e (refinedMesh q) r = true := by
  simp only [globalOwners] at hj
  obtain ⟨i, hi, hij⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨r, hr, hcell, hmask, hg0, hge⟩ :=
    licensedOwner_same_row_both_gates i e q chi omega j hij
  exact ⟨i, hi, r, hr, hcell, hmask, hg0, hge⟩

theorem licensedRows_source_index
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (r : FifthRow (refinedMesh q)) (hr : r ∈ licensedRows e q chi omega) :
    ∃ i ∈ indexedLicensed,
      r.cell ∈ licensedOwners i e q chi omega ∧
      r = sourceOwnerRow i q r.cell ∧
      r ∈ decodeFifthRows (sourceRow i) (refinedMesh q) := by
  simp only [licensedRows] at hr
  obtain ⟨i, hi, hrImage⟩ := Finset.mem_biUnion.mp hr
  obtain ⟨j, hj, hrj⟩ := Finset.mem_image.mp hrImage
  have hrj' : r = sourceOwnerRow i q j := hrj.symm
  subst r
  exact ⟨i, hi, hj, rfl, licensedOwner_decoded i e q chi omega j hj⟩

end
end ImbalancedChen.P1HistoricalFifthGlobalOwnerGate

