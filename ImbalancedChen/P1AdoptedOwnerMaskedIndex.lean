import ImbalancedChen.P1OpaqueRowBoundary
import ImbalancedChen.P1OriginalFifthAdoptedOwnerBank

/-! Positional typed owner: preserve original mask for every adopted source row.
No dynamic Full87 action or numerical saving claim. -/
namespace ImbalancedChen.P1AdoptedOwnerMaskedIndex
noncomputable section
open ImbalancedChen.P1HistoricalFifthIndexBridge
open ImbalancedChen.P1OpaqueRowBoundary
open ImbalancedChen.P1OriginalFifthAdoptedOwnerBank
open ImbalancedChen.P1OriginalFifthGrid400RefinedFullBoxCover
open ImbalancedChen.P1OriginalVariableFifthContinuation
open ImbalancedChen.P1OriginalPrefixRowDecodeSoundness

theorem adopted_owner_retains_original_mask
    (i : ArchiveIndex) (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (j : Label5 (refinedMesh q))
    (hj : j ∈ adoptedOwners (sourceRow i) e q chi omega) :
    ∃ r ∈ decodeFifthRows (sourceRow i) (refinedMesh q),
      r.cell = j ∧ r.selected = maskSlots 5 (sourceRow i).mask.toNat := by
  obtain ⟨r, hr, hcell⟩ :=
    adoptedOwners_original_decoded (sourceRow i) e q chi omega j hj
  refine ⟨r, hr, hcell, ?_⟩
  exact decodeFifthRows_selected_eq (sourceRow i) (refinedMesh q) r hr


/-- An adopted typed owner has one original decoded row, its exact original
mask, and both original first-stop checks for the SAME cell and row. This
does not assert the later full gateCheck or any positive signed gain. -/
theorem adopted_owner_mask_and_firstStop
    (i : ArchiveIndex) (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (j : Label5 (refinedMesh q))
    (hj : j ∈ adoptedOwners (sourceRow i) e q chi omega) :
    ∃ r ∈ decodeFifthRows (sourceRow i) (refinedMesh q),
      r.cell = j ∧
      r.selected = maskSlots 5 (sourceRow i).mask.toNat ∧
      ImbalancedChen.P1OriginalHistoricalFifthOwnCubeAffineGates.firstStopCellCheck
        0 (refinedMesh q) j = true ∧
      ImbalancedChen.P1OriginalHistoricalFifthOwnCubeAffineGates.firstStopCellCheck
        (e : ℝ) (refinedMesh q) j = true := by
  obtain ⟨r, hr, hcell, hmask⟩ :=
    adopted_owner_retains_original_mask i e q chi omega j hj
  refine ⟨r, hr, hcell, hmask, ?_, ?_⟩
  · exact adoptedOwners_firstStop_zero (sourceRow i) e q chi omega j hj
  · exact adoptedOwners_firstStop_buffer (sourceRow i) e q chi omega j hj

end
end ImbalancedChen.P1AdoptedOwnerMaskedIndex

