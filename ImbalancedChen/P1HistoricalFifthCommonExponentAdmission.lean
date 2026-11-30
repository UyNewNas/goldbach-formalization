import ImbalancedChen.P1HistoricalFifthCommonSourceEligibility
import ImbalancedChen.P1HistoricalFifthActualOwnerArchiveBridge
import ImbalancedChen.P5OriginalCommonRefinedConstructor
import ImbalancedChen.P1OriginalFifthRawBoxSelectorEquivalence

/-!
P1.4 → P1.5: original indexed real archive fifth owner contributes to the
ACTUAL common-refined exponent5, seeded with the common fourth ancestor.

This proves only a pointwise implication for selected/eligible owners;
it does not assume old/new policy equivalence, a nonempty bank, or gain.
-/
namespace ImbalancedChen.P1HistoricalFifthCommonExponentAdmission
noncomputable section

attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

open scoped Classical
open ImbalancedChen.P2OriginalFourthCapProducerInterface
open ImbalancedChen.P1OriginalVariableFifthContinuation
open ImbalancedChen.P1OriginalVariableFourthContinuation
open ImbalancedChen.P1OriginalFifthGrid400RefinedFullBoxCover
open ImbalancedChen.P1HistoricalFifthIndexBridge
open ImbalancedChen.P1HistoricalFifthCommonSourceData
open ImbalancedChen.P1HistoricalFifthCommonSourceEligibility
open ImbalancedChen.P1HistoricalFifthGlobalOwnerGate
open ImbalancedChen.P1HistoricalFifthLicensedOwnerGate
open ImbalancedChen.P1OpaqueRowBoundary
open ImbalancedChen.P1OriginalPrefixRowDecodeSoundness
open ImbalancedChen.P1OriginalFifthRawBoxSelectorEquivalence

theorem actual_archive_owner_le_common_exponent5
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (i : ArchiveIndex) (e : ℚ) (q : ℕ) (chi omega N : ℝ)
    (pre : List ℕ) (hlen : pre.length = 5)
    (j : Label5 (refinedMesh q))
    (hj : j ∈ licensedOwners i e q chi omega)
    (ht : primeHistoryLogCoordinates N 5 pre ∈
      logPrimeMeshCell 0 (19 / 96) (refinedMesh q) j) :
    candidate (e : ℝ) (maskSlots 5 (sourceRow i).mask.toNat)
      (primeHistoryLogCoordinates N 5 pre) ≤
      ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent5
        (sourceData rows4 licensed4 e q chi omega) N pre := by
  let r : FifthRow (refinedMesh q) := sourceOwnerRow i q j
  have hi : i ∈ indexedLicensed := by
    rw [indexedLicensed_eq,
      ImbalancedChen.P1HistoricalFifthBaseGeometryClosure.licensedIndices_eq_univ]
    exact Finset.mem_univ _
  have hr : r ∈ (sourceData rows4 licensed4 e q chi omega).rows5 := by
    change r ∈ licensedRows e q chi omega
    exact Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
  have hel : eligible e chi (refinedMesh q) omega
      (sourceData rows4 licensed4 e q chi omega).J5 r
      (primeHistoryLogCoordinates N 5 pre) := by
    exact archive_candidate_eligible rows4 licensed4 i e q chi omega j hj _ ht
  have hb := finiteMax_row_le
    (sourceData rows4 licensed4 e q chi omega).rows5
    (fun s => eligible e chi (refinedMesh q) omega
      (sourceData rows4 licensed4 e q chi omega).J5 s
      (primeHistoryLogCoordinates N 5 pre))
    (fun s => candidate (e : ℝ) s.selected (primeHistoryLogCoordinates N 5 pre))
    (ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent4
      (sourceData rows4 licensed4 e q chi omega) N (rosserAncestor 4 pre))
    r hr hel
  simpa only [r, sourceOwnerRow, sourceData, ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent5,
    if_pos hlen] using hb


/-- The adopted row's original saved mask, not a substituted row or abstract
label selector, gives a value bounded by the SAME common fifth ancestor. -/
theorem original_saved_rawCandidate_le_common_exponent5
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (i : ArchiveIndex) (e : ℚ) (q : ℕ) (chi omega N : ℝ)
    (pre : List ℕ) (hlen : pre.length = 5)
    (j : Label5 (refinedMesh q))
    (hj : j ∈ licensedOwners i e q chi omega)
    (ht : primeHistoryLogCoordinates N 5 pre ∈
      logPrimeMeshCell 0 (19 / 96) (refinedMesh q) j) :
    rawCandidate (e : ℝ) (archiveRow i) (primeHistoryLogCoordinates N 5 pre) ≤
      ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent5
        (sourceData rows4 licensed4 e q chi omega) N pre := by
  let t := primeHistoryLogCoordinates N 5 pre
  have hmask : maskSlots 5 (archiveRow i).mask.toNat =
      maskSlots 5 (sourceRow i).mask.toNat :=
    congrArg (fun raw : FifthWireRow => maskSlots 5 raw.mask.toNat)
      (sourceRow_eq i).symm
  calc
    rawCandidate (e : ℝ) (archiveRow i) t =
        candidate (e : ℝ) (maskSlots 5 (archiveRow i).mask.toNat) t :=
      rawCandidate_eq_candidate (e : ℝ) (archiveRow i) t
    _ = candidate (e : ℝ) (maskSlots 5 (sourceRow i).mask.toNat) t :=
      congrArg (fun selected => candidate (e : ℝ) selected t) hmask
    _ ≤ ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent5
          (sourceData rows4 licensed4 e q chi omega) N pre :=
      actual_archive_owner_le_common_exponent5
        rows4 licensed4 i e q chi omega N pre hlen j hj ht


/-- Original common-refined policy8 retains the actual common fifth policy
through sixth depth, so this is not a comparison with the old fifth parent. -/
theorem actual_archive_policy8_through_sixth
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega N : ℝ)
    (positive : Bool) (pre : List ℕ)
    (hlen : pre.length ≤ 6) :
    ImbalancedChen.P5OriginalCommonRefinedConstructor.policy8
      (sourceData rows4 licensed4 e q chi omega) N positive pre =
    ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
      (sourceData rows4 licensed4 e q chi omega) N positive pre := by
  have h8 : pre.length ≤ 8 := hlen.trans (by decide)
  simp [ImbalancedChen.P5OriginalCommonRefinedConstructor.policy8,
    ImbalancedChen.P5OriginalAdoptedEighthPhysicalMasks.familyPolicy,
    ImbalancedChen.P5OriginalAdoptedEighthPhysicalMasks.parentPolicy,
    ImbalancedChen.P4AOriginalEighthParentPhysicalLedger.parentPolicy,
    ImbalancedChen.P4AActualSixthFrozenEighthAdmission.sixthPolicy,
    firstExitDepthSplicePolicy, hlen, h8]

/-- A depth-five query on the actual archive-bound common policy8 reads the
genuine common fifth-level exponent, not the separately stored old policy. -/
theorem actual_archive_common_fifth_test
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega N : ℝ)
    (pre : List ℕ) (hlen : pre.length = 5) :
    ImbalancedChen.P5OriginalCommonRefinedConstructor.policy8
      (sourceData rows4 licensed4 e q chi omega) N false pre =
      decide (ordinaryRosserPrefixAdmissible false
        (N ^ ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent5
          (sourceData rows4 licensed4 e q chi omega) N pre) pre) := by
  rw [actual_archive_policy8_through_sixth rows4 licensed4 e q chi omega N false
    pre (by omega)]
  simp [ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5,
    firstExitDepthSplicePolicy, hlen, frozenParityRosserPolicy,
    ancestorFrozenPolicy, ordinaryParityRosserPolicy, oddFirstExitPolicy,
    rosserAncestor, ImbalancedChen.P5OriginalCommonRefinedConstructor.level5]


/-- Precisely the depth-five historical prefixes whose actual newly shared
fourth ancestor differs from the old inherited fourth seed. This is a
remainder set, not a claim that it is empty or negligible. -/
def changedParentPrefixes
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega N : ℝ) : Set (List ℕ) :=
  {pre | pre.length = 5 ∧
    ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent4
      (sourceData rows4 licensed4 e q chi omega) N (rosserAncestor 4 pre) ≠
        inherited4 e chi (refinedMesh q) omega N rows4 licensed4 pre}

/-- Outside the exact changed-parent remainder, the actual common fifth
finite maximum equals the original fifth finite maximum on the SAME rows,
the SAME selected original mask, and the SAME pointwise eligibility tests.
No changed-parent mass or gain is discarded by this equality. -/
theorem common_exponent5_eq_original_off_changed_parent
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega N : ℝ)
    (pre : List ℕ) (hlen : pre.length = 5)
    (hnot : pre ∉ changedParentPrefixes rows4 licensed4 e q chi omega N) :
    ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent5
      (sourceData rows4 licensed4 e q chi omega) N pre =
        ImbalancedChen.P1OriginalVariableFifthContinuation.exponent5
          e chi (refinedMesh q) omega N rows4 licensed4
          (globalOwners e q chi omega) (licensedRows e q chi omega) pre := by
  have hseed :
      ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent4
        (sourceData rows4 licensed4 e q chi omega) N (rosserAncestor 4 pre) =
          inherited4 e chi (refinedMesh q) omega N rows4 licensed4 pre := by
    by_contra h
    exact hnot ⟨hlen, h⟩
  simp only [ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent5,
    sourceData, ImbalancedChen.P1OriginalVariableFifthContinuation.exponent5,
    if_pos hlen]
  exact congrArg (fun seed : ℝ =>
    finiteMax (licensedRows e q chi omega)
      (fun r => eligible e chi (refinedMesh q) omega
        (globalOwners e q chi omega) r (primeHistoryLogCoordinates N 5 pre))
      (fun r => candidate (e : ℝ) r.selected (primeHistoryLogCoordinates N 5 pre))
      seed) hseed

end
end ImbalancedChen.P1HistoricalFifthCommonExponentAdmission
