import ImbalancedChen.P1OriginalFourthManifestSegments
import ImbalancedChen.P1OriginalFourthGapCheck

/-!
Apply the direct integer geometry checker to slices of the original wire
archive, retaining the existing ordered interpretation and admission predicate.
-/
namespace ImbalancedChen.P1OriginalFourthManifestDirectGeometry

open P1OriginalFourthArchiveWireSource
open P1OriginalFourthManifestSegments
open P1OriginalFourthPackedTable
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow)
open P1OriginalFourthGapCheck

noncomputable def blockGeometryCheckDirect (start count : ℕ) : Bool :=
  match decodeWireRows (archiveBlockBytes start count) with
  | none => false
  | some rows => rows.all (fun row => passesGeometryDirect (toCommonRow row))

theorem blockGeometryCheckDirect_eq (start count : ℕ) :
    blockGeometryCheckDirect start count = archiveBlockGeometryCheck start count := by
  unfold blockGeometryCheckDirect archiveBlockGeometryCheck
  cases decodeWireRows (archiveBlockBytes start count) with
  | none => rfl
  | some rows =>
    exact congrArg (List.all rows) (funext fun row => passesGeometryDirect_eq (toCommonRow row))

theorem archiveBlock_admitted_direct (start count : ℕ)
    (h : blockGeometryCheckDirect start count = true) :
    ∀ row ∈ (originalFourthWireRows.drop start).take count, originalAdmission4 row.toProducerRow := by
  rw [blockGeometryCheckDirect_eq] at h
  exact archiveBlock_admitted start count h

end ImbalancedChen.P1OriginalFourthManifestDirectGeometry
