import ImbalancedChen.P1OriginalFourthHullBinding
import ImbalancedChen.P1OriginalFourthIndexedArchive

/-!
Read an original archive slice by its indexed byte window, then check
one hull owner for every original row occurrence in order.
-/
namespace ImbalancedChen.P1OriginalFourthDenseHullAdmission

open P1OriginalFourthArchiveWireSource
open P1OriginalFourthIndexedArchive
open P1OriginalFourthHullBinding
open P1OriginalFourthManifestSegments (archiveBlockBytes)
open P1OriginalFourthPackedTable (decodeWireRows)
open P1HistoricalFifthSigned64Payload (encodeNatLE)

noncomputable def packedOwnerIds (blocks : List (ℕ × ℕ)) : List ℕ :=
  blocks.flatMap fun block => encodeNatLE block.1 block.2

noncomputable def checkDenseArchiveBindingsIndexed (hulls : Array CheckedHull)
    (start count : ℕ) (ids : List ℕ) : Bool :=
  match decodeWireRows (archiveBlockBytesIndexed start count) with
  | none => false
  | some rows => checkBindings hulls rows (ids.map some)

theorem checkDenseArchiveBindingsIndexed_eq (hulls : Array CheckedHull)
    (start count : ℕ) (ids : List ℕ) :
    checkDenseArchiveBindingsIndexed hulls start count ids =
      checkArchiveBindings hulls start count (ids.map some) := by
  unfold checkDenseArchiveBindingsIndexed checkArchiveBindings
  rw [archiveBlockBytesIndexed_eq]
  all_goals cases decodeWireRows (archiveBlockBytes start count) <;> rfl

attribute [local irreducible] originalFourthLiteral originalFourthWireRows

def AdmitsArchiveRange (start count : ℕ) : Prop :=
  ∀ offset < count, ∃ row, originalFourthWireRows[start + offset]? = some row ∧
      originalAdmission4 row.toProducerRow

theorem admitsIndexedRange (hulls : Array CheckedHull)
    (start count : ℕ) (ids : List ℕ) (hRange : start + count ≤ originalFourthWireRows.length)
    (hcheck : checkDenseArchiveBindingsIndexed hulls start count ids = true) :
    AdmitsArchiveRange start count := by
  rw [checkDenseArchiveBindingsIndexed_eq] at hcheck
  intro offset hoffset
  obtain ⟨_, row, _, hrow, hadmit⟩ :=
    archiveFullBinding_sound hulls start count ids hRange hcheck offset hoffset
  exact ⟨row, hrow, hadmit⟩

/-- Adjacent certified intervals cover their concatenation without omitting
or duplicating any archive position. -/
theorem admitsArchiveRange_append {start left right : ℕ}
    (hl : AdmitsArchiveRange start left) (hr : AdmitsArchiveRange (start + left) right) :
    AdmitsArchiveRange start (left + right) := by
  intro offset hoffset
  by_cases h : offset < left
  · exact hl offset h
  · obtain ⟨row, hrow, hadmit⟩ := hr (offset - left) (by omega)
    rw [show (start + left) + (offset - left) = start + offset by omega] at hrow
    exact ⟨row, hrow, hadmit⟩

end ImbalancedChen.P1OriginalFourthDenseHullAdmission
