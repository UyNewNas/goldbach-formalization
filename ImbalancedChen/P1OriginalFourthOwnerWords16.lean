import ImbalancedChen.P1OriginalFourthDenseHullAdmission
import ImbalancedChen.P1OriginalFourthGapCheck

/-!
The dense binding accepts arbitrary exact natural-number IDs. This reader
supplies them from two little-endian bytes per occurrence and rejects
malformed words before the original positionwise admission check.
-/
namespace ImbalancedChen.P1OriginalFourthOwnerWords16

open P1OriginalFourthArchiveWireSource
open P1OriginalFourthDenseHullAdmission
open P1OriginalFourthHullBinding (CheckedHull)
open P1OriginalFourthHullGeometry (PositiveOldResidualOn)
open P1OriginalFourthGapCheck (passesGeometryDirect passesGeometryDirect_eq)

def decodeOwnerWords16 : List ℕ → Option (List ℕ)
  | [] => some []
  | low :: high :: rest =>
    if low < 256 ∧ high < 256 then
      (decodeOwnerWords16 rest).map (fun ids => (low + 256 * high) :: ids)
    else none
  | [_] => none

theorem decodeOwnerWords16_shape :
    ∀ bytes ids : List ℕ, decodeOwnerWords16 bytes = some ids →
      bytes.length = 2 * ids.length ∧ ∀ id ∈ ids, id < 65536
  | [], ids, h => by
    have he : [] = ids := Option.some.inj h
    subst ids
    simp
  | [_], _, h => by simp [decodeOwnerWords16] at h
  | low :: high :: rest, ids, h => by
    by_cases hb : low < 256 ∧ high < 256
    · cases ht : decodeOwnerWords16 rest with
      | none => simp [decodeOwnerWords16, hb, ht] at h
      | some tail =>
        have he : (low + 256 * high) :: tail = ids := by
          simpa [decodeOwnerWords16, hb, ht] using h
        subst ids
        obtain ⟨hlen, hids⟩ := decodeOwnerWords16_shape rest tail ht
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        intro id hi
        rcases List.mem_cons.mp hi with hhead | htail
        · rw [hhead]
          omega
        · exact hids id htail
    · simp [decodeOwnerWords16, hb] at h

noncomputable def checkIndexedOwnerBlocks16 (hulls : Array CheckedHull)
    (start count : ℕ) (blocks : List (ℕ × ℕ)) : Bool :=
  match decodeOwnerWords16 (packedOwnerIds blocks) with
  | none => false
  | some ids => checkDenseArchiveBindingsIndexed hulls start count ids

theorem admitsIndexedOwnerBlocks16 (hulls : Array CheckedHull) (start count : ℕ)
    (blocks : List (ℕ × ℕ)) (hRange : start + count ≤ originalFourthWireRows.length)
    (h : checkIndexedOwnerBlocks16 hulls start count blocks = true) :
    AdmitsArchiveRange start count := by
  cases hd : decodeOwnerWords16 (packedOwnerIds blocks) with
  | none => simp [checkIndexedOwnerBlocks16, hd] at h
  | some ids =>
    exact admitsIndexedRange hulls start count ids hRange (by simpa [checkIndexedOwnerBlocks16, hd] using h)

/-- Turn a direct integer-checked hull and its exact old-piece witness
into the existing geometry binder's input. -/
noncomputable def checkedHullFromEndpoints (lo hi : Fin 4 → ℕ) (mask : ℕ) (old : Fin 6)
    (h : passesGeometryDirect ⟨lo, hi, mask⟩ = true)
    (hr : PositiveOldResidualOn ⟨lo, hi, mask⟩ old) : CheckedHull :=
  ⟨⟨lo, hi, mask⟩, old, by simpa only [passesGeometryDirect_eq] using h, hr⟩

end ImbalancedChen.P1OriginalFourthOwnerWords16
