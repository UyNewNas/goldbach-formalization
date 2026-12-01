import ImbalancedChen.P1OriginalFourthArchiveWireSource

/-!
The original fourth archive is parsed in wire order. A split at a record
boundary preserves the exact rows and permits independent geometry checks.
-/
namespace ImbalancedChen.P1OriginalFourthGeometryBlocks

open P1OriginalFourthArchiveWireSource
open P1OriginalFourthPackedTable
open P1OriginalFourthPackedParserCompleteness
open P1OriginalFourthPackedArithmeticSoundness
open P1OriginalFourthIntegerGeometryAdmission

theorem decodeWireRows_append_of_parsed {left right : List ℕ}
    {leftRows rightRows : List FourthWireRow}
    (hleft : ValidBytes left) (hright : ValidBytes right)
    (hparseLeft : decodeWireRows left = some leftRows)
    (hparseRight : decodeWireRows right = some rightRows) :
    decodeWireRows (left ++ right) = some (leftRows ++ rightRows) := by
  rw [← encodeRows_decoded left leftRows hleft hparseLeft,
    ← encodeRows_decoded right rightRows hright hparseRight, ← encodeRows_append]
  exact decodeWireRows_encodeRows (leftRows ++ rightRows)

private noncomputable def firstBlockGeometryCheck : Bool :=
  match decodeWireRows (originalFourthBytes.take 255) with
  | none => false
  | some rows => rows.all (fun r => integerGeometryAccept (toCommonRow r))

private theorem firstBlockGeometryCheck_true : firstBlockGeometryCheck = true := by decide

attribute [local irreducible] originalFourthLiteral originalFourthWireRows

/-- The first 15 rows of the tracked archive pass the actual integer
geometry predicate and retain their initial positions in the full wire list. -/
theorem firstBlock_prefix_admitted :
    ∃ rows tail : List FourthWireRow,
      originalFourthWireRows = rows ++ tail ∧ rows.length = 15 ∧
        ∀ r ∈ rows, originalAdmission4 r.toProducerRow := by
  let bytes := originalFourthBytes.take 255
  let rest := originalFourthBytes.drop 255
  have hbytes : bytes ++ rest = originalFourthBytes := List.take_append_drop _ _
  have hvalidBytes : ValidBytes bytes := by
    intro b hb
    apply originalFourthBytes_valid b
    rw [← hbytes]
    exact List.mem_append.mpr (Or.inl hb)
  have hvalidRest : ValidBytes rest := by
    intro b hb
    apply originalFourthBytes_valid b
    rw [← hbytes]
    exact List.mem_append.mpr (Or.inr hb)
  have hlengthBytes : bytes.length = 255 := by
    simp [bytes, originalFourthBytes_length]
  have hlengthRest : rest.length = 17 * 3699112 := by
    norm_num [rest, originalFourthBytes_length]
  obtain ⟨rows, hrows⟩ := decodeWireRows_complete bytes ⟨15, by omega⟩
  obtain ⟨tail, htail⟩ := decodeWireRows_complete rest ⟨3699112, hlengthRest⟩
  have hparse := decodeWireRows_append_of_parsed hvalidBytes hvalidRest hrows htail
  rw [hbytes] at hparse
  have hprefix : originalFourthWireRows = rows ++ tail :=
    Option.some.inj (originalFourth_parse.symm.trans hparse)
  have hcount := (decodeWireRows_sound bytes rows hvalidBytes hrows).2.1
  have hpasses := firstBlockGeometryCheck_true
  change (match decodeWireRows bytes with
    | none => false
    | some rs => rs.all (fun r => integerGeometryAccept (toCommonRow r))) = true at hpasses
  rw [hrows] at hpasses
  refine ⟨rows, tail, hprefix, by omega, ?_⟩
  intro r hr
  refine ⟨r, ?_, rfl, List.all_eq_true.mp hpasses r hr⟩
  rw [hprefix]
  exact List.mem_append.mpr (Or.inl hr)

end ImbalancedChen.P1OriginalFourthGeometryBlocks
