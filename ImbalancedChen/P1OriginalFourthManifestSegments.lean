import ImbalancedChen.P1OriginalFourthGeometryBlocks

/-!
The fourth archive manifest measures a segment's start and length in
17-byte records. Byte slices and wire-list slices use the same indices.
-/
namespace ImbalancedChen.P1OriginalFourthManifestSegments

open P1OriginalFourthArchiveWireSource
open P1OriginalFourthPackedTable
open P1OriginalFourthPackedArithmeticSoundness
open P1OriginalFourthIntegerGeometryAdmission

private theorem encodeRows_split (rows : List FourthWireRow) (n : ℕ) :
    (encodeRows rows).take (17 * n) = encodeRows (rows.take n) ∧
      (encodeRows rows).drop (17 * n) = encodeRows (rows.drop n) := by
  by_cases hn : n ≤ rows.length
  · have hsplit := congrArg encodeRows (List.take_append_drop n rows)
    rw [encodeRows_append] at hsplit
    have hsize : (encodeRows (rows.take n)).length = 17 * n := by
      simp [encodeRows_length, Nat.min_eq_left hn]
    rw [← hsplit]
    exact ⟨List.take_left' hsize, List.drop_left' hsize⟩
  · have hle : rows.length ≤ n := by omega
    have hbytes : (encodeRows rows).length ≤ 17 * n := by
      rw [encodeRows_length]
      omega
    constructor
    · rw [List.take_of_length_le hbytes, List.take_of_length_le hle]
    · rw [List.drop_eq_nil_of_le hbytes, List.drop_eq_nil_of_le hle]
      rfl

noncomputable def archiveBlockBytes (start count : ℕ) : List ℕ :=
  (originalFourthBytes.drop (17 * start)).take (17 * count)

noncomputable def archiveBlockGeometryCheck (start count : ℕ) : Bool :=
  match decodeWireRows (archiveBlockBytes start count) with
  | none => false
  | some rows => rows.all (fun r => integerGeometryAccept (toCommonRow r))

/-- The prefix tested below is a bounded initial part of manifest segment zero. -/
private theorem firstSegmentPrefixCheck : archiveBlockGeometryCheck 0 150 = true := by decide

attribute [local irreducible] originalFourthLiteral originalFourthWireRows

/-- At every record-aligned byte offset, the original decoder recovers
exactly the corresponding wire-list slice in original order. -/
theorem decode_archiveBlock (start count : ℕ) :
    decodeWireRows (archiveBlockBytes start count) =
      some ((originalFourthWireRows.drop start).take count) := by
  rw [archiveBlockBytes, ← originalFourth_wire_source.2.2,
    (encodeRows_split _ _).2, (encodeRows_split _ _).1, decodeWireRows_encodeRows]

theorem archiveBlock_admitted (start count : ℕ)
    (hcheck : archiveBlockGeometryCheck start count = true) :
    ∀ r ∈ (originalFourthWireRows.drop start).take count, originalAdmission4 r.toProducerRow := by
  rw [archiveBlockGeometryCheck, decode_archiveBlock] at hcheck
  intro r hr
  have hpass := List.all_eq_true.mp hcheck r hr
  have htail : r ∈ originalFourthWireRows.drop start := by
    rw [← List.take_append_drop count (originalFourthWireRows.drop start)]
    exact List.mem_append.mpr (Or.inl hr)
  have hmem : r ∈ originalFourthWireRows := by
    rw [← List.take_append_drop start originalFourthWireRows]
    exact List.mem_append.mpr (Or.inr htail)
  exact ⟨r, hmem, rfl, hpass⟩

theorem firstSegment_prefix_admitted :
    (originalFourthWireRows.take 150).length = 150 ∧
      ∀ r ∈ originalFourthWireRows.take 150, originalAdmission4 r.toProducerRow := by
  refine ⟨?_, ?_⟩
  · simp [originalFourth_wire_source.2.1]
  · simpa only [List.drop_zero] using archiveBlock_admitted 0 150 firstSegmentPrefixCheck

end ImbalancedChen.P1OriginalFourthManifestSegments
