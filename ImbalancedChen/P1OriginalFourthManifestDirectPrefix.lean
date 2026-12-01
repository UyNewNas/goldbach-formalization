import ImbalancedChen.P1OriginalFourthManifestDirectFirst750
import ImbalancedChen.P1OriginalFourthManifestDirectSecond750

namespace ImbalancedChen.P1OriginalFourthManifestDirectGeometry

open P1OriginalFourthArchiveWireSource

attribute [local irreducible] originalFourthLiteral originalFourthWireRows

private theorem take_append_take_drop {α : Type} (rows : List α) (n m : ℕ) :
    rows.take n ++ (rows.drop n).take m = rows.take (n + m) := by
  induction n generalizing rows with
  | zero => simp
  | succ n ih =>
    cases rows with
    | nil => simp
    | cons row rows =>
      simp only [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.cons_append, ih]

theorem firstManifest_prefix_admitted :
    (originalFourthWireRows.take 1500).length = 1500 ∧
      ∀ row ∈ originalFourthWireRows.take 1500, originalAdmission4 row.toProducerRow := by
  refine ⟨?_, ?_⟩
  · simp [originalFourth_wire_source.2.1]
  · intro row hrow
    have hmem : row ∈ originalFourthWireRows.take 750 ++
        (originalFourthWireRows.drop 750).take 750 := by
      rw [take_append_take_drop]
      exact hrow
    rcases List.mem_append.mp hmem with hleft | hright
    · have hp := archiveBlock_admitted_direct 0 750 firstManifest_prefix_first750
      exact hp row (by simpa only [List.drop_zero] using hleft)
    · exact archiveBlock_admitted_direct 750 750 firstManifest_prefix_second750 row hright

end ImbalancedChen.P1OriginalFourthManifestDirectGeometry
