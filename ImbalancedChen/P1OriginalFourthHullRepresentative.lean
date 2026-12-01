import ImbalancedChen.P1OriginalFourthHullBinding

/-!
One actual mask-9 archive group. Its owner entries retain the order of
the tracked source slice, including unassigned intervening positions.
-/
namespace ImbalancedChen.P1OriginalFourthHullRepresentative

open P1OriginalFourthArchiveWireSource
open P1OriginalFourthHullGeometry
open P1OriginalFourthHullBinding

private def representativeHull : CheckedHull where
  box := ⟨![22528, 21504, 20480, 12288], ![23552, 22528, 21504, 13312], 9⟩
  old := 0
  accepted := by decide
  residual := by
    unfold PositiveOldResidualOn
    decide

/-- Each pair gives the unassigned positions followed by the positions
assigned to the certified hull. Both counts are in archive row units. -/
def representativeOwners : List (Option ℕ) :=
  ([(0, 7), (60, 8), (36, 1), (39, 8), (37, 5), (43, 8),
    (38, 8), (351, 8), (35, 1), (33, 8), (37, 5), (41, 8),
    (38, 8), (41, 8), (43, 8), (610, 8), (35, 5), (39, 8),
    (36, 8), (53, 8), (41, 8), (48, 8), (44, 8), (390, 1),
    (18, 4), (545, 8)] : List (ℕ × ℕ)).flatMap fun run =>
    List.replicate run.1 none ++ List.replicate run.2 (some 0)

theorem representative_counts :
    representativeOwners.length = 2904 ∧
      (representativeOwners.filter Option.isSome).length = 173 := by decide

set_option maxRecDepth 800000 in
set_option maxHeartbeats 8000000 in
private theorem representative_check :
    checkArchiveBindings #[representativeHull] 12084 2904 representativeOwners = true := by decide

attribute [local irreducible] originalFourthLiteral originalFourthWireRows

theorem representative_admitted (offset : ℕ)
    (howner : representativeOwners[offset]? = some (some 0)) :
    ∃ row, originalFourthWireRows[12084 + offset]? = some row ∧
      originalAdmission4 row.toProducerRow :=
  archiveBinding_sound #[representativeHull] 12084 2904 representativeOwners
    offset 0 representative_check howner

end ImbalancedChen.P1OriginalFourthHullRepresentative
