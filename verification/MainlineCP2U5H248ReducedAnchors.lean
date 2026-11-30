import ImbalancedChen.P2OriginalU5H248WuAnchors

open ImbalancedChen.Part5OriginalUpsilon5CausalDictionary
open ImbalancedChen.P2OriginalU5H248SuffixContraction
open ImbalancedChen.P2OriginalU5H248WuAnchors
open Set Wu2008DoubleSieve

example : reducedAnchorCells.card = 22 := reducedAnchorCells_card

example : reducedAnchorCells =
    ({52, 54, 55, 56, 57, 59, 61, 63, 64, 65, 67, 69, 71,
      73, 74, 75, 77, 79, 81, 84, 89, 94} : Finset (Fin 200)) := by decide

example {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (ha : ∀ i ∈ reducedAnchorCells,
      floorValue archivedUpperNumerators i ≤ wuImprovementLimit true δ (floorGrid (i.val + 1))) :
    floorValue archivedUpperNumerators 99 ≤ wuImprovementLimit true δ (floorGrid 100) :=
  (wu_archived_endpoints_from_reduced_anchors hδ hδhi ha).1 99

example {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (ha : ∀ i ∈ reducedAnchorCells,
      floorValue archivedUpperNumerators i ≤ wuImprovementLimit true δ (floorGrid (i.val + 1)))
    {x : Fin 2 → ℝ} (hx : x ∈ triangle) :
    adoptedH248Floor (argument x) ≤ wuImprovementLimit false δ (argument x) :=
  wu_adopted_floor_le_from_reduced_anchors hδ hδhi ha hx

#print axioms archived_endpoints_from_reduced_anchors
#print axioms wu_archived_endpoints_from_reduced_anchors
#print axioms wu_adopted_floor_le_from_reduced_anchors
