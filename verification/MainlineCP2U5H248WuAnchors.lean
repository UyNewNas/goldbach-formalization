import ImbalancedChen.P2OriginalU5H248WuAnchors

open ImbalancedChen.Part5OriginalUpsilon5CausalDictionary
open ImbalancedChen.P2OriginalU5H248SuffixContraction
open ImbalancedChen.P2OriginalU5H248WuAnchors
open Set Wu2008DoubleSieve

example {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (ha : ∀ i ∈ anchorCells,
      floorValue archivedUpperNumerators i ≤ wuImprovementLimit true δ (floorGrid (i.val + 1))) :
    (∀ i : Fin 200, floorValue archivedUpperNumerators i ≤
      wuImprovementLimit true δ (floorGrid (i.val + 1))) ∧
    ∀ i : Fin 200, 50 ≤ i.val → floorValue adoptedH248Numerators i ≤
      wuImprovementLimit false δ (floorGrid (i.val + 1)) :=
  wu_archived_endpoints_from_anchors hδ hδhi ha

example {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (ha : ∀ i ∈ anchorCells,
      floorValue archivedUpperNumerators i ≤ wuImprovementLimit true δ (floorGrid (i.val + 1)))
    {x : Fin 2 → ℝ} (hx : x ∈ triangle) :
    adoptedH248Floor (argument x) ≤ wuImprovementLimit false δ (argument x) :=
  wu_adopted_floor_le_from_anchors hδ hδhi ha hx

#print axioms wu_archived_endpoints_from_anchors
#print axioms wu_adopted_floor_le_from_anchors
