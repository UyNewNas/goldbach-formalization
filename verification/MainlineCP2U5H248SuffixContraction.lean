import ImbalancedChen.P2OriginalU5H248SuffixContraction

open ImbalancedChen.Part5OriginalUpsilon5CausalDictionary
open ImbalancedChen.P2OriginalU5H248SuffixContraction
open MeasureTheory Set

example : anchorCells.card = 23 := anchorCells_card

example (H h : ℝ → ℝ)
    (hH : AntitoneOn H (Icc (1 : ℝ) 5)) (hh : AntitoneOn h (Icc (2 : ℝ) 5))
    (hH0 : ∀ s ∈ Icc (1 : ℝ) 5, 0 ≤ H s) (hh0 : ∀ s ∈ Icc (2 : ℝ) 5, 0 ≤ h s)
    (hHint : IntervalIntegrable (fun u => H u / u) volume 1 5)
    (hhint : IntervalIntegrable (fun u => h u / u) volume 2 5)
    (hLower : ∀ s ∈ Icc (2 : ℝ) 5, (∫ u in (s - 1)..5, H u / u) ≤ h s)
    (hUpper : ∀ s ∈ Icc (3 : ℝ) 5, (∫ u in (s - 1)..5, h u / u) ≤ H s)
    (hanchor : ∀ i ∈ anchorCells, floorValue archivedUpperNumerators i ≤ H (floorGrid (i.val + 1)))
    {x : Fin 2 → ℝ} (hx : x ∈ triangle) : adoptedH248Floor (argument x) ≤ h (argument x) :=
  adopted_floor_le_from_anchors H h hH hh hH0 hh0 hHint hhint hLower hUpper hanchor hx

#print axioms archived_endpoints_from_anchors
#print axioms adopted_floor_le_from_anchors
