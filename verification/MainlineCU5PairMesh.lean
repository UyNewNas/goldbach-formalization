import ImbalancedChen.P5OriginalU5PairMesh

open Set MeasureTheory
open ImbalancedChen.P5OriginalU5PairMesh
open ImbalancedChen.Part5OriginalUpsilon5CausalDictionary
open scoped BigOperators

example : (orderedIndices 512).card = 131328 := orderedIndices_card_512

example {m : ℕ} (hm : 0 < m) : triangle = ⋃ p ∈ orderedIndices m, cell m p :=
  triangle_eq_union hm

example :
    (∫ x in triangle, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i) =
      ∑ p ∈ orderedIndices 512, ∫ x in cell 512 p,
        canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i :=
  adopted_integral_eq_sum_cells (by norm_num)

example {m : ℕ} (hm : 0 < m) (p : Index m) {v : ℝ}
    (hbound : ∀ i : Fin 200,
      floorGrid i.val ≤ argument ![endpoint m p.1.val, endpoint m p.2.val] →
      argument ![endpoint m (p.1.val + 1), endpoint m (p.2.val + 1)] ≤ floorGrid (i.val + 1) →
      v ≤ floorValue adoptedH248Numerators i)
    {x : Fin 2 → ℝ} (hx : x ∈ cell m p) : v ≤ adoptedH248Floor (argument x) :=
  le_adopted_floor_on_cell hm p hbound hx

#print axioms orderedIndices_card_512
#print axioms adopted_integral_eq_sum_cells
#print axioms le_adopted_floor_on_cell
