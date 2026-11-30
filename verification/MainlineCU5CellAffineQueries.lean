import ImbalancedChen.P5OriginalU5CellAffineQueries

open Set
open ImbalancedChen.Part5OriginalUpsilon5CausalDictionary
open ImbalancedChen.P5OriginalU5PairMesh ImbalancedChen.P5OriginalU5CellAffineQueries

example {p : Index 512} {j : Fin 4} (hc : planeCheck p j) {lo hi : ℝ}
    (hl : lo ≤ lowerEndpoint 512 p (residualOffset j / a) (firstCoeff j / a) (secondCoeff j / a))
    (hu : upperEndpoint 512 p (residualOffset j / a) (firstCoeff j / a) (secondCoeff j / a) ≤ hi)
    {x : Fin 2 → ℝ} (hx : x ∈ cell 512 p) :
    residualOffset j / a + (firstCoeff j / a) * x 0 + (secondCoeff j / a) * x 1 ∈ Icc lo hi ∧
      residualOffset j / a + (firstCoeff j / a) * x 0 + (secondCoeff j / a) * x 1 ≤ argument x :=
  residual_plane_query_on_cell (by norm_num) hc hl hu hx

#print axioms residual_plane_query_on_cell
