import ImbalancedChen.P5OriginalU5CellMoments

open MeasureTheory
open ImbalancedChen.P5OriginalU5PairMesh
open ImbalancedChen.P5OriginalU5CellMoments
open scoped BigOperators

example {i j : Fin 512} (hij : i < j) :
    (∫ x in cell 512 (i, j), ∏ k, 1 / x k) = logRatio 512 i * logRatio 512 j :=
  offDiagonal_mass (by decide) hij

example {i j : Fin 512} (hij : i < j) :
    (∫ x in cell 512 (i, j), x 0 * ∏ k, 1 / x k) = intervalWidth 512 i * logRatio 512 j :=
  offDiagonal_first (by decide) hij

example {i j : Fin 512} (hij : i < j) :
    (∫ x in cell 512 (i, j), x 1 * ∏ k, 1 / x k) = logRatio 512 i * intervalWidth 512 j :=
  offDiagonal_second (by decide) hij

example (i : Fin 512) :
    (∫ x in cell 512 (i, i), ∏ k, 1 / x k) = logRatio 512 i ^ 2 / 2 :=
  diagonal_mass (by decide) i

example (i : Fin 512) :
    (∫ x in cell 512 (i, i), x 0 * ∏ k, 1 / x k) =
      intervalWidth 512 i - endpoint 512 i.val * logRatio 512 i :=
  diagonal_first (by decide) i

example (i : Fin 512) :
    (∫ x in cell 512 (i, i), x 1 * ∏ k, 1 / x k) =
      endpoint 512 (i.val + 1) * logRatio 512 i - intervalWidth 512 i :=
  diagonal_second (by decide) i

#print axioms offDiagonal_mass
#print axioms offDiagonal_first
#print axioms offDiagonal_second
#print axioms diagonal_mass
#print axioms diagonal_first
#print axioms diagonal_second
