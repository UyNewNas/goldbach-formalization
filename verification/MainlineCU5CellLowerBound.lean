import ImbalancedChen.P5OriginalU5CellLowerBound

open Set MeasureTheory
open ImbalancedChen ImbalancedChen.Part5OriginalUpsilon5CausalDictionary
open ImbalancedChen.P5OriginalU5PairMesh ImbalancedChen.P5OriginalU5CellLowerBound
open scoped BigOperators

example {p : Index 512} {c b d lo hi fLo fHi v top : ℝ}
    (hlo : 2 ≤ lo) (hhi : lo < hi)
    (hquery : ∀ x ∈ cell 512 p, c + b * x 0 + d * x 1 ∈ Icc lo hi ∧
      c + b * x 0 + d * x 1 ≤ argument x)
    (hfl : fLo ≤ thirdTailLowerFactor lo) (hfh : fHi ≤ thirdTailLowerFactor hi)
    (hv : 0 ≤ v) (hfloor : ∀ x ∈ cell 512 p, v ≤ adoptedH248Floor (argument x))
    (hTop : ∀ x ∈ cell 512 p, residual x ≤ top) :
    let M := mass 512 p
    let J := c * M + b * firstMoment 512 p + d * secondMoment 512 p
    (4 / a) * ((fLo * (hi * M - J) + fHi * (J - lo * M)) / (hi - lo)) + (4 * v / top) * M ≤
      ∫ x in cell 512 p, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i :=
  cell_integral_ge_of_affine_chord (by norm_num) hlo hhi hquery hfl hfh hv hfloor hTop

#print axioms cell_integral_ge_of_affine_chord
