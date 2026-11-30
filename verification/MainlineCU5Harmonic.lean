import ImbalancedChen.P5OriginalU5ResidualBoxBounds

open Filter MeasureTheory Topology
open scoped BigOperators
open ImbalancedChen ImbalancedChen.Part5OriginalUpsilon5CausalDictionary

example :
    Tendsto (fun N : ℕ =>
      ∑ t ∈ chenY5PrimeSelector N ((N : ℝ) ^ (417 / 5000 : ℝ))
        ((N : ℝ) ^ (19 / 125 : ℝ)),
          kernel adoptedH248Floor (actualPrimeTupleLog N ![t.1, t.2]) /
            (Nat.totient (t.1 * t.2) : ℝ)) atTop
      (𝓝 (∫ x in triangle, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i)) := by
  simpa only [nativeEnhancedHarmonic, a, h] using tendsto_nativeEnhancedHarmonic_adoptedH248

#print axioms tendsto_nativeEnhancedHarmonic_adoptedH248

example {lo hi x : Fin 2 → ℝ} (hlo : lo ∈ currentCube) (hhi : hi ∈ currentCube)
    (hlx : lo ≤ x) (hxh : x ≤ hi) :
    argument x ∈ Set.Icc (argument hi) (argument lo) :=
  argument_mem_Icc_of_coordinate_box hlo hhi hlx hxh

#print axioms argument_mem_Icc_of_coordinate_box
