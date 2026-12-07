import Block0015
open ImbalancedChen.P2OriginalCompactPrimitive2DFast
open ImbalancedChen.P2OriginalCompactPrimitive2DSoundness
open F031CheckedRows
theorem F031CheckedRows.primitive2048_actual :
    q80 4357309510574715442850 ≤ primitive (grid 2048 : ℝ) ∧
    primitive (grid 2048 : ℝ) ≤ q80 4357309577822307367188 := by
  have h := fastPrimitive_sound 2048
  rw [primitive0015] at h
  exact h
#print axioms F031CheckedRows.primitive2048_actual
