import Block0007
open ImbalancedChen.P2OriginalCompactPrimitive2DFast
open ImbalancedChen.P2OriginalCompactPrimitive2DSoundness
open F031CheckedRows
/-- Exact original 1024-cell primitive endpoint, consuming the existing analytic enclosure. -/
theorem F031CheckedRows.primitive1024_actual :
    q80 1133248025017407438706 ≤ primitive (grid 1024 : ℝ) ∧
    primitive (grid 1024 : ℝ) ≤ q80 1133248059357468101078 := by
  have h := fastPrimitive_sound 1024
  rw [primitive0007] at h
  exact h
#print axioms F031CheckedRows.primitive1024_actual
