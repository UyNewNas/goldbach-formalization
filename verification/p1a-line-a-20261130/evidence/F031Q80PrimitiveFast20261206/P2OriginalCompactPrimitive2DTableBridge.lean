import ImbalancedChen.P2OriginalCompactQ80Table
import ImbalancedChen.P2OriginalCompactPrimitive2DSoundness

/-! Exact source-table instantiation of the already proved primitive prefix
recurrence. No point-enclosure or table-validity premise remains. This is a
symbolic enclosure theorem; evaluation of the complete concrete prefix
and the outer compact integral certificate remain separate. -/

namespace ImbalancedChen.P2OriginalCompactPrimitive2DTableBridge

open P2HistoricSieveTableSemantics
open P2OriginalCompactQ80TableSourceOnly
open P2OriginalCompactPrimitive2DSoundness

def sourceEndpointLo (i : ℕ) : ℤ :=
  (point 16384 12 (32768+(i:ℤ)) 16384).lo

def sourceMidHi (i : ℕ) : ℤ :=
  (point 16384 12 (65537+2*(i:ℤ)) 32768).hi

private theorem value_eq_q80 (z : ℤ) : value z = q80 z := by
  norm_num [value, scale, q80]

theorem sourceEndpointLo_sound (i : ℕ) :
    q80 (sourceEndpointLo i) ≤ actualExtendedThirdLowerFactor (grid i:ℝ) := by
  have h := (I80_contains_iff _ _).mp
    (point12_contains_actual (32768+(i:ℤ)) 16384 (by norm_num))
  rw [value_eq_q80] at h
  have he : ((32768+(i:ℤ):ℤ):ℝ)/(16384:ℤ) = (grid i:ℝ) := by
    simp [grid]
    ring
  rw [he] at h
  exact h.1

theorem sourceMidHi_sound (i : ℕ) :
    actualExtendedThirdLowerFactor (((grid i:ℝ)+(grid (i+1):ℝ))/2)
      ≤ q80 (sourceMidHi i) := by
  have h := (I80_contains_iff _ _).mp
    (point12_contains_actual (65537+2*(i:ℤ)) 32768 (by norm_num))
  rw [value_eq_q80] at h
  have he : ((65537+2*(i:ℤ):ℤ):ℝ)/(32768:ℤ) =
      ((grid i:ℝ)+(grid (i+1):ℝ))/2 := by
    simp [grid, Nat.cast_add]
    ring
  rw [he] at h
  simpa only [value_eq_q80, sourceMidHi] using h.2

def sourcePrimitive (n : ℕ) : ℤ × ℤ :=
  primitivePrefix sourceEndpointLo sourceMidHi n

/-- Unconditional enclosure of every original-grid primitive prefix, using
the original maximum-12 Q80 recurrence and genuine sieve factors. -/
theorem sourcePrimitive_sound (n : ℕ) :
    q80 (sourcePrimitive n).1 ≤ primitive (grid n:ℝ) ∧
      primitive (grid n:ℝ) ≤ q80 (sourcePrimitive n).2 :=
  prefix_sound sourceEndpointLo sourceMidHi n
    (fun i _ => sourceEndpointLo_sound i) (fun i _ => sourceMidHi_sound i)

end ImbalancedChen.P2OriginalCompactPrimitive2DTableBridge

#print axioms ImbalancedChen.P2OriginalCompactQ80TableSourceOnly.table12_encloses_actual
#print axioms ImbalancedChen.P2OriginalCompactQ80TableSourceOnly.point12_contains_actual
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DTableBridge.sourcePrimitive_sound
