import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0D10

/-!
F031: the same original compact integral and the already accepted leaf0.

This isolates the three compact-integral steps of the earlier assembly from
the independent four-cost dictionary imports. The actual remainder is retained
as an integral; no bound for it is assumed. The closed common face is handled
by the existing compact_integral_closed_split theorem.
-/

namespace ImbalancedChen.P4AOriginalCompactLeaf0Split

noncomputable section
open Set MeasureTheory
open OriginalThirdCompactPartitionSourceOnly
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DLeaf0Tail
open P2OriginalCompactPrimitive2DSoundness
open OriginalThirdFiniteReserveSourceOnly

/-- The entire original compact region to the right of the accepted leaf0. -/
def leaf0RemainderRegion : Set Point :=
  compactRegion ∩ {t : Point | (1617 / 102400 : ℝ) ≤ t 0}

/-- The other three bounds of the first square follow from 1/100 ≤ z ≤ y ≤ x. -/
theorem leaf0_region_eq_xcut :
    leafRegion leaf0 =
      compactRegion ∩ {t : Point | t 0 ≤ (1617 / 102400 : ℝ)} := by
  ext t
  change
    (t ∈ compactRegion ∧
      ((leaf0.x0 : ℝ) ≤ t 0 ∧ t 0 ≤ (leaf0.x1 : ℝ)) ∧
      ((leaf0.y0 : ℝ) ≤ t 1 ∧ t 1 ≤ (leaf0.y1 : ℝ))) ↔
    (t ∈ compactRegion ∧ t 0 ≤ (1617 / 102400 : ℝ))
  norm_num [leaf0]
  intro ht
  constructor
  · rintro ⟨hx, _hy⟩
    exact hx.2
  · intro hx
    have hcut : (1 / 100 : ℝ) ≤ t 2 := ht.2
    have hzy : t 2 ≤ t 1 := ht.1.1.2.2.1
    have hyx : t 1 ≤ t 0 := ht.1.1.2.2.2.1
    exact ⟨⟨hcut.trans (hzy.trans hyx), hx⟩,
      ⟨hcut.trans hzy, hyx.trans hx⟩⟩

/-- Exact splitting of the original actual compact correction. -/
theorem originalCompactThird_eq_leaf0_add_remainder :
    originalCompactThirdCorrection =
      (∫ t in leafRegion leaf0, compactKernel t) +
        (∫ t in leaf0RemainderRegion, compactKernel t) := by
  calc
    originalCompactThirdCorrection = ∫ t in compactRegion, compactKernel t :=
      OriginalThirdCompactEndpointSourceOnly.originalCompactThirdCorrection_eq_literal_closed_compact
    _ = _ := by
      have hsplit := compact_integral_closed_split
        measurableSet_compactRegion (fun _ ht => ht) 0 (1617 / 102400 : ℝ)
      rw [← leaf0_region_eq_xcut] at hsplit
      exact hsplit

/-- Consume the accepted D10 leaf bound once; retain the complete actual remainder. -/
theorem originalCompactThird_le_leaf0_add_remainder :
    originalCompactThirdCorrection ≤ q80 16125661723914382 +
      (∫ t in leaf0RemainderRegion, compactKernel t) := by
  rw [originalCompactThird_eq_leaf0_add_remainder]
  exact _root_.add_le_add
    P2OriginalCompactPrimitive2DLeaf0D10.originalLeaf0_numeric le_rfl

end
end ImbalancedChen.P4AOriginalCompactLeaf0Split
