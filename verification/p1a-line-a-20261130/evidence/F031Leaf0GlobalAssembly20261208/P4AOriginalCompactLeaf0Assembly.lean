import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0D10
import ImbalancedChen.P4AAll22ActualCompactPositiveBinding

/-!
SOURCE_ONLY / UNCOMPILED. F031, same original compact integral and leaf0.

The accepted leaf0 endpoint is consumed by the original closed split and
then by the actual four-positive-term bound. The complete right-hand region
remains an explicit integral. No numerical bound for that region is assumed.
The shared closed face is handled by compact_integral_closed_split.
-/

namespace ImbalancedChen.P4AOriginalCompactLeaf0Assembly

noncomputable section
open Set MeasureTheory
open OriginalThirdCompactPartitionSourceOnly
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DLeaf0Tail
open P2OriginalCompactPrimitive2DSoundness
open P4AAll22ActualCompactPositiveBindingSourceOnly

/-- The entire original compact region to the right of the accepted leaf0.
Its boundary is deliberately closed, as in the existing split theorem. -/
def leaf0RemainderRegion : Set Point :=
  compactRegion ∩ {t : Point | (1617 / 102400 : ℝ) ≤ t 0}

/-- On the original ordered region, the first square leaf is exactly the
left x cut: the other three x/y bounds follow from 1/100 ≤ z ≤ y ≤ x. -/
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
  constructor
  · rintro ⟨ht, hx, _hy⟩
    exact ⟨ht, hx.2⟩
  · rintro ⟨ht, hx⟩
    have hcut : (1 / 100 : ℝ) ≤ t 2 := ht.2
    have hzy : t 2 ≤ t 1 := ht.1.1.2.2.1
    have hyx : t 1 ≤ t 0 := ht.1.1.2.2.2.1
    exact ⟨ht, ⟨hcut.trans (hzy.trans hyx), hx⟩,
      ⟨hcut.trans hzy, hyx.trans hx⟩⟩

/-- Exact splitting of the actual compact correction. The original
old-cube gate, ordering and z cutoff occur in both pieces unchanged. -/
theorem actualCompactThird_eq_leaf0_add_remainder :
    actualCompactThird =
      (∫ t in leafRegion leaf0, compactKernel t) +
        (∫ t in leaf0RemainderRegion, compactKernel t) := by
  calc
    actualCompactThird = ∫ t in compactRegion, compactKernel t :=
      OriginalThirdCompactEndpointSourceOnly.originalCompactThirdCorrection_eq_literal_closed_compact
    _ = _ := by
      have hsplit := compact_integral_closed_split
        measurableSet_compactRegion (fun _ ht => ht) 0 (1617 / 102400 : ℝ)
      rw [← leaf0_region_eq_xcut] at hsplit
      exact hsplit

/-- Consume the already accepted D10-based endpoint exactly once. No sign
or bound for the remaining integral is needed for this inequality. -/
theorem actualCompactThird_le_leaf0_add_remainder :
    actualCompactThird ≤ q80 16125661723914382 +
      (∫ t in leaf0RemainderRegion, compactKernel t) := by
  rw [actualCompactThird_eq_leaf0_add_remainder]
  exact add_le_add_right
    P2OriginalCompactPrimitive2DLeaf0D10.originalLeaf0_numeric _

/-- The existing F031 four-term consumer with its first compact piece
paid by the accepted leaf0 bound. All other compact costs remain explicit. -/
theorem actualPositiveFour_le_certified_costs_leaf0_remainder :
    actualPositiveFour ≤
      (2000 / 299 + 7179974843999672947 / 2^73 +
        319683857488126290909150567 / 2^111 : ℝ) +
      q80 16125661723914382 +
        (∫ t in leaf0RemainderRegion, compactKernel t) := by
  calc
    actualPositiveFour ≤
        (2000 / 299 + 7179974843999672947 / 2^73 +
          319683857488126290909150567 / 2^111 : ℝ) + actualCompactThird :=
      actualPositiveFour_le_certified_costs_add_actual_compact
    _ ≤ _ := by
      simpa only [add_assoc] using add_le_add_left
        actualCompactThird_le_leaf0_add_remainder
        (2000 / 299 + 7179974843999672947 / 2^73 +
          319683857488126290909150567 / 2^111 : ℝ)

end
end ImbalancedChen.P4AOriginalCompactLeaf0Assembly
