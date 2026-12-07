import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0Tail

/-! Exact arithmetic for the original leaf0 tail candidate.
This file certifies only log rounding, the literal tail-width charge and
the final integer ceil. Binding the literal width to the actual tailPoint
is a separate dependency; no physical leaf endpoint is claimed here. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0TailArithmetic

open P2OriginalCompactPrimitive2DLeaf0Tail
open P2OriginalCompactPrimitive2DFringe
open P2OriginalCompactPrimitive2DLogMoments
open P2OriginalCompactPrimitive2DOuter

theorem logWidth_values :
    (logWidth (1/100) (1617/102400)).lo =
      552305079500840328640998 ∧
    (logWidth (1/100) (1617/102400)).hi =
      552305079500840328641063 := by
  decide +kernel

theorem tailInner_literal :
    ⌈(right leaf0-left leaf0)*(1053377669279429:ℚ)⌉ =
      (38630362268565331:ℤ) := by
  decide +kernel

theorem tailLeaf_literal :
    roundedBoxCharge leaf0 true 38630362268565331 =
      16125661723914382 := by
  simp only [roundedBoxCharge,leaf0,logWidth_values.2,if_true]
  decide +kernel

end ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0TailArithmetic

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0TailArithmetic.logWidth_values
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0TailArithmetic.tailLeaf_literal
