import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0TailArithmetic
import ImbalancedChen.P2OriginalCompactQ80NodeBlocks0624To0639
import LeafPilot

/-! Complete source candidate for the original leaf0 numeric endpoint.
Acceptance is BLOCKED until the existing NodeBlocks import closure is
restored or independently rebuilt and this exact source is checked.
No assumption or placeholder stands in for that old certified theorem. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0TailNumeric

open Set MeasureTheory
open P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DQuery
open P2OriginalCompactPrimitive2DLeaf0Tail
open P2OriginalCompactPrimitive2DLeaf0TailArithmetic
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DSoundness
open OriginalThirdCompactPartitionSourceOnly

theorem tailPoint_values :
    tailPoint.lo = 339381432465928011196120 ∧
    tailPoint.hi = 339381433519305680475549 := by
  have hnode :
      lookup tableArray 196608 =
        (⟨4072577189591136134353447,4072577200158305708266192,
          4072577193963467001384096,4072577202231668165706581⟩ :
          P2HistoricSieveTableSemantics.HistoricNode) := by
    rw [tableArray_lookup,
      ← P2OriginalCompactQ80EncloserSourceOnly.sourceTable_eq_historical]
    exact P2OriginalCompactQ80CertifiedNodes.sourceTable_196608
  unfold tailPoint
  rw [hnode]
  constructor <;> decide +kernel

theorem tailGap_exact : tailGap = 1053377669279429 := by
  unfold tailGap
  rw [tailPoint_values.1,tailPoint_values.2]
  norm_num

theorem tailInner_exact : tailInner = 38630362268565331 := by
  unfold tailInner
  rw [tailGap_exact]
  exact tailInner_literal

theorem tailLeafCharge_exact : tailLeafCharge = 16125661723914382 := by
  unfold tailLeafCharge
  rw [tailInner_exact]
  exact tailLeaf_literal

theorem originalLeaf0_numeric :
    (∫ t in leafRegion _root_.leaf0,compactKernel t) ≤
      q80 16125661723914382 := by
  have h := leaf0_tail_bound
  rw [tailLeafCharge_exact] at h
  exact h

end ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0TailNumeric

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0TailNumeric.originalLeaf0_numeric
