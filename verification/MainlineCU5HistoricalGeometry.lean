import ImbalancedChen.P5OriginalU5HistoricalGeometry

open Set MeasureTheory
open ImbalancedChen.Part5OriginalUpsilon5CausalDictionary
open ImbalancedChen.P5OriginalU5PairMesh ImbalancedChen.P5OriginalU5HistoricalGeometry
open ImbalancedChen.P5OriginalU5HistoricalOrdinary (flatOrdinaryQ80)
open ImbalancedChen.Certificates.P2HistoricQ80DefectLookup (Q ordinaryPlane₀)
open scoped BigOperators

example {p : Index 512} {x : Fin 2 → ℝ} (hx : x ∈ cell 512 p) :
    residual x ∈ Icc ((residualRangeQ 512 p).1 : ℝ) ((residualRangeQ 512 p).2 : ℝ) :=
  residual_mem_residualRangeQ (by decide) hx

example : residualRangeQ 512 (37, 111) = (1040771 / 2560000, 520557 / 1280000) := by
  decide +kernel

example : ((flatOrdinaryQ80 512 (37, 111) (residualRangeQ 512 (37, 111)).1).decodeLo : ℝ) +
      ((correctionQ80 512 (37, 111)).decodeLo : ℝ) ≤
      ∫ x in cell 512 (37, 111), canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i :=
  flatCellQ80_le (by decide) _ (by decide) (by decide +kernel) (by decide +kernel)

example : eligibleChordPlanes 512 (0, 210) = [ordinaryPlane₀, enhancedPlane₀, capPlane] := by
  decide +kernel

example : eligibleChordPlanes 512 (0, 211) = [ordinaryPlane₀, capPlane] := by
  decide +kernel

example : eligibleChordPlanes 512 (0, 213) = [ordinaryPlane₀, enhancedPlane₁, capPlane] := by
  decide +kernel

example : eligibleChordPlanes 512 (404, 511) = [ordinaryPlane₀, capPlane] := by
  decide +kernel

example : (cellNumerator 512 (37, 111) : ℝ) / (Q : ℝ) ≤
    ∫ x in cell 512 (37, 111), canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i :=
  cellNumerator_le_of_valid (by decide) _ (by decide) (by decide +kernel)

example : validCell 512 (511, 511) = true := by decide +kernel

example : (totalNumerator 512 : ℝ) / (Q : ℝ) ≤ integral adoptedH248Floor :=
  totalNumerator_512_le

#print axioms planeAt_le_of_difference_range
#print axioms residual_mem_residualRangeQ
#print axioms flatCellQ80_le
#print axioms chordCellQ80_le
#print axioms validCell_512
#print axioms totalNumerator_512_le
