import ImbalancedChen.P2OriginalCompactOriginalCertificateAcceptance
import ImbalancedChen.P4AOriginalCompactPrefix18Split

/-!
F031 only: accept the complete ORIGINAL fixed-DFS remainder certificate.

The original Python data supplies the proposed integer bounds. Four finite
premises remain explicit: exact original source order, original geometry,
original integer charges, and the exact sum of the 11,290 remainder bounds.
The accepted prefix18 is reused unchanged. No Python log or hash is a proof.
This is a conditional certificate consumer, not a closed numerical theorem.
-/
namespace ImbalancedChen.P4AOriginalCompactCertificateConsumer

noncomputable section
open Set MeasureTheory
open OriginalThirdCompactPartitionSourceOnly
open OriginalThirdFiniteReserveSourceOnly
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactOriginalCertificateAcceptance
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P4AOriginalCompactPrefix18Split

/-- The exact charge sum from ORIGINAL trial2 rows in fixed DFS drop18 order. -/
def originalRemainderUpper : ℤ := 144428569432343675334761

/-- The accepted prefix is retained, with the ORIGINAL remainder charge sum. -/
def originalMixedUpper : ℤ := 144431295236735014372135

/-- Bind the reusable list acceptance theorem to the original actual remainder.
The canonical parent Rect uses z0=z1=0, exactly as IntegerPartition.toRect;
the complete original z intervals remain in Row.pieces and GeometryOK. -/
theorem fixed_remainder_integrals_le_certificate
    (rows : List Row)
    (hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect)
    (hGeometry : ∀ row ∈ rows, GeometryOK row)
    (hNumeric : ∀ row ∈ rows, NumericOK row) :
    ((fixedRows.drop 18).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum ≤
        q80 ((rows.map Row.upper).sum) := by
  have h := batch_sound rows hGeometry hNumeric
  have hmap := congrArg
    (List.map (fun R : Rect => ∫ t in leafRegion R, compactKernel t)) hSource
  simp only [List.map_map, Function.comp_def] at hmap
  rw [hmap] at h
  exact h

/-- The whole original compact integral, with all finite premises visible.
The numeric premise concerns original boxCharge integers, not integrals. -/
theorem originalCompactThird_le_original_certificate
    (rows : List Row)
    (hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect)
    (hGeometry : ∀ row ∈ rows, GeometryOK row)
    (hNumeric : ∀ row ∈ rows, NumericOK row)
    (hSum : (rows.map Row.upper).sum = originalRemainderUpper) :
    originalCompactThirdCorrection ≤ q80 originalMixedUpper := by
  have htail := fixed_remainder_integrals_le_certificate rows hSource hGeometry hNumeric
  rw [hSum] at htail
  calc
    originalCompactThirdCorrection ≤ q80 2725804391339037374 +
        ((fixedRows.drop 18).map
          (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum :=
      originalCompactThird_le_prefix18_add_fixed_dfs_drop18
    _ ≤ q80 2725804391339037374 + q80 originalRemainderUpper :=
      _root_.add_le_add le_rfl htail
    _ = q80 originalMixedUpper := by
      norm_num [q80, originalRemainderUpper, originalMixedUpper]

/-- Exact scalar comparison only; no numerical table is evaluated in Lean. -/
theorem originalMixedUpper_lt_frozen_compact_upper :
    q80 originalMixedUpper < (11960259849166 : ℝ) / 100000000000000 := by
  norm_num [q80, originalMixedUpper]

/-- The ORIGINAL frozen compact endpoint follows under the same four finite
certificate premises. Other base costs, gains, tails and both reserves are
outside this component and are not discharged by this theorem. -/
theorem originalCompactThird_le_frozen_compact_upper
    (rows : List Row)
    (hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect)
    (hGeometry : ∀ row ∈ rows, GeometryOK row)
    (hNumeric : ∀ row ∈ rows, NumericOK row)
    (hSum : (rows.map Row.upper).sum = originalRemainderUpper) :
    originalCompactThirdCorrection ≤ (11960259849166 : ℝ) / 100000000000000 :=
  (originalCompactThird_le_original_certificate rows hSource hGeometry hNumeric hSum).trans
    originalMixedUpper_lt_frozen_compact_upper.le

end
end ImbalancedChen.P4AOriginalCompactCertificateConsumer

#print axioms ImbalancedChen.P4AOriginalCompactCertificateConsumer.fixed_remainder_integrals_le_certificate
#print axioms ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalCompactThird_le_original_certificate
#print axioms ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalMixedUpper_lt_frozen_compact_upper
#print axioms ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalCompactThird_le_frozen_compact_upper
