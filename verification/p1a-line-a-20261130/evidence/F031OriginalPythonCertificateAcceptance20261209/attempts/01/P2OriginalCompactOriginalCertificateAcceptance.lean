import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf

/-!
Acceptance of finite ORIGINAL compact certificate data.

The row geometry and original integer charge inequality remain explicit
premises. The existing Leaf.box_sound supplies all actual integral analysis.
No Python result is converted into a proof, and no alternative charge or
integral replaces the original one. Source/DFS identity belongs to the fixed
partition consumer; this module only accepts the stated finite list.
-/
namespace ImbalancedChen.P2OriginalCompactOriginalCertificateAcceptance

noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DSoundness
open OriginalThirdCompactPartitionSourceOnly

/-- Original leaf data and its proposed Q80 integer upper bound. -/
structure Row where
  rect : Rect
  pieces : List ZPiece
  upper : ℤ

/-- The original guard and complete original cap-certified z-chain. -/
def GeometryOK (row : Row) : Prop :=
  leafGuard row.rect ∧
    (1/100 < zmax row.rect →
      chain row.rect (1/100) (zmax row.rect) row.pieces)

/-- This is a finite ORIGINAL integer inequality, not an integral premise. -/
def NumericOK (row : Row) : Prop :=
  boxCharge row.rect row.pieces ≤ row.upper

/-- A row is connected to the actual original compact integral. -/
theorem row_sound (row : Row)
    (hGeometry : GeometryOK row) (hNumeric : NumericOK row) :
    (∫ t in leafRegion row.rect, compactKernel t) ≤ q80 row.upper := by
  apply (box_sound row.rect row.pieces hGeometry.1 hGeometry.2).trans
  unfold q80
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast
      (show boxCharge row.rect row.pieces ≤ row.upper from hNumeric))
    (by positivity)

/-- Finite acceptance adds actual original leaf integrals and integer bounds.
No disjointness or source identity is claimed by this list theorem. -/
theorem batch_sound (rows : List Row)
    (hGeometry : ∀ row ∈ rows, GeometryOK row)
    (hNumeric : ∀ row ∈ rows, NumericOK row) :
    (rows.map (fun row =>
      ∫ t in leafRegion row.rect, compactKernel t)).sum ≤
        q80 ((rows.map Row.upper).sum) := by
  revert hGeometry hNumeric
  induction rows with
  | nil =>
    intro _ _
    simp [q80]
  | cons row rows ih =>
    intro hGeometry hNumeric
    have hhead := row_sound row
      (hGeometry row (List.mem_cons_self row rows))
      (hNumeric row (List.mem_cons_self row rows))
    have htail := ih
      (fun r hr => hGeometry r (List.mem_cons_of_mem row hr))
      (fun r hr => hNumeric r (List.mem_cons_of_mem row hr))
    simp only [List.map_cons, List.sum_cons]
    calc
      _ ≤ q80 row.upper + q80 ((rows.map Row.upper).sum) :=
        _root_.add_le_add hhead htail
      _ = q80 (row.upper + (rows.map Row.upper).sum) := by
        unfold q80
        push_cast
        ring

end
end ImbalancedChen.P2OriginalCompactOriginalCertificateAcceptance

#print axioms ImbalancedChen.P2OriginalCompactOriginalCertificateAcceptance.row_sound
#print axioms ImbalancedChen.P2OriginalCompactOriginalCertificateAcceptance.batch_sound
