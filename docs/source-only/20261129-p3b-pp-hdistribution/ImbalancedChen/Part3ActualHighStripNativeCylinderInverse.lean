import ImbalancedChen.Part3ActualHighStripNativeCylinderMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The original inverse representative of the native cusp cylinder. -/

namespace ImbalancedChen.Part3.ActualHighStripCylinderL2Equivalence20261026b

noncomputable section
open Set MeasureTheory Filter
open scoped UpperHalfPlane ENNReal
open CuspCylinderMeasure20261024z
open ActualCuspStripCutoff20261025a
open ActualHighStripNativeCylinderMeasure20261026b

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def nativeCylinderPoint (p : CuspCylinder) : UpperHalfPlane :=
  ⟨⟨((AddCircle.measurableEquivIco (1 : ℝ) 0 p.1 : Ico (0 : ℝ) (0 + 1)) : ℝ),
      (p.2 : ℝ)⟩, p.2.property⟩

theorem nativeCylinderPoint_measurable : Measurable nativeCylinderPoint := by
  have hx : Measurable (fun p : CuspCylinder =>
      ((AddCircle.measurableEquivIco (1 : ℝ) 0 p.1 : Ico (0 : ℝ) (0 + 1)) : ℝ)) :=
    measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp measurable_fst)
  have hy : Measurable (fun p : CuspCylinder => (p.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  exact UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
    (Complex.measurableEquivRealProd.symm.measurable.comp (hx.prodMk hy))

theorem coordinate_nativeCylinderPoint (p : CuspCylinder) :
    highStripNativeCylinderCoordinate (nativeCylinderPoint p) = p := by
  apply Prod.ext
  · change (((AddCircle.equivIco (1 : ℝ) 0 p.1 : Ico (0 : ℝ) (0 + 1)) : ℝ) :
      UnitAddCircle) = p.1
    exact AddCircle.coe_equivIco
  · apply Subtype.ext
    rfl

theorem nativeCylinderPoint_coordinate {Y : ℝ} (z : UpperHalfPlane)
    (hz : z ∈ highWidthStrip 1 Y) :
    nativeCylinderPoint (highStripNativeCylinderCoordinate z) = z := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change ((AddCircle.equivIco (1 : ℝ) 0 (z.re : UnitAddCircle) :
      Ico (0 : ℝ) (0 + 1)) : ℝ) = z.re
    have hx : z.re ∈ Ico (0 : ℝ) (0 + 1) := by simpa only [zero_add] using hz.1
    exact congrArg Subtype.val (AddCircle.equivIco_coe_eq hx)
  · rfl

theorem nativeCylinderPoint_mem_highStrip {Y : ℝ} (p : CuspCylinder)
    (hp : p ∈ closedCylinderTail Y) : nativeCylinderPoint p ∈ highWidthStrip 1 Y := by
  constructor
  · change ((AddCircle.measurableEquivIco (1 : ℝ) 0 p.1 : Ico (0 : ℝ) (0 + 1)) : ℝ) ∈
      Ico (0 : ℝ) (1 : ℝ)
    simpa only [zero_add] using (AddCircle.measurableEquivIco (1 : ℝ) 0 p.1).property
  · exact hp

/-- The explicit representative map is measure preserving in the inverse
direction, using the actual high-strip inverse identity almost everywhere. -/
theorem nativeCylinderPoint_map_measure (Y : ℝ) :
    (cylinderMeasure.restrict (closedCylinderTail Y)).map nativeCylinderPoint =
      (volume : Measure UpperHalfPlane).restrict (highWidthStrip 1 Y) := by
  rw [← highStrip_native_cylinder_map_measure Y,
    Measure.map_map nativeCylinderPoint_measurable highStripNativeCylinderCoordinate_measurable]
  have hpoint : (nativeCylinderPoint ∘ highStripNativeCylinderCoordinate) =ᵐ[
      (volume : Measure UpperHalfPlane).restrict (highWidthStrip 1 Y)] id := by
    have hstrip : MeasurableSet (highWidthStrip 1 Y) :=
      (UpperHalfPlane.continuous_re.measurable measurableSet_Ico).inter
        (UpperHalfPlane.continuous_im.measurable measurableSet_Ici)
    filter_upwards [ae_restrict_mem hstrip] with z hz
    exact nativeCylinderPoint_coordinate z hz
  rw [Measure.map_congr hpoint, Measure.map_id]

theorem nativeCylinderPoint_measurePreserving (Y : ℝ) :
    MeasurePreserving nativeCylinderPoint
      (cylinderMeasure.restrict (closedCylinderTail Y))
      ((volume : Measure UpperHalfPlane).restrict (highWidthStrip 1 Y)) :=
  ⟨nativeCylinderPoint_measurable, nativeCylinderPoint_map_measure Y⟩

abbrev CylinderTailL2 (Y : ℝ) :=
  Lp ℂ 2 (cylinderMeasure.restrict (closedCylinderTail Y))

end
end ImbalancedChen.Part3.ActualHighStripCylinderL2Equivalence20261026b
