import ImbalancedChen.Part3ActualHighStripChartMeasure
import ImbalancedChen.Part3CuspCylinderMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The actual width-one high-strip circle coordinate and its weighted measure. -/

namespace ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b
noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane
open CuspCylinderMeasure20261024z
open CanonicalPlanarL2UnitarySourceOnly
open ActualCuspStripCutoff20261025a MaassWeightedCoordinateL220261024zz

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem circle_projection_Ico_measurePreserving :
    MeasurePreserving (fun x : ℝ => (x : UnitAddCircle))
      ((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)) AddCircle.haarAddCircle := by
  rw [circleHaar_eq_volume, restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using AddCircle.measurePreserving_mk (1 : ℝ) (0 : ℝ)

def highStripCircleCoordinate (z : UpperHalfPlane) : UnitAddCircle × ℝ :=
  ((z.re : UnitAddCircle), z.im)

theorem highStripCircleCoordinate_measurable : Measurable highStripCircleCoordinate :=
  (AddCircle.measurable_mk'.comp UpperHalfPlane.continuous_re.measurable).prodMk
    UpperHalfPlane.continuous_im.measurable

/-- Exact normalized-Haar and physical-height coordinate measure.
The real height measure itself is already supported on positive heights. -/
theorem highStrip_circle_map_measure (Y : ℝ) :
    ((volume : Measure UpperHalfPlane).restrict (highWidthStrip 1 Y)).map
        highStripCircleCoordinate =
      AddCircle.haarAddCircle.prod (verticalWeightedMeasure.restrict (Ici Y)) := by
  let : SigmaFinite verticalWeightedMeasure := by
    unfold verticalWeightedMeasure
    infer_instance
  have heq : highStripCircleCoordinate =
      (Prod.map (fun x : ℝ => (x : UnitAddCircle)) id) ∘ chartMap := rfl
  rw [heq, ← Measure.map_map
    (AddCircle.measurable_mk'.prodMap measurable_id)
    chartMap_measurableEmbedding.measurable, highStrip_chart_map_measure,
    ← Measure.map_prod_map _ _ AddCircle.measurable_mk' measurable_id,
    circle_projection_Ico_measurePreserving.map_eq, Measure.map_id]

theorem highStripCircleCoordinate_measurePreserving (Y : ℝ) :
    MeasurePreserving highStripCircleCoordinate
      ((volume : Measure UpperHalfPlane).restrict (highWidthStrip 1 Y))
      (AddCircle.haarAddCircle.prod (verticalWeightedMeasure.restrict (Ici Y))) :=
  ⟨highStripCircleCoordinate_measurable, highStrip_circle_map_measure Y⟩

end
end ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b
