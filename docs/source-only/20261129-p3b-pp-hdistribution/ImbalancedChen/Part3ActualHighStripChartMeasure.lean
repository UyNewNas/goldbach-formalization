import ImbalancedChen.Part3CanonicalHyperbolicChartMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The original positive-height measure and the actual high-strip chart
pushforward used by the holomorphic Fourier and Petersson mass bounds. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane NNReal ENNReal

namespace ImbalancedChen.Part3.ActualCuspStripCutoff20261025a

/-- The actual half-open width strip restricted to the stated heights. -/
def highWidthStrip (w Y : ℝ) : Set ℍ := {z | z.re ∈ Ico (0 : ℝ) w ∧ Y ≤ z.im}

def highRectangle (w Y : ℝ) : Set (ℝ × ℝ) := Ico (0 : ℝ) w ×ˢ Ici Y

end ImbalancedChen.Part3.ActualCuspStripCutoff20261025a

namespace ImbalancedChen.Part3.MaassWeightedCoordinateL220261024zz

open CanonicalTensorHyperbolicLaplacianForm20261024z

def verticalWeight (y : ℝ) : ℝ≥0 :=
  ⟨(y⁻¹) ^ 2, sq_nonneg _⟩

theorem verticalWeight_measurable : Measurable verticalWeight := by
  unfold verticalWeight
  exact Measurable.subtype_mk (measurable_id.inv.pow_const 2)

/-- The positive-height measure `y⁻² dy`, as a measure on the full real
line supported in `y > 0`. -/
def verticalWeightedMeasure : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
    (fun y => (verticalWeight y : ℝ≥0∞))

theorem upperChart_eq_product :
    upperChart = (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
  ext p
  simp [upperChart]

/-- Exact product-measure factorization of the chart hyperbolic measure. -/
theorem chartMeasure_eq_product :
    chartMeasure =
      (volume : Measure ℝ).prod verticalWeightedMeasure := by
  have hbase :
      (volume : Measure (ℝ × ℝ)).restrict upperChart =
        (volume : Measure ℝ).prod
          ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
    rw [upperChart_eq_product]
    change (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ))) = _
    rw [← Measure.prod_restrict]
    simp
  unfold chartMeasure verticalWeightedMeasure
  rw [hbase, prod_withDensity_right verticalWeight_measurable.coe_nnreal_ennreal]
  rfl

end ImbalancedChen.Part3.MaassWeightedCoordinateL220261024zz

namespace ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b

open CanonicalTensorHyperbolicLaplacianForm20261024z
open CanonicalPlanarL2UnitarySourceOnly
open MaassWeightedCoordinateL220261024zz
open ActualCuspStripCutoff20261025a

theorem highRectangle_measurable (Y : ℝ) : MeasurableSet (highRectangle 1 Y) :=
  measurableSet_Ico.prod measurableSet_Ici

theorem highStrip_chart_preimage (Y : ℝ) :
    chartMap ⁻¹' highRectangle 1 Y = highWidthStrip 1 Y := by
  ext z
  simp only [highRectangle, Set.mem_preimage, Set.mem_prod,
    Set.mem_Ico, Set.mem_Ici, chartMap, Complex.measurableEquivRealProd_apply,
    highWidthStrip, Set.mem_ofPred_eq]
  tauto

/-- The width-one high strip carries exactly dx times restricted
positive-height y^-2 dy before quotienting the horizontal coordinate. -/
theorem highStrip_chart_map_measure (Y : ℝ) :
    ((volume : Measure UpperHalfPlane).restrict (highWidthStrip 1 Y)).map chartMap =
      ((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)).prod
        (verticalWeightedMeasure.restrict (Ici Y)) := by
  let : SigmaFinite verticalWeightedMeasure := by
    unfold verticalWeightedMeasure
    infer_instance
  rw [← highStrip_chart_preimage,
    ← Measure.restrict_map chartMap_measurableEmbedding.measurable
      (highRectangle_measurable Y), canonical_chart_map_measure,
    chartMeasure_eq_product, highRectangle, ← Measure.prod_restrict]

end ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b
