import ImbalancedChen.Part3CanonicalHyperbolicChartMeasure
import ImbalancedChen.Part3GammaInfinityTranslationStrip
import ImbalancedChen.Part3ActualMaassFourierODE
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! The actual normalized height strip in physical chart coordinates.
The reciprocal-square upper-half-plane measure yields the width-one raw
period-cell norm required by the native Fourier coefficient theorems. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane

namespace ImbalancedChen.Part3.ActualQuotientHighStripL220261026a

open GammaInfinityTranslationStrip20261025a

def actualHighStrip (Y : ℝ) : Set UpperHalfPlane := {z | Y < z.im} ∩ strip

theorem actualHighStrip_measurable (Y : ℝ) : MeasurableSet (actualHighStrip Y) :=
  (UpperHalfPlane.continuous_im.measurable measurableSet_Ioi).inter strip_measurable

end ImbalancedChen.Part3.ActualQuotientHighStripL220261026a

namespace ImbalancedChen.Part3.MaassWeightedCoordinateL220261024zz

open CanonicalTensorHyperbolicLaplacianForm20261024z

open Classical in
/-- Restrict a function on the canonical upper half-plane to chart
coordinates, extended by zero to the nonpositive half-plane. -/
def chartPullback (F : UpperHalfPlane → ℂ) (p : ℝ × ℝ) : ℂ :=
  if hp : p ∈ upperChart then F ⟨⟨p.1, p.2⟩, hp⟩ else 0

theorem chartPullback_at_upper (F : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) :
    chartPullback F (Complex.measurableEquivRealProd (z : ℂ)) = F z := by
  have hp : Complex.measurableEquivRealProd (z : ℂ) ∈ upperChart :=
    z.im_pos
  simp only [chartPullback, dif_pos hp]
  congr 1

end ImbalancedChen.Part3.MaassWeightedCoordinateL220261024zz

namespace ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b
noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane
open ActualQuotientHighStripL220261026a ActualHighStripCircleMeasure20261026b
open CanonicalTensorHyperbolicLaplacianForm20261024z
open CanonicalPlanarL2UnitarySourceOnly MaassWeightedCoordinateL220261024zz
open ActualMaassFourierODE20261026a
attribute [local instance] Measure.Subtype.measureSpace

local instance periodCell_finite : IsFiniteMeasure (volume : Measure PeriodCell) := by
  constructor
  rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
  exact isCompact_Icc.measure_lt_top

/-- Integrability, rather than only a potentially default-zero integral,
is transported through the actual canonical chart and its actual density. -/
theorem canonical_real_integrable_iff_chart (G : ℝ × ℝ → ℝ) :
    Integrable (G ∘ chartMap) (volume : Measure UpperHalfPlane) ↔
      Integrable G chartMeasure := by
  rw [← canonical_chart_map_measure]
  exact (chartMap_measurableEmbedding.integrable_map_iff).symm

def rawRectangle (Y : ℝ) : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ioi Y

theorem rawRectangle_measurable (Y : ℝ) : MeasurableSet (rawRectangle Y) :=
  measurableSet_Ico.prod measurableSet_Ioi

theorem rawRectangle_subset_upper {Y : ℝ} (hY : 0 ≤ Y) :
    rawRectangle Y ⊆ upperChart := fun _ hp => hY.trans_lt hp.2

theorem rawRectangle_chart_preimage (Y : ℝ) :
    chartMap ⁻¹' rawRectangle Y = actualHighStrip Y := by
  ext z
  change (z.re ∈ Ico (0 : ℝ) 1 ∧ Y < z.im) ↔
    (Y < z.im ∧ z.re ∈ Ico (0 : ℝ) 1)
  exact and_comm

/-- Local density transport on the precise high rectangle. -/
theorem high_strip_integrable_iff_raw (G : ℝ × ℝ → ℝ) {Y : ℝ} (hY : 0 ≤ Y) :
    IntegrableOn (G ∘ chartMap) (actualHighStrip Y) ↔
      IntegrableOn (fun p => p.2⁻¹^2 * G p) (rawRectangle Y) := by
  have hchart := canonical_real_integrable_iff_chart ((rawRectangle Y).indicator G)
  have hind : ((rawRectangle Y).indicator G) ∘ chartMap =
      (actualHighStrip Y).indicator (G ∘ chartMap) := by
    rw [← rawRectangle_chart_preimage]
    rfl
  rw [hind, integrable_indicator_iff (actualHighStrip_measurable Y),
    integrable_indicator_iff (rawRectangle_measurable Y)] at hchart
  rw [hchart]
  change Integrable G (chartMeasure.restrict (rawRectangle Y)) ↔ _
  have hinter : rawRectangle Y ∩ upperChart = rawRectangle Y :=
    inter_eq_left.mpr (rawRectangle_subset_upper hY)
  rw [chartMeasure, restrict_withDensity (rawRectangle_measurable Y),
    Measure.restrict_restrict (rawRectangle_measurable Y), hinter,
    integrable_withDensity_iff_integrable_smul chartWeight_measurable]
  rfl

def cellInclusion : PeriodCell × ℝ → ℝ × ℝ := fun p => (p.1, p.2)

theorem cellInclusion_measurableEmbedding : MeasurableEmbedding cellInclusion :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id

theorem cellInclusion_map (Y : ℝ) :
    Measure.map cellInclusion ((volume : Measure PeriodCell).prod (volume.restrict (Ioi Y))) =
      (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Ioi Y)) := by
  change Measure.map (Prod.map Subtype.val id) _ = _
  rw [← Measure.map_prod_map _ _ measurable_subtype_coe measurable_id,
    Measure.map_id, measurableSet_Icc.map_coe_volume]

/-- Width-one raw dx dy/y^2 energy on the literal compact period cell,
deduced from the canonical high-strip L2 norm of the original H function. -/
theorem canonical_high_strip_raw_energy (F : UpperHalfPlane → ℂ) {Y : ℝ}
    (hY : 0 ≤ Y)
    (hF : IntegrableOn (fun z => ‖F z‖^2) (actualHighStrip Y)) :
    Integrable (fun p : PeriodCell × ℝ => p.2⁻¹^2 * ‖chartPullback F (p.1,p.2)‖^2)
      ((volume : Measure PeriodCell).prod (volume.restrict (Ioi Y))) := by
  have hpull : (fun p : ℝ × ℝ => ‖chartPullback F p‖^2) ∘ chartMap =
      fun z => ‖F z‖^2 := by
    funext z
    rw [Function.comp_apply, chartMap, chartPullback_at_upper]
  have hraw := (high_strip_integrable_iff_raw
    (fun p => ‖chartPullback F p‖^2) hY).mp (by simpa only [hpull] using hF)
  change Integrable _ ((volume : Measure (ℝ × ℝ)).restrict (rawRectangle Y)) at hraw
  rw [rawRectangle, Measure.volume_eq_prod, ← Measure.prod_restrict,
    restrict_Ico_eq_restrict_Icc, ← cellInclusion_map Y] at hraw
  exact cellInclusion_measurableEmbedding.integrable_map_iff.mp hraw

end
end ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b
