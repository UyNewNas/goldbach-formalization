import ImbalancedChen.Part3UpperHalfPlaneHyperbolicMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The canonical upper-half-plane volume in the original real-imaginary chart. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane NNReal ENNReal

namespace ImbalancedChen.Part3.CanonicalTensorHyperbolicLaplacianForm20261024z

def upperChart : Set (ℝ × ℝ) := {p | 0 < p.2}

theorem upperChart_measurable : MeasurableSet upperChart := by
  exact measurableSet_Ioi.preimage measurable_snd

def chartWeight (p : ℝ × ℝ) : ℝ≥0 :=
  ⟨(p.2⁻¹) ^ 2, sq_nonneg _⟩

theorem chartWeight_measurable : Measurable chartWeight := by
  unfold chartWeight
  exact Measurable.subtype_mk (measurable_snd.inv.pow_const 2)

def chartMeasure : Measure (ℝ × ℝ) :=
  ((volume : Measure (ℝ × ℝ)).restrict upperChart).withDensity
    (fun p => (chartWeight p : ℝ≥0∞))

def upperDensityNN (z : UpperHalfPlane) : ℝ≥0 :=
  (1 / NNReal.mk z.im z.im_pos.le) ^ 2

theorem upperDensityNN_measurable : Measurable upperDensityNN := by
  have hnn : Continuous (fun z : UpperHalfPlane =>
      NNReal.mk z.im z.im_pos.le) :=
    UpperHalfPlane.continuous_im.subtype_mk (fun z => z.im_pos.le)
  have hnn0 (z : UpperHalfPlane) :
      (NNReal.mk z.im z.im_pos.le : ℝ≥0) ≠ 0 := by
    have hpos : (0 : ℝ≥0) < NNReal.mk z.im z.im_pos.le := by
      change 0 < z.im
      exact z.im_pos
    exact hpos.ne'
  have hc : Continuous upperDensityNN := by
    unfold upperDensityNN
    exact (continuous_const.div₀ hnn hnn0).pow 2
  exact hc.measurable

theorem upperDensityNN_eq_chartWeight (z : UpperHalfPlane) :
    upperDensityNN z =
      chartWeight (Complex.measurableEquivRealProd (z : ℂ)) := by
  apply NNReal.coe_injective
  change (↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) : ℝ) =
    (z.im⁻¹) ^ 2
  simp only [one_div, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_mk]

theorem range_upperHalfPlane_coe_eq_chart_preimage :
    Set.range (UpperHalfPlane.coe : UpperHalfPlane → ℂ) =
      Complex.measurableEquivRealProd ⁻¹' upperChart := by
  ext z
  simp only [Set.mem_range, Set.mem_preimage, upperChart,
    Set.mem_ofPred_eq, Complex.measurableEquivRealProd_apply]
  constructor
  · rintro ⟨w, rfl⟩
    exact w.im_pos
  · intro hz
    exact ⟨⟨z, hz⟩, rfl⟩

end ImbalancedChen.Part3.CanonicalTensorHyperbolicLaplacianForm20261024z

namespace ImbalancedChen.Part3.CanonicalPlanarL2UnitarySourceOnly

open CanonicalTensorHyperbolicLaplacianForm20261024z
open UpperHalfPlaneHyperbolicMeasure20261024z

/-- The literal real-imaginary chart map. -/
def chartMap (z : UpperHalfPlane) : ℝ × ℝ :=
  Complex.measurableEquivRealProd (z : ℂ)

theorem chartMap_measurableEmbedding : MeasurableEmbedding chartMap :=
  Complex.measurableEquivRealProd.measurableEmbedding.comp
    UpperHalfPlane.measurableEmbedding_coe

/-- Actual unweighted measure transport, before the y^-2 density. -/
theorem map_coordinateMeasure :
    Measure.map chartMap coordinateMeasure =
      (volume : Measure (ℝ × ℝ)).restrict upperChart := by
  change Measure.map (Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe)
    ((volume : Measure ℂ).comap UpperHalfPlane.coe) = _
  rw [← Measure.map_map Complex.measurableEquivRealProd.measurable
    UpperHalfPlane.measurableEmbedding_coe.measurable,
    UpperHalfPlane.measurableEmbedding_coe.map_comap,
    range_upperHalfPlane_coe_eq_chart_preimage]
  exact (Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding upperChart).map_eq

end ImbalancedChen.Part3.CanonicalPlanarL2UnitarySourceOnly

namespace ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b

open CanonicalTensorHyperbolicLaplacianForm20261024z
open UpperHalfPlaneHyperbolicMeasure20261024z
open CanonicalPlanarL2UnitarySourceOnly

/-- The existing canonical chart identities upgraded to equality of
MEASURES, including the exact reciprocal-square density. -/
theorem canonical_chart_map_measure :
    (volume : Measure UpperHalfPlane).map chartMap = chartMeasure := by
  change (coordinateMeasure.withDensity (fun z => (upperDensityNN z : ℝ≥0∞))).map
    chartMap = chartMeasure
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply chartMap_measurableEmbedding.measurable hS,
    withDensity_apply _ (chartMap_measurableEmbedding.measurable hS),
    chartMeasure, withDensity_apply _ hS]
  have hd : Measurable (fun p : ℝ × ℝ => (chartWeight p : ℝ≥0∞)) :=
    chartWeight_measurable.coe_nnreal_ennreal
  have hm := lintegral_map (μ := coordinateMeasure) (hd.indicator hS)
    chartMap_measurableEmbedding.measurable
  rw [map_coordinateMeasure, lintegral_indicator hS] at hm
  have heq : (fun z : UpperHalfPlane =>
      S.indicator (fun p : ℝ × ℝ => (chartWeight p : ℝ≥0∞)) (chartMap z)) =
      (chartMap ⁻¹' S).indicator (fun z => (upperDensityNN z : ℝ≥0∞)) := by
    funext z
    by_cases hz : chartMap z ∈ S
    · have hz' : z ∈ chartMap ⁻¹' S := hz
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
      exact congrArg (fun u : ℝ≥0 => (u : ℝ≥0∞)) (upperDensityNN_eq_chartWeight z).symm
    · have hz' : z ∉ chartMap ⁻¹' S := hz
      simp only [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
  rw [heq] at hm
  rw [lintegral_indicator (chartMap_measurableEmbedding.measurable hS)] at hm
  exact hm.symm

end ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b

namespace ImbalancedChen.Part3.MaassWeakOperatorCore20261024zz

open CanonicalTensorHyperbolicLaplacianForm20261024z
open CanonicalPlanarL2UnitarySourceOnly
open ActualHighStripCircleMeasure20261026b

/-- Canonical upper-half-plane transport of an arbitrary chart integrand. -/
theorem canonical_integral_eq_chart_integral (F : ℝ × ℝ → ℂ) :
    (∫ z : UpperHalfPlane,
      F (Complex.measurableEquivRealProd (z : ℂ))) =
      ∫ p : ℝ × ℝ, F p ∂chartMeasure := by
  rw [← canonical_chart_map_measure]
  exact (chartMap_measurableEmbedding.integral_map
    (μ := (volume : Measure UpperHalfPlane)) (g := F)).symm

end ImbalancedChen.Part3.MaassWeakOperatorCore20261024zz

namespace ImbalancedChen.Part3.CompactCuspQuotientGeometricPairing20261025a

open CanonicalTensorHyperbolicLaplacianForm20261024z
open CanonicalPlanarL2UnitarySourceOnly
open ActualHighStripCircleMeasure20261026b

/-- Reverse transport of integrability through the canonical chart. -/
theorem chart_integrable_of_canonical_integrable (F : ℝ × ℝ → ℂ)
    (hF : Integrable (fun z : UpperHalfPlane => F (Complex.measurableEquivRealProd (z : ℂ)))) :
    Integrable F chartMeasure := by
  rw [← canonical_chart_map_measure]
  exact chartMap_measurableEmbedding.integrable_map_iff.mpr hF

end ImbalancedChen.Part3.CompactCuspQuotientGeometricPairing20261025a
