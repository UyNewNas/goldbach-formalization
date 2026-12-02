import ImbalancedChen.Part3ActualLogHeightTests
import ImbalancedChen.Part3Gamma0CompactQuotientMeasureDomination

/-! Equality of representatives on the actual quotient gives equality of
the normalized log means on the original Lebesgue line. -/
namespace ImbalancedChen.Part3.ActualMarkedHorocycleSupport20261112

noncomputable section
open Set Filter MeasureTheory Complex Matrix
open scoped MatrixGroups UpperHalfPlane ENNReal
open Gamma0QuotientCellPushforward20261025a Gamma0GeneralCuspUnitPeriod20261025a
open NormalizedCuspCompactFourierFubini20261026b ActualCompactBruhatKernel20261025a
open Gamma0CompactQuotientMeasureDomination20261025a
open ActualHighStripCircleMeasure20261026b CanonicalPlanarL2UnitarySourceOnly
open CanonicalTensorHyperbolicLaplacianForm20261024z ActualLogHorocycleAdjoint20261112

private theorem orbit_pullback_ae (N : ℕ) [NeZero N] {F G : Gamma0OrbitSpace N → ℂ}
    (e : F =ᵐ[carrierPushforward N] G) :
    F ∘ orbitProjection N =ᵐ[volume] G ∘ orbitProjection N := by
  have covering := iUnion_compactCovering ℍ
  rw [← Measure.restrict_univ (μ := (volume : Measure ℍ)), ← covering, ae_eq_restrict_iUnion_iff]
  intro n
  have hK := isCompact_compactCovering ℍ n
  have hAC := Measure.absolutelyContinuous_of_le_smul (compactQuotientPushforward_le N hK)
  exact ae_of_ae_map (orbitProjection_measurable N).aemeasurable (hAC.ae_eq e)

private theorem frame_fourier_ae (N : ℕ) [NeZero N] (g : SL(2,ℤ))
    {F G : Gamma0OrbitSpace N → ℂ} (e : F =ᵐ[carrierPushforward N] G) :
    ∀ᵐ y : ℝ, 0 < y → frameFourier N (NeZero.pos N) g F 0 y =
      frameFourier N (NeZero.pos N) g G 0 y := by
  let S := normalizedScaling N (NeZero.pos N) g
  have hS : MeasurePreserving (fun z : ℍ => S • z) volume volume := by
    change MeasurePreserving (fun z : ℍ => Matrix.SpecialLinearGroup.mapGL ℝ S • z) volume volume
    exact measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ S) volume
  have hLift := hS.quasiMeasurePreserving.ae_eq (orbit_pullback_ae N e)
  let P := fun p : ℝ × ℝ => ∀ hp : 0 < p.2,
    F (orbitProjection N (S • horizontalPoint p.2 hp p.1)) =
      G (orbitProjection N (S • horizontalPoint p.2 hp p.1))
  have hChart : ∀ᵐ p ∂chartMeasure, P p := by
    rw [← canonical_chart_map_measure, chartMap_measurableEmbedding.ae_map_iff]
    exact hLift.mono (fun z hz _ => hz)
  rw [chartMeasure, ae_withDensity_iff chartWeight_measurable.coe_nnreal_ennreal,
    ae_restrict_iff' upperChart_measurable] at hChart
  have hXY : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), P p := by
    filter_upwards [hChart] with p hp hp₂
    have hw : (chartWeight p : ℝ≥0∞) ≠ 0 := by
      rw [ENNReal.coe_ne_zero]
      exact NNReal.coe_ne_zero.mp (pow_ne_zero 2 (inv_ne_zero hp₂.ne'))
    exact hp hp₂ hw hp₂
  have hYX : ∀ᵐ p ∂(volume : Measure ℝ).prod volume, P p.swap := by
    have hSwap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    apply hSwap.quasiMeasurePreserving.ae
    rwa [← Measure.volume_eq_prod]
  filter_upwards [Measure.ae_ae_of_ae_prod hYX] with y hy hpos
  rw [frameFourier_positive_height _ _ _ _ _ hpos, frameFourier_positive_height _ _ _ _ _ hpos]
  apply integral_congr_ae
  exact ae_restrict_of_ae (hy.mono fun x hx => congrArg (fun a => _root_.fourier (-0) (x : UnitAddCircle) * a) (hx hpos))

theorem ae_exp_positive {p : ℝ → Prop} (H : ∀ᵐ y : ℝ, 0 < y → p y) :
    ∀ᵐ u : ℝ, p (Real.exp u) := by
  let S := {y : ℝ | ¬(0 < y → p y)}
  have hs : volume S=0 := ae_iff.mp H
  have pos : S ⊆ Ioi (0 : ℝ) := by
    intro y hy
    by_contra e
    exact hy (fun h => False.elim (e h))
  have d : DifferentiableOn ℝ Real.log S := fun y hy =>
    (Real.differentiableAt_log (pos hy).ne').differentiableWithinAt
  apply ae_iff.mpr
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume d hs)
  intro u hu
  exact ⟨Real.exp u,fun e => hu (e (Real.exp_pos u)),Real.log_exp u⟩

-- The archived MemLp arguments are retained for the original interface.
set_option linter.unusedVariables false in
theorem logMean_congr (N : ℕ) [NeZero N] (g : SL(2,ℤ))
    {F G : Gamma0OrbitSpace N → ℂ} (hF : MemLp F 2 (carrierPushforward N))
    (hG : MemLp G 2 (carrierPushforward N)) (e : F =ᵐ[carrierPushforward N] G) :
    logMean N g F =ᵐ[volume] logMean N g G := by
  filter_upwards [ae_exp_positive (frame_fourier_ae N g e)] with u hu
  unfold logMean
  rw [hu]

end
end ImbalancedChen.Part3.ActualMarkedHorocycleSupport20261112
