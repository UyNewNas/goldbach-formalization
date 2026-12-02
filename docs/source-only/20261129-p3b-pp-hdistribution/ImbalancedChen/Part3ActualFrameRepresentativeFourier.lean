import ImbalancedChen.Part3ActualFrameL2Fourier

/-! Fourier comparison on a common conull height set for the original
normalized frame of one fixed quotient representative. -/
namespace ImbalancedChen.Part3.ActualEigenOriginalFourierClassicalModes20261026b

noncomputable section
open Set Filter MeasureTheory Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups
open ActualCompactBruhatKernel20261025a (horizontalPoint)
open CanonicalTensorHyperbolicLaplacianForm20261024z (upperChart)
open CanonicalPlanarL2UnitarySourceOnly (chartMap chartMap_measurableEmbedding map_coordinateMeasure)
open UpperHalfPlaneHyperbolicMeasure20261024z
open Gamma0QuotientCellPushforward20261025a
open Gamma0GeneralCuspUnitPeriod20261025a (normalizedScaling)
open NormalizedCuspCompactFourierFubini20261026b (frameFourier frameFourier_positive_height)
open private frame_action_preserving from ImbalancedChen.Part3ActualFrameL2Unfolding

/-- The signed coefficients of a representative of the very same
quotient vector are the original physical coefficients at a common
conull set of heights for all integers. -/
theorem frameFourier_ae_eq_same_representative (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ))
    (Phi : ℍ → ℂ) (U : Gamma0OrbitSpace N → ℂ)
    (hPhi : Phi =ᵐ[(volume : Measure ℍ)] fun z => U (orbitProjection N z)) :
    ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))), ∀ n : ℤ,
      (if hy : 0 < y then ∫ x in Ico (0 : ℝ) 1,
        _root_.fourier (-n) (x : UnitAddCircle) *
          Phi (normalizedScaling N hN g • horizontalPoint y hy x) else 0) =
        frameFourier N hN g U n y := by
  let F : ℍ → ℍ := fun z => normalizedScaling N hN g • z
  have hF := (frame_action_preserving N hN g).quasiMeasurePreserving.ae_eq_comp hPhi
  have hH : (fun z => Phi (F z)) =ᵐ[coordinateMeasure]
      fun z => U (orbitProjection N (F z)) :=
    coordinateMeasure_absolutelyContinuous_hyperbolic.ae_le hF
  let P (p : ℝ × ℝ) : Prop := ∀ hp : 0 < p.2,
    Phi (F (horizontalPoint p.2 hp p.1)) =
      U (orbitProjection N (F (horizontalPoint p.2 hp p.1)))
  have hchart : ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).restrict upperChart), P p := by
    rw [← map_coordinateMeasure, chartMap_measurableEmbedding.ae_map_iff]
    filter_upwards [hH] with z hz
    intro hp
    have he : horizontalPoint z.im z.im_pos z.re = z := by
      apply UpperHalfPlane.ext
      exact Complex.ext rfl rfl
    change Phi (F (horizontalPoint z.im z.im_pos z.re)) =
      U (orbitProjection N (F (horizontalPoint z.im z.im_pos z.re)))
    rw [he]
    exact hz
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hprod : ((volume : Measure (ℝ × ℝ)).restrict upperChart) =
      (volume : Measure ℝ).prod ν := by
    rw [show upperChart = (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) by ext p; simp [upperChart],
      Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod] at hchart
  have hswap : ∀ᵐ p ∂ν.prod (volume : Measure ℝ), P p.swap :=
    (Measure.measurePreserving_swap (μ := ν) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.tendsto_ae hchart
  have hs : ∀ᵐ y ∂ν, ∀ᵐ x ∂(volume : Measure ℝ), P (x, y) := Measure.ae_ae_of_ae_prod hswap
  filter_upwards [hs, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy hy'
  intro n
  change 0 < y at hy'
  rw [dif_pos hy', frameFourier_positive_height N hN g U n hy']
  apply integral_congr_ae
  filter_upwards [Measure.restrict_le_self.absolutelyContinuous.ae_le hy] with x hx
  exact congrArg (_root_.fourier (-n) (x : UnitAddCircle) * ·) (hx hy')

end
end ImbalancedChen.Part3.ActualEigenOriginalFourierClassicalModes20261026b
