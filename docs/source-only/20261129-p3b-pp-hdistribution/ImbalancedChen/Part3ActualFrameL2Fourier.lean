import ImbalancedChen.Part3ActualFrameL2Unfolding
import ImbalancedChen.Part3ActualCompactBruhatKernel

/-! Fourier pairing of the actual compact strip seed with a quotient L²
vector. The Fourier integral uses the original [0,1) and y⁻² density. -/
namespace ImbalancedChen.Part3.NormalizedCuspCompactFourierFubini20261026b

noncomputable section
open Set MeasureTheory Filter Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups
open Gamma0QuotientCellPushforward20261025a Gamma0GeneralCuspUnitPeriod20261025a
open Gamma0ComplexL1PoincareUnfolding20261025a GammaInfinityTranslationStrip20261025a
open NormalizedCuspCompactPoincare20261026b CompactCuspParabolicL220261025a
open ActualCompactBruhatKernel20261025a
open MaassWeakOperatorCore20261024zz CompactCuspQuotientGeometricPairing20261025a
open CanonicalTensorHyperbolicLaplacianForm20261024z

/-- Physical Fourier coefficient in the normalized frame. -/
def frameFourier (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ))
    (U : Gamma0OrbitSpace N → ℂ) (m : ℤ) (y : ℝ) : ℂ :=
  if hy : 0 < y then ∫ x in Ico (0 : ℝ) 1,
    _root_.fourier (-m) (x : UnitAddCircle) *
      U (orbitProjection N (normalizedScaling N hN g • horizontalPoint y hy x))
  else 0

theorem frameFourier_positive_height (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ))
    (U : Gamma0OrbitSpace N → ℂ) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    frameFourier N hN g U m y = ∫ x in Ico (0 : ℝ) 1,
      _root_.fourier (-m) (x : UnitAddCircle) *
        U (orbitProjection N (normalizedScaling N hN g • horizontalPoint y hy x)) := by
  rw [frameFourier, dif_pos hy]

private def chartPair (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (m : ℤ)
    (ψ : ℝ → ℂ) (U : Gamma0OrbitSpace N → ℂ) (p : ℝ × ℝ) : ℂ :=
  if hy : 0 < p.2 then (Ico (0 : ℝ) 1).indicator (fun x =>
    star (_root_.fourier m (x : UnitAddCircle) * ψ p.2) *
      U (orbitProjection N (normalizedScaling N hN g • horizontalPoint p.2 hy x))) p.1
  else 0

private theorem chartPair_coord (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (m : ℤ)
    (ψ : ℝ → ℂ) (U : Gamma0OrbitSpace N → ℂ) (z : ℍ) :
    chartPair N hN g m ψ U (Complex.measurableEquivRealProd (z : ℂ)) =
      star (cuspStripSeed m ψ z) * U (orbitProjection N (normalizedScaling N hN g • z)) := by
  have hpoint : horizontalPoint z.im z.im_pos z.re = z := by
    apply UpperHalfPlane.ext
    exact Complex.ext rfl rfl
  change (if hy : 0 < z.im then (Ico (0 : ℝ) 1).indicator (fun x =>
    star (_root_.fourier m (x : UnitAddCircle) * ψ z.im) *
      U (orbitProjection N (normalizedScaling N hN g • horizontalPoint z.im hy x))) z.re else 0) = _
  rw [dif_pos z.im_pos]
  by_cases hx : z.re ∈ Ico (0 : ℝ) 1
  · have hs : z ∈ strip := hx
    simp only [indicator_of_mem hx, hpoint, cuspStripSeed, indicator_of_mem hs,
      ActualInfinityKloostermanSeed20261025a.fourierRadialSeed]
  · have hs : z ∉ strip := hx
    simp only [indicator_of_notMem hx, cuspStripSeed, indicator_of_notMem hs, star_zero, zero_mul]

private theorem chartPair_support (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (m : ℤ)
    (ψ : ℝ → ℂ) (U : Gamma0OrbitSpace N → ℂ) :
    Function.support (fun p => chartWeight p • chartPair N hN g m ψ U p) ⊆ upperChart := by
  intro p hp
  change 0 < p.2
  by_contra hy
  exact hp (by simp [chartPair, hy])

private theorem chartPair_horizontal (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (m : ℤ)
    (ψ : ℝ → ℂ) (U : Gamma0OrbitSpace N → ℂ) (y : ℝ) :
    (∫ x : ℝ, chartWeight (x,y) • chartPair N hN g m ψ U (x,y)) =
      (Ioi (0 : ℝ)).indicator (fun u => ((u⁻¹)^2 : ℝ) • (star (ψ u)*frameFourier N hN g U m u)) y := by
  by_cases hy : 0 < y
  · have hy' : y ∈ Ioi (0 : ℝ) := hy
    rw [indicator_of_mem hy', frameFourier_positive_height N hN g U m hy,
      Complex.real_smul, ← integral_const_mul, ← integral_const_mul,
      ← integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : x ∈ Ico (0 : ℝ) 1
    · simp only [chartPair, dif_pos hy, indicator_of_mem hx, star_mul', Complex.star_def,
        _root_.fourier_neg]
      change ((y⁻¹)^2 : ℝ) • ((starRingEnd ℂ (_root_.fourier m (x : UnitAddCircle))) *
        starRingEnd ℂ (ψ y) * U (orbitProjection N (normalizedScaling N hN g • horizontalPoint y hy x))) = _
      rw [Complex.real_smul]
      ring
    · simp [chartPair, hy, hx]
  · simp [chartPair, hy]

theorem _root_.ImbalancedChen.Part3.NormalizedCuspCompactPoincare20261026b.framePoincare_pairing_eq_fourier (N : ℕ) [NeZero N] (hN : 0 < N) (g : SL(2, ℤ)) (m : ℤ)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hp : tsupport ψ ⊆ Ioi (0 : ℝ))
    (U : Gamma0OrbitSpace N → ℂ) (hU : MemLp U 2 (carrierPushforward N)) :
    (∫ q, star (complexPoincare N (physicalFrameSeed N hN g m ψ) q) * U q ∂carrierPushforward N) =
      ∫ y in Ioi (0 : ℝ), ((y⁻¹)^2 : ℝ) • (star (ψ y)*frameFourier N hN g U m y) := by
  obtain ⟨hint, heq⟩ := framePoincare_pairing_eq_strip N hN g m ψ hψ hc hp U hU
  let P := chartPair N hN g m ψ U
  let G := fun p => chartWeight p • P p
  have e : ∀ z : ℍ, P (Complex.measurableEquivRealProd (z : ℂ)) = _ := chartPair_coord N hN g m ψ U
  have hP : Integrable P chartMeasure := chart_integrable_of_canonical_integrable _
    (hint.congr (ae_of_all _ (fun z => (e z).symm)))
  have hGs : IntegrableOn G upperChart (volume : Measure (ℝ × ℝ)) :=
    (integrable_withDensity_iff_integrable_smul chartWeight_measurable).mp hP
  have hG := (integrableOn_iff_integrable_of_support_subset (chartPair_support N hN g m ψ U)).mp hGs
  have hprod : Integrable G ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using hG
  rw [heq]
  calc
    _ = ∫ z : ℍ, P (Complex.measurableEquivRealProd (z : ℂ)) :=
      integral_congr_ae (ae_of_all _ (fun z => (e z).symm))
    _ = ∫ p, P p ∂chartMeasure := canonical_integral_eq_chart_integral _
    _ = ∫ p in upperChart, G p := by
      rw [chartMeasure, integral_withDensity_eq_integral_smul chartWeight_measurable]
    _ = ∫ p, G p := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp'
      by_contra hs
      exact hp' (chartPair_support N hN g m ψ U hs)
    _ = ∫ y : ℝ, ∫ x : ℝ, G (x,y) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod_symm _ hprod
    _ = _ := by
      rw [← integral_indicator measurableSet_Ioi]
      exact integral_congr_ae (ae_of_all _ (chartPair_horizontal N hN g m ψ U))

end
end ImbalancedChen.Part3.NormalizedCuspCompactFourierFubini20261026b
