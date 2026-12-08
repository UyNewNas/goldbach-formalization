import ImbalancedChen.Part3ActualImaginaryMaassFourierK
import ImbalancedChen.Part3NormalizedCuspRawStripEnergy
import ImbalancedChen.Part3ActualFrameL2Fourier
import ImbalancedChen.Part3ActualOppositeBesselTransform

/-! Extend the accepted physical imaginary-order Fourier classification
from a high tail to all positive heights on the very same quotient lift.
The quotient L2 theorem supplies every lower positive cutoff; overlapping
tails identify one coefficient before the height is quantified. -/
namespace ImbalancedChen.Part3.ActualImaginaryMaassFourierK20261026b

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open ActualMaassFourierODE20261026a
open ComplexOrderKBridgeSourceOnly
open Gamma0QuotientCellPushforward20261025a
open NormalizedCuspHighTailMeasure20261026b
open Gamma0GeneralCuspUnitPeriod20261025a
open ActualQuotientHighStripL220261026a
open MaassWeightedCoordinateL220261024zz
open NormalizedCuspCompactFourierFubini20261026b
open NormalizedCuspCompactQuotientLp20261026b
open OriginalContinuousPoincarePackets20261110
attribute [local instance] Measure.Subtype.measureSpace

private theorem all_positive_of_all_strip_energy
    {u : ℝ × ℝ → ℂ} {tau : ℝ} {n : ℤ}
    (hu : ContDiffOn ℝ 2 u upperDomain)
    (hp : ∀ x y : ℝ, 0 < y → u (x+1,y)=u (x,y))
    (hPDE : ∀ p ∈ upperDomain,
      -(p.2 : ℂ)^2*(partialX (partialX u) p+partialY (partialY u) p) =
        ((1/4+tau^2 : ℝ) : ℂ)*u p)
    (hn : n ≠ 0)
    (hstrip : ∀ Y : ℝ, 0 < Y →
      Integrable (fun p : PeriodCell × ℝ => p.2⁻¹^2*‖u (p.1,p.2)‖^2)
        ((volume : Measure PeriodCell).prod (volume.restrict (Ioi Y)))) :
    ∃! rho : ℂ, ∀ y : ℝ, 0 < y →
      coefficient u n y = rho*(Real.sqrt y : ℂ)*
        complexOrderK ((tau : ℂ)*Complex.I) (2*Real.pi*|(n : ℝ)| * y) := by
  obtain ⟨rho,_hrho,hunique⟩ := actual_nonzero_coefficient_eq_unique_imaginaryK
    hu hp hPDE hn (show (0:ℝ)<1 by norm_num) (hstrip 1 (by norm_num))
  refine ⟨rho,?_,?_⟩
  · intro y hy
    let Y : ℝ := min 1 y / 2
    have hY : 0 < Y := div_pos (lt_min (by norm_num) hy) (by norm_num)
    have hYone : Y ≤ 1 := by
      have hh := min_le_left (1:ℝ) y
      dsimp only [Y]
      linarith
    have hYy : Y < y := by
      have hh := min_le_right (1:ℝ) y
      dsimp only [Y]
      linarith
    obtain ⟨c,hc,_⟩ := actual_nonzero_coefficient_eq_unique_imaginaryK
      hu hp hPDE hn hY (hstrip Y hY)
    have hcrho : c = rho := hunique c (fun z hz => hc z (hYone.trans_lt hz))
    simpa only [hcrho] using hc y hYy
  · intro c hc
    exact hunique c (fun y hy => hc y (zero_lt_one.trans hy))

private theorem normalized_coefficient_eq_frameFourier
    (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ))
    (U : Gamma0OrbitSpace N → ℂ) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    coefficient (chartPullback (U ∘ normalizedCuspQuotientMap N hN g)) n y =
      frameFourier N hN g U n y := by
  rw [coefficient, periodIntegral_eq_interval,
    intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ico,
    frameFourier_positive_height N hN g U n hy]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x _hx
  have hxy : (x,y) ∈ CanonicalTensorHyperbolicLaplacianForm20261024z.upperChart := hy
  simp only [phased, phase, chartPullback, dif_pos hxy, Function.comp_apply,
    normalizedCuspQuotientMap, frameAction, ActualCompactBruhatKernel20261025a.horizontalPoint]

/-- The same normalized quotient representative has one signed nonzero
physical Fourier row at every positive height, in the exact orderRadial
normalization used by the original B15 hFourier premise. The quotient
norm supplies all strip energies. No Fourier-shape or coefficient ODE
is assumed, and this theorem does not construct a Maass eigenbasis. -/
theorem actual_normalized_cusp_frameFourier_eq_unique_imaginaryK
    (N : ℕ) [NeZero N] (hN : 0 < N) (g : SL(2, ℤ))
    (U : Gamma0OrbitSpace N → ℂ) (hU : MemLp U 2 (carrierPushforward N))
    {tau : ℝ} {n : ℤ}
    (hu : ContDiffOn ℝ 2
      (chartPullback (U ∘ normalizedCuspQuotientMap N hN g)) upperDomain)
    (hp : ∀ x y : ℝ, 0 < y →
      chartPullback (U ∘ normalizedCuspQuotientMap N hN g) (x+1,y) =
        chartPullback (U ∘ normalizedCuspQuotientMap N hN g) (x,y))
    (hPDE : ∀ p ∈ upperDomain,
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (U ∘ normalizedCuspQuotientMap N hN g))) p +
          partialY (partialY (chartPullback (U ∘ normalizedCuspQuotientMap N hN g))) p) =
        ((1/4+tau^2 : ℝ) : ℂ) *
          chartPullback (U ∘ normalizedCuspQuotientMap N hN g) p)
    (hn : n ≠ 0) :
    ∃! R : ℂ, ∀ y : ℝ, 0 < y →
      frameFourier N hN g U n y =
        orderRadial n ((tau : ℂ)*Complex.I) y * R := by
  obtain ⟨rho,hrho,hunique⟩ := all_positive_of_all_strip_energy hu hp hPDE hn
    (fun Y hY => normalized_cusp_quotient_raw_strip_energy N hN g U hU hY)
  refine ⟨rho/2,?_,?_⟩
  · intro y hy
    rw [← normalized_coefficient_eq_frameFourier N hN g U n hy, hrho y hy]
    dsimp only [orderRadial]
    ring
  · intro R hR
    have htwice : 2*R = rho := hunique (2*R) (by
      intro y hy
      rw [normalized_coefficient_eq_frameFourier N hN g U n hy, hR y hy]
      dsimp only [orderRadial]
      ring)
    apply (eq_div_iff (show (2:ℂ) ≠ 0 by norm_num)).mpr
    simpa only [mul_comm] using htwice

end
end ImbalancedChen.Part3.ActualImaginaryMaassFourierK20261026b
