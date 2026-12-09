import ImbalancedChen.Part3ActualImaginaryMaassFourierGlobal
import ImbalancedChen.Part3ActualRealMaassFourierK

/-! The original exceptional Maass row in the same physical frame and
orderRadial convention as the regular row. No new Fourier-shape hypothesis. -/
namespace ImbalancedChen.Part3.ActualImaginaryMaassFourierK20261026b
noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open ActualMaassFourierODE20261026a
open ActualRealMaassFourierK20261026a
open ComplexOrderKBridgeSourceOnly
open Gamma0QuotientCellPushforward20261025a
open NormalizedCuspHighTailMeasure20261026b
open Gamma0GeneralCuspUnitPeriod20261025a
open ActualQuotientHighStripL220261026a
open MaassWeightedCoordinateL220261024zz
open NormalizedCuspCompactFourierFubini20261026b
open NormalizedCuspCompactQuotientLp20261026b
open OriginalContinuousPoincarePackets20261110
open private normalized_coefficient_eq_frameFourier from ImbalancedChen.Part3ActualImaginaryMaassFourierGlobal
attribute [local instance] Measure.Subtype.measureSpace

/-- For one actual exceptional L² representative, choose the row by its
literal height-one Fourier coefficient. The quotient L² norm supplies the
strip hypothesis at every positive cutoff. -/
theorem actual_normalized_cusp_frameFourier_eq_realK
    (N : ℕ) [NeZero N] (hN : 0 < N) (g : SL(2, ℤ))
    (U : Gamma0OrbitSpace N → ℂ) (hU : MemLp U 2 (carrierPushforward N))
    {nu : ℝ} {n : ℤ}
    (hu : ContDiffOn ℝ 2
      (chartPullback (U ∘ normalizedCuspQuotientMap N hN g)) upperDomain)
    (hp : ∀ x y : ℝ, 0 < y →
      chartPullback (U ∘ normalizedCuspQuotientMap N hN g) (x+1,y) =
        chartPullback (U ∘ normalizedCuspQuotientMap N hN g) (x,y))
    (hnu : 0 ≤ nu)
    (hPDE : ∀ p ∈ upperDomain,
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (U ∘ normalizedCuspQuotientMap N hN g))) p +
          partialY (partialY (chartPullback (U ∘ normalizedCuspQuotientMap N hN g))) p) =
        (1/4-(nu : ℂ)^2) *
          chartPullback (U ∘ normalizedCuspQuotientMap N hN g) p)
    (hn : n ≠ 0) :
    ∀ y : ℝ, 0 < y →
      frameFourier N hN g U n y =
        orderRadial n (nu : ℂ) y *
          (realMaassKCoefficient (chartPullback
            (U ∘ normalizedCuspQuotientMap N hN g)) n nu / 2) := by
  intro y hy
  rw [← normalized_coefficient_eq_frameFourier N hN g U n hy]
  have hY : 0 < y/2 := by positivity
  have hstrip := normalized_cusp_quotient_raw_strip_energy N hN g U hU hY
  rw [actual_nonzero_coefficient_eq_realK hu hp hnu hPDE hY hstrip hn hy]
  unfold orderRadial
  ring

end
end ImbalancedChen.Part3.ActualImaginaryMaassFourierK20261026b
