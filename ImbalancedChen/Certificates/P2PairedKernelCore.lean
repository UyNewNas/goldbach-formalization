import ImbalancedChen.Certificates.PairedV2FullBuchstab

/-! Original paired weight and residual gain declarations, moved verbatim from P2HistoricalFibreBinding. No numerical certificate imported. -/
namespace ImbalancedChen.Certificates.P2HistoricalFibreBinding
noncomputable section
open scoped Interval

/-- Literal Chen-quarter paired weight in the existing four coordinates. -/
def pairedChenQuarterWeight (K t u z w : ℝ) : ℝ :=
  (K / 4) / (t * u * z ^ 2 * w)

/-- Semantic extra gain: the actual pinned Buchstab function at the exact
paired residual argument, with its original half baseline subtracted. -/
def pairedSemanticBuchstabGain (t u z w : ℝ) : ℝ :=
  LiLiuPrereqBuchstab.buchstab ((1 - t - u - z - w) / z) - (1 : ℝ) / 2

/-- The certificate integrand uses exactly this weight, multiplied by
`1/20` once.  No positivity or nonzero-denominator assumption is hidden. -/
theorem pairedCertificateKernel_eq_weight (K t u z w : ℝ) :
    (K / 80) * pairedFibreKernel t u z w =
      pairedChenQuarterWeight K t u z w * (1 / 20) := by
  rw [pairedFibreKernel_eq]
  unfold pairedChenQuarterWeight
  ring

/-- Exact fourfold integral adapter to the explicit Chen-quarter weight.
The real integration object and its triangular `w` fibre are unchanged. -/
theorem pairedLocalIntegral_eq_weight_integral (K a tl tr ul ur Z : ℝ) :
    pairedLocalIntegral K a tl tr ul ur Z =
      ∫ t in tl..tr, ∫ u in ul..ur, ∫ z in a..Z, ∫ w in a..z,
        pairedChenQuarterWeight K t u z w * (1 / 20) := by
  unfold pairedLocalIntegral
  simp only [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _ht
  apply intervalIntegral.integral_congr
  intro u _hu
  apply intervalIntegral.integral_congr
  intro z _hz
  apply intervalIntegral.integral_congr
  intro w _hw
  exact pairedCertificateKernel_eq_weight K t u z w

end
end ImbalancedChen.Certificates.P2HistoricalFibreBinding
