import ImbalancedChen.Part3ActualPositiveHolomorphicWeights

/-! The original compact positive test after the full odd-Bessel projection.
The odd order `2*j+1` is expanded here so the weighted Petersson series
and the later contour identity share the same residual. -/
namespace ImbalancedChen.Part3.OriginalPositiveStrip20261112
noncomputable section
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open ActualPositiveHolomorphicWeights20261112 (intJ moment)

def residual (ell : D4 → ℤ) (Y q : ℝ) := spectralTest ell Y q -
  ∑' j : ℕ, 2 * ((2*j+1:ℕ):ℂ) * moment (2*j+1) (spectralTest ell Y) * intJ (2*j+1) q

end
end ImbalancedChen.Part3.OriginalPositiveStrip20261112
