import ImbalancedChen.Part3OriginalPositiveMaassCentralTransform
import ImbalancedChen.Part3PrescribedNegativeKExchange

/-! The original negative Maass scalar and the B15 kernel at the same mode test. -/
namespace ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110

open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open ActualOppositeBesselTransform20261112 (kTransform)

theorem KIntegral_eq_b15_kTransform (ell : D4 → ℤ) (Y t : ℝ) :
    KIntegral ell Y t = kTransform ((t : ℂ) * Complex.I) (spectralTest ell Y) := by
  have horder : (((2*t : ℝ) : ℂ) * Complex.I) = 2 * ((t : ℂ) * Complex.I) := by
    push_cast
    ring
  simp only [KIntegral_eq_complexOrderK, horder, kTransform, mul_div_assoc]

end ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110
