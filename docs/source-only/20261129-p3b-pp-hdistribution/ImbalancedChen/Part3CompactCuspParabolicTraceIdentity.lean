import ImbalancedChen.Part3Gamma0ActualParabolicUnfolding
import ImbalancedChen.Part3InfinityZeroActualAllDenominatorAssembly

/-! This identifies the original compact coset sum with the parabolic
trace to which the actual quotient unfolding applies. -/
namespace ImbalancedChen.Part3.CompactCuspQuotientGeometricPairing20261025a
noncomputable section
open ActualInfinityKloostermanSeed20261025a
open CompactParabolicNormalIndex20261025a
open Gamma0ActualParabolicUnfolding20261025a
open Gamma0ParabolicEffectiveDecomposition20261025a
open Gamma0ParabolicCosetRows20261025a

theorem actualCompactPoincare_eq_parabolicTrace (N : ℕ) (n : ℤ)
    (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    actualCompactPoincare N n φ z = parabolicTraceComplex N (fourierRadialSeed n φ) z := by
  apply tsum_congr
  intro q
  have h := periodicSeedOnCosets_mk N (fourierRadialSeed n φ)
    (fourierRadialSeed_integer_periodic n φ) z (Quotient.out q)
  change periodicSeedOnCosets N (fourierRadialSeed n φ)
    (fourierRadialSeed_integer_periodic n φ) z q =
      fourierRadialSeed n φ (Quotient.out q • z)
  simpa only [Quotient.out_eq] using h


end
end ImbalancedChen.Part3.CompactCuspQuotientGeometricPairing20261025a
