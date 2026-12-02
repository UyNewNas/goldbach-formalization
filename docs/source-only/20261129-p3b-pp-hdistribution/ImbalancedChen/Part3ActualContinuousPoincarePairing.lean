import ImbalancedChen.Part3ActualContinuousFramedPairing
import ImbalancedChen.Part3ActualContinuousFrameMode

/-! Physical signed Poincaré tests against the actual native quotient profiles
in the original two frames. -/

namespace ImbalancedChen.Part3.ActualContinuousPoincarePairing20261110

noncomputable section
open Set Filter MeasureTheory Matrix Complex UpperHalfPlane AddCircle
open scoped MatrixGroups UpperHalfPlane BigOperators
open ActualContinuousSpatialProfiles20261110 ActualContinuousClassFourier20261110
open ActualOrdinaryContinuousModes20261110 ActualYoungFormalClass20261110
open ActualCriticalCuspEvaluation20261110 ActualYoungCriticalCusps20261110
open ActualCharacterCuspExpansion20261110 ActualCuspDenominatorClasses20261110
open Gamma0QuotientCellPushforward20261025a Gamma0GeneralCuspUnitPeriod20261025a
open NormalizedCuspCompactPoincare20261026b NormalizedCuspCompactFourierFubini20261026b
open PowerSeedFourierLaplaceFubini GeometricCriticalEisenstein20261123

/-- Both genuine compact Poincare vectors test every actual incoming
cusp function. The negative Fourier phase belongs to the conjugated
seed, and R is the original sqrt(|m|) rho_W at the same physical cusp. -/
theorem original_spatial_pairing {N : ℕ} [NeZero N] (a : Parameters N) (one : Bool)
    (m : ℤ) (hm : m ≠ 0) (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hpos : tsupport ψ ⊆ Ioi (0 : ℝ)) (t : ℝ) :
    Integrable (fun q => star (originalPoincare N one m ψ q)*quotientProfile a t q) (carrierPushforward N) ∧
    (∫ q, star (originalPoincare N one m ψ q)*quotientProfile a t q ∂carrierPushforward N) =
      radialProbe m ψ t*nativeR a one m t := by
  rw [original_eq_framed N one m ψ hc hpos]
  obtain ⟨hI,hE⟩ := framed_pair (originalFrame one) a t m ψ hψ hc hpos
  refine ⟨hI,hE.trans ?_⟩
  rw [radialProbe,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change ((y⁻¹)^2 : ℝ) •
    (star (ψ y) * frameFourier N (NeZero.pos N) (originalFrame one) (quotientProfile a t) m y) =
    (((y⁻¹)^2 : ℝ) • (star (ψ y) * radial m t y)) * nativeR a one m t
  rw [actual_frame_mode a one m hm t y hy,← mul_assoc,smul_mul_assoc]

end
end ImbalancedChen.Part3.ActualContinuousPoincarePairing20261110
