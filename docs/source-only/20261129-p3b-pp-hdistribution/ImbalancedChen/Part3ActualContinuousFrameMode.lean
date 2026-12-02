import ImbalancedChen.Part3OriginalPoincareFrame
import ImbalancedChen.Part3ActualContinuousNativeQuotient
import ImbalancedChen.Part3ActualCompactZeroPairing
import ImbalancedChen.Part3ComplexOrderKQCalculus
import ImbalancedChen.Part3ActualNativeRGeometric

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

private theorem neg_phase (m : ℤ) (x : ℝ) : fourier (-m) (x : UnitAddCircle) = fourierPhase m x := by
  rw [fourier_coe_apply]
  unfold fourierPhase
  push_cast
  congr 1
  ring

theorem actual_frame_mode {N : ℕ} [NeZero N] (a : Parameters N) (one : Bool)
    (m : ℤ) (hm : m ≠ 0) (t y : ℝ) (hy : 0 < y) :
    frameFourier N (NeZero.pos N) (originalFrame one) (quotientProfile a t) m y =
      radial m t y*nativeR a one m t := by
  rw [← critical_physical_mode N a one m hm t y hy,
    frameFourier_positive_height N (NeZero.pos N) _ _ m hy, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, testedMode]
  apply intervalIntegral.integral_congr
  intro x _
  have hx : ActualCompactBruhatKernel20261025a.horizontalPoint y hy x =
      PrincipalRealPositiveC20261202.horizontalPoint y hy x := rfl
  have hf (z : ℍ) : cuspFamily N (nativeFrameOrbit N (parameterFrame a)) (criticalPoint t) z =
      physicalFamily N t a z := by
    change cuspFamily N ((youngCuspEquiv N) a) (criticalPoint t) z = _
    simp only [cuspFamily, physicalFamily, Equiv.symm_apply_apply]
  simp only [neg_phase, quotientProfile_projection, hx, hf, originalFrame, observerFrame]

theorem radialProbe_integrable (m : ℤ) (hm : m ≠ 0) (ψ : ℝ → ℂ) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hpos : tsupport ψ ⊆ Ioi (0 : ℝ)) (t : ℝ) :
    IntegrableOn (fun y : ℝ => ((y⁻¹)^2 : ℝ) • (star (ψ y)*radial m t y)) (Ioi 0) := by
  let P := fun y : ℝ => ((y⁻¹)^2 : ℝ) • (star (ψ y)*radial m t y)
  have hM : 0 < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
  have hK : ContinuousOn (fun y : ℝ => ComplexOrderKBridgeSourceOnly.complexOrderK
      (criticalPoint t-1/2) (2*Real.pi*|(m : ℝ)| *y)) (tsupport ψ) := by
    intro y hy
    have harg : Continuous (fun y : ℝ => 2*Real.pi*|(m : ℝ)| * y) :=
      continuous_const.mul continuous_id
    have hq : 0 < 2*Real.pi*|(m : ℝ)| *y := mul_pos (by positivity) (hpos hy)
    exact (ContinuousAt.comp' (f := fun y : ℝ => 2*Real.pi*|(m : ℝ)| * y) (x := y)
      (ComplexOrderKBridgeSourceOnly.complexOrderK_continuousAt_positive _ hq)
      harg.continuousAt).continuousWithinAt
  have hP : ContinuousOn P (tsupport ψ) :=
    ((continuousOn_id.inv₀ (fun y hy => (hpos hy).ne')).pow 2).smul
      (hψ.star.continuousOn.mul ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sqrt)).continuousOn.mul hK))
  have hsupp : Function.support P ⊆ tsupport ψ := by
    intro y hy
    by_contra h
    exact hy (by simp [P,image_eq_zero_of_notMem_tsupport h])
  exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp
    (ContinuousOn.integrableOn_compact hc hP)).integrableOn

end
end ImbalancedChen.Part3.ActualContinuousPoincarePairing20261110
