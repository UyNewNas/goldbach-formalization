import ImbalancedChen.Part3ActualOppositeContinuousWeight
import ImbalancedChen.Part3OriginalScaledSeed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Height dilation preserves the original physical probe for every nonzero
signed frequency, in both arbitrary complex order and critical-line order. -/
namespace ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110

noncomputable section
open Set MeasureTheory Complex
open ActualContinuousPoincarePairing20261110 ActualCriticalCuspEvaluation20261110

/-- The true y⁻²dy and the sqrt(y) in the K Fourier expansion both
enter the factor |m|⁻¹/². No division by a Fourier transform occurs. -/
theorem common_orderProbe (m : ℤ) (hm : m ≠ 0) (ψ : ℝ → ℂ) (ν : ℂ) :
    orderProbe m (scaledSeed m ψ) ν = orderProbe 1 ψ ν := by
  let c := |(m : ℝ)|
  have hC : 0 < c := abs_pos.mpr (by exact_mod_cast hm)
  let F := fun u : ℝ => ((u⁻¹)^2 : ℝ) • (star (ψ u)*orderRadial 1 ν u)
  have sub := integral_comp_mul_left_Ioi' F 0 hC
  rw [mul_zero] at sub
  have jac (y : ℝ) (hy : 0 < y) :
      (y⁻¹)^2*(Real.sqrt c)⁻¹*(2*Real.sqrt y) =
        c*((c*y)⁻¹)^2*(2*Real.sqrt (c*y)) := by
    rw [Real.sqrt_mul hC.le]
    field_simp [hC.ne',hy.ne',(Real.sqrt_pos.mpr hC).ne']
    ring_nf
    simp [Real.sq_sqrt hC.le]
  change (∫ y in Ioi (0 : ℝ), ((y⁻¹)^2 : ℝ) • (star (scaledSeed m ψ y)*orderRadial m ν y)) =
    ∫ u in Ioi (0 : ℝ), F u
  rw [← sub,← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have harg : 2*Real.pi*|(m : ℝ)| * y = 2*Real.pi*(c*y) := by dsimp [c]; ring
  have hJ := congrArg (fun r : ℝ => (r : ℂ)) (jac y hy)
  push_cast at hJ
  let K := ComplexOrderKBridgeSourceOnly.complexOrderK ν (2*Real.pi*(c*y))
  calc
    _ = ((((y : ℂ)⁻¹)^2 * (Real.sqrt c : ℂ)⁻¹) * (2*(Real.sqrt y : ℂ))) * (star (ψ (c*y))*K) := by
      simp only [scaledSeed,orderRadial,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_inv,harg,
        star_mul,Complex.star_def,map_inv₀,Complex.conj_ofReal,K,c]
      ring
    _ = (((c : ℂ)*(((c : ℂ)*(y : ℂ))⁻¹)^2)*(2*(Real.sqrt (c*y) : ℂ))) * (star (ψ (c*y))*K) := by rw [hJ]
    _ = c • F (c*y) := by
      simp only [F,orderRadial,Int.cast_one,abs_one,mul_one,Complex.real_smul,Complex.ofReal_pow,
        Complex.ofReal_inv,Complex.ofReal_mul,K]
      ring

theorem common_radialProbe (m : ℤ) (hm : m ≠ 0) (ψ : ℝ → ℂ) (t : ℝ) :
    radialProbe m (scaledSeed m ψ) t = radialProbe 1 ψ t :=
  common_orderProbe m hm ψ (criticalPoint t-1/2)

end
end ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110
