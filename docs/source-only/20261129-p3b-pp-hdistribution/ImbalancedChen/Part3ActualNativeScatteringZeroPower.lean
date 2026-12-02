import ImbalancedChen.Part3NativeCuspComplexPowerFourier
import ImbalancedChen.Part3RealPowerSeedConstantMode

/-! Zero Fourier coefficient of the same original complex power kernel
used by the native cusp scattering rows. -/
namespace ImbalancedChen.Part3.ActualNativeScatteringConstant20261110

noncomputable section
open Complex Set MeasureTheory Filter Topology
open PowerSeedFourierLaplaceFubini PowerSeedGaussianLaplace
open NativeCuspComplexPowerFourier20261027

def gammaFactor (s : ℂ) : ℂ :=
  (Real.sqrt Real.pi : ℂ) * Complex.Gamma (s-1/2) / Complex.Gamma s

private theorem zero_real (y : ℝ) (hy : 0 < y) (t : ℝ) (ht : 1 < t) :
    actualPowerFourier y 0 (t : ℂ) = gammaFactor (t : ℂ) * (y : ℂ)^(1-(t : ℂ)) := by
  have h := ImbalancedChen.Part3RealPowerSeedConstantMode.integral_powerSeed
    (by linarith : 1/2 < t) hy
  simp only [actualPowerFourier,oscillatoryKernel,fourierPhase,Int.cast_zero,mul_zero,neg_zero,zero_mul,
    Complex.exp_zero,one_mul,complexPowerSeed_ofReal hy,integral_complex_ofReal]
  change ((∫ x : ℝ, y^t/(x^2+y^2)^t : ℝ) : ℂ) = _
  rw [h,gammaFactor,show (t : ℂ)-1/2=((t-1/2 : ℝ) : ℂ) by push_cast; rfl,
    show 1-(t : ℂ)=((1-t : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal,Complex.Gamma_ofReal,← Complex.ofReal_cpow hy.le]
  push_cast; rfl

private theorem outgoing_analytic (y : ℝ) (hy : 0 < y) :
    AnalyticOnNhd ℂ (fun s : ℂ => gammaFactor s*(y : ℂ)^(1-s)) {s : ℂ | 1 < s.re} := by
  have hG (v : ℂ) (hv : 0 < v.re) : DifferentiableAt ℂ Complex.Gamma v := by
    apply Complex.differentiableAt_Gamma
    intro n hn
    have h := congrArg Complex.re hn
    simp only [Complex.neg_re,Complex.natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  apply DifferentiableOn.analyticOnNhd _ (isOpen_Ioi.preimage Complex.continuous_re)
  intro s hs
  change 1 < s.re at hs
  have h1 : 0 < (s-(1/2 : ℂ)).re := by simp; linarith
  have hg := (hG _ h1).comp s (differentiableAt_id.sub_const (1/2 : ℂ))
  have h2 := hG s (by linarith)
  have hden : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hp : DifferentiableAt ℂ (fun w : ℂ => 1 - w) s :=
    (differentiableAt_const (c := (1 : ℂ)) (x := s)).sub differentiableAt_id
  have ho : DifferentiableAt ℂ (fun w => gammaFactor w * (y : ℂ)^(1-w)) s :=
    (((hg.const_mul (Real.sqrt Real.pi : ℂ)).div h2 hden).mul
      (hp.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))))
  exact ho.differentiableWithinAt

/-- The zero mode of the same complex power kernel whose nonzero modes
were evaluated in the native Fourier supplier. -/
theorem actualPowerFourier_zero (y : ℝ) (hy : 0 < y) (s : ℂ) (hs : 1 < s.re) :
    actualPowerFourier y 0 s = gammaFactor s*(y : ℂ)^(1-s) := by
  let U : Set ℂ := {v : ℂ | 1 < v.re}
  have hu : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear (1 : ℝ)).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by norm_num [U]
  have hcl : (2 : ℂ) ∈ closure
      ({v : ℂ | actualPowerFourier y 0 v = gammaFactor v*(y : ℂ)^(1-v)} \ {2}) := by
    have hi : (2 : ℂ) ∈ closure (Complex.ofReal '' Ioi (2 : ℝ)) :=
      mem_closure_image Complex.continuous_ofReal.continuousAt (by simp)
    apply (closure_mono ?_) hi
    rintro z ⟨t,ht,rfl⟩
    have ht' : (2 : ℝ) < t := ht
    refine ⟨zero_real y hy t (by linarith),?_⟩
    intro he
    have h : t = 2 := by exact_mod_cast (show (t : ℂ) = 2 from he)
    linarith
  exact ((actualPowerFourier_analyticOnNhd hy 0).eqOn_of_preconnected_of_mem_closure
    (outgoing_analytic y hy) hu h2 hcl) hs

end
end ImbalancedChen.Part3.ActualNativeScatteringConstant20261110
