import ImbalancedChen.Part3NativeCuspComplexPowerFourier
import ImbalancedChen.Part3ActualComplexOrderKEntire

/-! The physical nonzero K Fourier kernel is entire in the spectral
parameter at each positive observation height. -/
namespace ImbalancedChen.Part3.GeometricCriticalEisenstein20261123

noncomputable section
open Complex NativeCuspComplexPowerFourier20261027 ComplexOrderKEntire20261025a

theorem kernel_entire {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) :
    Differentiable ℂ (nonzeroKExpression y n) := by
  have hn' : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have hpi : Differentiable ℂ (fun s : ℂ => (Real.pi : ℂ)^s) := fun _ =>
    differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hP : Differentiable ℂ (fun s : ℂ => ((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2)) := fun _ =>
    (differentiableAt_id.sub_const (1/2 : ℂ)).const_cpow (.inl (Complex.ofReal_ne_zero.mpr hn'.ne'))
  have hq : 0 < 2*Real.pi*|(n : ℝ)| * y := by positivity
  have hK := (complexOrderK_differentiable_all hq).comp
    (differentiable_id.sub_const (1/2 : ℂ))
  unfold nonzeroKExpression
  simp only [div_eq_mul_inv]
  exact ((((hpi.const_mul (2 : ℂ)).mul Complex.differentiable_one_div_Gamma).mul hP).mul_const
    (Real.sqrt y : ℂ)).mul hK

end
end ImbalancedChen.Part3.GeometricCriticalEisenstein20261123
