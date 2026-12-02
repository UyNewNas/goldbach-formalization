import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The original positive Gaussian and orbital logarithmic weights. -/
noncomputable section
namespace ImbalancedChen.Part3.OriginalRegularPreKuznetsovGaussian20261113
def weight (K r : ℝ) : ℝ := r^2*Real.exp (-(r/K)^2)

theorem weight_nonnegative (K r : ℝ) : 0≤weight K r :=
  mul_nonneg (sq_nonneg _) (Real.exp_pos _).le


end ImbalancedChen.Part3.OriginalRegularPreKuznetsovGaussian20261113

namespace ImbalancedChen.Part3.OriginalRegularPreKuznetsovAverage20261113
open MeasureTheory
open OriginalRegularPreKuznetsovGaussian20261113 (weight)
def G (K ξ : ℝ) := Real.exp (-(K*ξ)^2)
def P (K ξ : ℝ) := (1-2*(K*ξ)^2)*G K ξ

theorem gaussian_integrable {K : ℝ} (hK : 0<K) : Integrable (G K) := by
  change Integrable (fun ξ : ℝ => Real.exp (-(K*ξ)^2))
  simpa only [mul_pow,neg_mul] using integrable_exp_neg_mul_sq (sq_pos_of_pos hK)

theorem gaussian_first_integrable {K : ℝ} (hK : 0<K) :
    Integrable (fun ξ : ℝ => ξ*G K ξ) := by
  simpa only [G,mul_pow,neg_mul] using integrable_mul_exp_neg_mul_sq (sq_pos_of_pos hK)

theorem gaussian_second_integrable {K : ℝ} (hK : 0<K) :
    Integrable (fun ξ : ℝ => ξ^2*G K ξ) := by
  simpa only [G,mul_pow,neg_mul,Real.rpow_two] using
    (integrable_rpow_mul_exp_neg_mul_sq (sq_pos_of_pos hK) (by norm_num : (-1:ℝ)<(2:ℝ)))

theorem polynomial_integrable {K : ℝ} (hK : 0<K) : Integrable (P K) := by
  have p := (gaussian_integrable hK).sub ((gaussian_second_integrable hK).const_mul (2*K^2))
  apply p.congr
  filter_upwards with ξ
  simp only [P,Pi.sub_apply];ring

theorem weight_integrable {K : ℝ} (hK : 0<K) : Integrable (weight K) := by
  apply (gaussian_second_integrable (inv_pos.mpr hK)).congr
  filter_upwards with r
  dsimp only [G,weight]
  rw [div_eq_inv_mul]

end ImbalancedChen.Part3.OriginalRegularPreKuznetsovAverage20261113
end
