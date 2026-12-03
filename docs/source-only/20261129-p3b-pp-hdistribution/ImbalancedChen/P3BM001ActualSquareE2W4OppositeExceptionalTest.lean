import ImbalancedChen.Part3ActualExceptionalLiteralTransform
import ImbalancedChen.Part3ExceptionalWeightExtension
import ImbalancedChen.Part3ActualLiteralPacketIntegral

/-! The exceptional test in the archived opposite-sign trace carries
the factor 8 multiplying its literal K transform. This supplies the
test and Fourier-mode bounds required of that coefficient in F041. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open ActualExceptionalLiteralK20261202 (theta logBudget)
open ActualExceptionalLiteralTransform20261202 (transformBudget literal_exceptional_transform_le_power)
open ActualOppositeBesselTransform20261112 (kTransform)
open ExceptionalWeightExtension
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open P3ActualSampledLatticeSourceOnly (testWeight)
open P3ActualLiteralPacketIntegralSourceOnly.PacketData (weight_one_le)

theorem f041ActualOppositeExceptional_test_bound :
    ∃ CE : ℝ, 0 ≤ CE ∧
      (∀ J₀ (ell : D4 → ℤ), CE ≤ CE*testWeight J₀ (ell 0)) ∧
      ∀ (ell : D4 → ℤ) {Y₀ lambda : ℝ}, 0 < Y₀ → (975:ℝ)/4096 ≤ lambda →
        ‖(8:ℂ)*kTransform ((tau lambda:ℂ)/2) (spectralTest ell Y₀)‖ ≤
          CE*(1+|Real.log Y₀|)/(1+Y₀)*(1+1/Y₀)^(tau lambda) := by
  let L := 1+Real.log 2+Real.log 16
  let C := 8160*(2:ℝ)^theta*(16:ℝ)^theta
  have hL : 1 ≤ L := by
    have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h₁₆ : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    dsimp only [L]
    linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCE : 0 ≤ 8*C*L := by
    exact mul_nonneg (mul_nonneg (by norm_num) hC) (zero_le_one.trans hL)
  refine ⟨8*C*L, hCE, ?_, ?_⟩
  · intro J₀ ell
    exact le_mul_of_one_le_right hCE (weight_one_le J₀ (ell 0))
  intro ell Y₀ lambda hY₀ hlambda
  have hτ := tau_nonneg lambda
  have hτcap : |tau lambda| ≤ theta := by
    rw [abs_of_nonneg hτ]
    exact tau_le_seven_thirtyseconds hlambda
  have hlog : logBudget (Y₀/16) ≤ L+|Real.log Y₀| := by
    unfold logBudget
    rw [Real.log_div hY₀.ne' (by norm_num)]
    have h₁₆ : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have hn : -Real.log Y₀ ≤ |Real.log Y₀| := neg_le_abs _
    have hmax : max 0 (-(Real.log Y₀-Real.log 16)) ≤ Real.log 16+|Real.log Y₀| :=
      max_le (by positivity) (by linarith)
    dsimp only [L]
    linarith
  have hlog' : logBudget (Y₀/16) ≤ L*(1+|Real.log Y₀|) := by
    have h := mul_nonneg (sub_nonneg.mpr hL) (abs_nonneg (Real.log Y₀))
    exact hlog.trans (by nlinarith only [h])
  have hTest := literal_exceptional_transform_le_power ell hY₀ hτcap
  rw [abs_of_nonneg hτ] at hTest
  rw [norm_mul, show ‖(8:ℂ)‖ = 8 by norm_num]
  calc
    _ ≤ 8*transformBudget Y₀*(1+1/Y₀)^(tau lambda) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hTest (by norm_num : (0:ℝ) ≤ 8)
    _ ≤ 8*(C*(L*(1+|Real.log Y₀|))/(1+Y₀))*(1+1/Y₀)^(tau lambda) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog' hC)
        (by linarith)
    _ = _ := by ring

end
end ImbalancedChen.Part3.M001
