import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! The completed zeta bound for the two original constant waves.
The modified theta Mellin integral is dominated by its strip endpoints. -/
namespace ImbalancedChen.Part3.ActualCompletedHorizontalBand20261112

noncomputable section
open Complex Set MeasureTheory

private theorem theta_mellin_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 3 → ‖completedRiemannZeta₀ w‖ ≤ B := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  let f := P.f_modif
  let W (s : ℂ) (y : ℝ) := (y : ℂ)^(s-1) • f y
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have HI (s : ℂ) : Integrable (W s) μ := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  let B := ∫ y, ‖W 0 y‖ + ‖W 2 y‖ ∂μ
  have hB : 0 ≤ B := integral_nonneg (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨B,hB,?_⟩
  intro w h₀ h₃
  let v := w/2
  have V : 0 ≤ v.re ∧ v.re ≤ 2 := by
    dsimp [v]
    simp only [Complex.div_ofNat_re]
    constructor <;> linarith
  have H : ∀ᵐ y ∂μ, ‖W v y‖ ≤ ‖W 0 y‖+‖W 2 y‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change 0 < y at hy
    have Hpow (s : ℂ) : ‖W s y‖ = y^(s.re-1)*‖f y‖ := by
      simp [W,Complex.norm_cpow_eq_rpow_re_of_pos hy]
    rw [Hpow,Hpow,Hpow]
    rcases le_total y 1 with h | h
    · have hh := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hy h
          (by simp; linarith [V.1] : (0 : ℂ).re-1 ≤ v.re-1)) (norm_nonneg (f y))
      exact hh.trans (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hy.le _) (norm_nonneg _)))
    · have hh := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h
          (by norm_num; linarith [V.2] : v.re-1 ≤ (2 : ℂ).re-1)) (norm_nonneg (f y))
      exact hh.trans (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hy.le _) (norm_nonneg _)))
  have Hm : ‖∫ y, W v y ∂μ‖ ≤ B :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (HI v).norm ((HI 0).norm.add (HI 2).norm) H)
  change ‖(∫ y, W v y ∂μ)/(2 : ℂ)‖ ≤ B
  rw [norm_div,Complex.norm_ofNat]
  exact (div_le_self (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans Hm

/-- The strip used by the two *actual* constant waves has real part in
[0,3]. Only the horizontal edges, of imaginary part at least one, are
needed here. -/
theorem completed_zeta_band :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 3 → 1 ≤ |w.im| → ‖completedRiemannZeta w‖ ≤ B := by
  obtain ⟨D,hD,H⟩ := theta_mellin_bound
  refine ⟨D+2,by linarith,?_⟩
  intro w h₀ h₃ hi
  have a := hi.trans (Complex.abs_im_le_norm w)
  have b : 1 ≤ ‖1-w‖ := hi.trans (by simpa using Complex.abs_im_le_norm (1-w))
  have U (z : ℂ) (hz : 1 ≤ ‖z‖) : ‖1/z‖ ≤ 1 := by
    rw [norm_div,norm_one]
    exact (div_le_iff₀ (zero_lt_one.trans_le hz)).mpr (by simpa using hz)
  rw [completedRiemannZeta_eq]
  calc
    _ ≤ (‖completedRiemannZeta₀ w‖+‖1/w‖)+‖1/(1-w)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ D+2 := by linarith [H w h₀ h₃,U w a,U (1-w) b]

end
end ImbalancedChen.Part3.ActualCompletedHorizontalBand20261112
