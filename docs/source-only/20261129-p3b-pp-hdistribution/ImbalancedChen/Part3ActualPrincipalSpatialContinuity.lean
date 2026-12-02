import ImbalancedChen.Part3ActualCharacterSpatialContinuity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! Spatial continuity of the actual principal completed Eisenstein
profile at fixed critical-line parameter, including its central term. -/
noncomputable section
open Set Filter MeasureTheory Complex
open scoped UpperHalfPlane Topology

namespace ImbalancedChen.Part3ActualRamanujanDirichletSeries

def divisorFactor (N : ℕ) (z : ℂ) : ℂ :=
  ∑ d ∈ N.divisors, (d : ℂ) ^ (1 - z)

end ImbalancedChen.Part3ActualRamanujanDirichletSeries

namespace ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence
open Part3ActualRamanujanDirichletSeries ComplexOrderKBridgeSourceOnly

def phase (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)

private theorem norm_phase (n : ℕ) (x : ℝ) : ‖phase n x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

def fourierBesselTerm (n : ℕ) (s : ℂ) (y x : ℝ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ (s - 1 / 2) * divisorFactor (n + 1) (2 * s) *
    complexOrderK (s - 1 / 2) (2 * Real.pi * (n + 1 : ℕ) * y) * phase (n + 1) x

def nonzeroFrequencyPair (n : ℕ) (s : ℂ) (y x : ℝ) : ℂ :=
  fourierBesselTerm n s y x + fourierBesselTerm n s y (-x)

private theorem term_continuous (n : ℕ) (s : ℂ) (g : ℍ → ℝ) (hg : Continuous g) :
    Continuous (fun z : ℍ => fourierBesselTerm n s z.im (g z)) := by
  have hc : 0 < 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := by positivity
  have harg : Continuous (fun z : ℍ => 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z.im) :=
    continuous_const.mul UpperHalfPlane.continuous_im
  have hk : Continuous (fun z : ℍ => complexOrderK (s - 1 / 2) (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z.im)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ContinuousAt.comp' (f := fun z : ℍ => 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z.im) (x := z)
      (complexOrderK_continuousAt_positive _ (mul_pos hc z.im_pos)) harg.continuousAt
  have hphase : Continuous (phase (n + 1) ∘ g) := by
    unfold phase
    fun_prop
  exact (continuous_const.mul hk).mul hphase

private theorem divisor_norm_critical (m : ℕ) (s : ℂ) (hs : s.re = 1 / 2) :
    ‖divisorFactor m (2 * s)‖ ≤ (m : ℝ) := by
  have he : (1 - 2 * s).re = 0 := by simp [Complex.mul_re, hs]
  unfold divisorFactor
  calc
    _ ≤ ∑ d ∈ m.divisors, ‖(d : ℂ) ^ (1 - 2 * s)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ m.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_mem_divisors hd), he, Real.rpow_zero]
    _ = (m.divisors.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast Nat.card_divisors_le_self m

private def principalBand (a : ℝ) (n : ℕ) : ℝ :=
  (2 * Real.exp (2 / (Real.pi * a))) * (((n + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi * a) * ((n + 1 : ℕ) : ℝ)))

private theorem principalBand_summable {a : ℝ} (ha : 0 < a) : Summable (principalBand a) := by
  have h := (Real.summable_pow_mul_exp_neg_nat_mul 1 (mul_pos Real.pi_pos ha)).mul_left
    (2 * Real.exp (2 / (Real.pi * a)))
  change Summable (fun n => principalBand a n)
  simpa only [principalBand, pow_one] using (summable_nat_add_iff 1).mpr h

private theorem term_bound (n : ℕ) (s : ℂ) (hs : s.re = 1 / 2) {a y : ℝ} (ha : 0 < a)
    (hy : a ≤ y) (x : ℝ) : ‖fourierBesselTerm n s y x‖ ≤ principalBand a n / 2 := by
  have hre : (s - 1 / 2).re = 0 := by simp [hs]
  have harg : 2 * Real.pi * a ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y := by
    have hy0 : 0 ≤ y := ha.le.trans hy
    have hN : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have h := hy.trans (le_mul_of_one_le_left hy0 hN)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * Real.pi)
  have hK := norm_complexOrderK_le_exp_neg_half (s - 1 / 2)
    (show 0 < 2 * Real.pi * a by positivity) harg
  rw [hre, abs_zero, zero_add, one_pow, mul_one,
    show 2 * Real.pi * a / 2 = Real.pi * a by ring] at hK
  have hd : Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y) / 2) ≤
      Real.exp (-(Real.pi * a) * ((n + 1 : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ Real.pi * ((n + 1 : ℕ) : ℝ) by positivity)]
  have hKb := hK.trans (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le)
  rw [fourierBesselTerm, norm_mul, norm_mul, norm_mul,
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), hre, Real.rpow_zero, one_mul, norm_phase, mul_one]
  calc
    _ ≤ ((n + 1 : ℕ) : ℝ) * (Real.exp (2 / (Real.pi * a)) *
        Real.exp (-(Real.pi * a) * ((n + 1 : ℕ) : ℝ))) :=
      mul_le_mul (divisor_norm_critical _ s hs) hKb (norm_nonneg _) (by positivity)
    _ = _ := by unfold principalBand; ring

theorem principal_nonzero_spatial (s : ℂ) (hs : s.re = 1 / 2) :
    Continuous (fun z : ℍ => ∑' n : ℕ, nonzeroFrequencyPair n s z.im z.re) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let a := z.im / 2
  have ha : 0 < a := half_pos z.im_pos
  have hloc : ContinuousOn (fun w : ℍ => ∑' n : ℕ, nonzeroFrequencyPair n s w.im w.re)
      (UpperHalfPlane.im ⁻¹' Ioi a) := by
    have hc (n : ℕ) : ContinuousOn (fun w : ℍ => nonzeroFrequencyPair n s w.im w.re)
        (UpperHalfPlane.im ⁻¹' Ioi a) :=
      ((term_continuous n s _ UpperHalfPlane.continuous_re).add
        (term_continuous n s _ UpperHalfPlane.continuous_re.neg)).continuousOn
    have hb (n : ℕ) (w : ℍ) (hw : w ∈ UpperHalfPlane.im ⁻¹' Ioi a) :
        ‖nonzeroFrequencyPair n s w.im w.re‖ ≤ principalBand a n := by
      have hay : a ≤ w.im := le_of_lt hw
      unfold nonzeroFrequencyPair
      calc
        _ ≤ ‖fourierBesselTerm n s w.im w.re‖ + ‖fourierBesselTerm n s w.im (-w.re)‖ := norm_add_le _ _
        _ ≤ principalBand a n / 2 + principalBand a n / 2 :=
          add_le_add (term_bound n s hs ha hay _) (term_bound n s hs ha hay _)
        _ = _ := by ring
    exact continuousOn_tsum hc (principalBand_summable ha) hb
  exact hloc.continuousAt (UpperHalfPlane.continuous_im.continuousAt (Ioi_mem_nhds (half_lt_self z.im_pos)))

end ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence

namespace ImbalancedChen.Part3.CompletedEisensteinReflection20261025a
open ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence

def heightDifference (y : ℝ) (s : ℂ) : ℂ :=
  (y : ℂ) ^ s - (y : ℂ) ^ (1 - s)

def reflectionHeightQuotient (y : ℝ) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * dslope (heightDifference y) (1 / 2 : ℂ) s

theorem heightDifference_half (y : ℝ) : heightDifference y (1 / 2) = 0 := by
  unfold heightDifference
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, sub_self]

theorem reflectionHeightQuotient_eq_div (y : ℝ) (s : ℂ) (hs : s ≠ 1 / 2) :
    reflectionHeightQuotient y s = heightDifference y s / (2 * s - 1) := by
  have hd : s - (1 / 2 : ℂ) ≠ 0 := sub_ne_zero.mpr hs
  have hd' : 2 * s - 1 ≠ 0 := by
    intro h
    apply hs
    linear_combination (1 / 2 : ℂ) * h
  rw [reflectionHeightQuotient, dslope_of_ne _ hs, slope_def_field, heightDifference_half, sub_zero]
  field_simp [hd, hd']

def completedConstant (y : ℝ) (s : ℂ) : ℂ :=
  completedRiemannZeta₀ (2 * s) * (y : ℂ) ^ s +
    completedRiemannZeta₀ (2 * s - 1) * (y : ℂ) ^ (1 - s) -
    (y : ℂ) ^ s / (2 * s) - (y : ℂ) ^ (1 - s) / (2 * (1 - s)) +
    reflectionHeightQuotient y s

def completedEisensteinFourier (s : ℂ) (y x : ℝ) : ℂ :=
  completedConstant y s + 2 * (Real.sqrt y : ℂ) * ∑' n : ℕ, nonzeroFrequencyPair n s y x

end ImbalancedChen.Part3.CompletedEisensteinReflection20261025a

namespace ImbalancedChen.Part3.ContinuedFourierNonconstantMaass

def root0 (y : ℝ) : ℂ := ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ)

end ImbalancedChen.Part3.ContinuedFourierNonconstantMaass

namespace ImbalancedChen.Part3.CompletedEisensteinCentralHeight
open CompletedEisensteinReflection20261025a ContinuedFourierNonconstantMaass

def centralScalar : ℂ := completedRiemannZeta₀ 1 + completedRiemannZeta₀ 0 - 2

def centralHeight (y : ℝ) : ℂ := centralScalar * root0 y + root0 y * (Real.log y : ℂ)

theorem complex_half_power_eq_root0 (y : ℝ) (hy : 0 < y) : (y : ℂ) ^ (1 / 2 : ℂ) = root0 y := by
  simpa only [root0, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    (Complex.ofReal_cpow hy.le (1 / 2 : ℝ)).symm

theorem reflectionHeightQuotient_half (y : ℝ) (hy : 0 < y) :
    reflectionHeightQuotient y (1 / 2 : ℂ) = root0 y * (Real.log y : ℂ) := by
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have ha := (hasDerivAt_id (1 / 2 : ℂ)).const_cpow (c := (y : ℂ)) (Or.inl hyC)
  have hb := ((hasDerivAt_id (1 / 2 : ℂ)).const_sub 1).const_cpow (c := (y : ℂ)) (Or.inl hyC)
  have hD : HasDerivAt (heightDifference y)
      ((y : ℂ) ^ (1 / 2 : ℂ) * Complex.log (y : ℂ) * 1 -
       (y : ℂ) ^ (1 - 1 / 2 : ℂ) * Complex.log (y : ℂ) * (-1)) (1 / 2 : ℂ) := ha.sub hb
  rw [reflectionHeightQuotient, dslope_same, hD.deriv,
    show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, complex_half_power_eq_root0 y hy,
    ← Complex.ofReal_log hy.le]
  ring

theorem completedConstant_half (y : ℝ) (hy : 0 < y) :
    completedConstant y (1 / 2 : ℂ) = centralHeight y := by
  unfold completedConstant
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, reflectionHeightQuotient_half y hy]
  simp only [complex_half_power_eq_root0 y hy]
  norm_num
  unfold centralHeight centralScalar
  ring

end ImbalancedChen.Part3.CompletedEisensteinCentralHeight

namespace ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a
open CompletedEisensteinReflection20261025a

def completedActualEisenstein (s : ℂ) (z : ℍ) : ℂ :=
  completedEisensteinFourier s z.im z.re

end ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a

namespace ImbalancedChen.Part3.ActualYoungCriticalD20261110
open ActualCharacterCriticalFamily20261110 CompletedActualEisensteinIdentity20261025a

def principalOrdinary (s : ℂ) (z : ℍ) : ℂ :=
  (Real.pi : ℂ) ^ s / Complex.Gamma s * reciprocalL (1 : DirichletCharacter ℂ 1) (2 * s) *
    completedActualEisenstein s z

end ImbalancedChen.Part3.ActualYoungCriticalD20261110

namespace ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110
open CompletedEisensteinReflection20261025a CompletedEisensteinCentralHeight
open ContinuedFourierNonconstantMaass CompletedActualEisensteinIdentity20261025a
open ActualYoungCriticalD20261110 ActualCriticalCuspEvaluation20261110
open ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence

private theorem height_cpow_spatial (s : ℂ) : Continuous (fun z : ℍ => (z.im : ℂ) ^ s) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact ContinuousAt.comp' (f := UpperHalfPlane.im) (x := z)
    (continuousAt_ofReal_cpow_const _ _ (Or.inr z.im_pos.ne')) UpperHalfPlane.continuous_im.continuousAt

private theorem constant_spatial (s : ℂ) : Continuous (fun z : ℍ => completedConstant z.im s) := by
  by_cases h : s = (1 / 2 : ℂ)
  · subst s
    have e : (fun z : ℍ => completedConstant z.im (1 / 2 : ℂ)) = fun z => centralHeight z.im :=
      funext fun z => completedConstant_half _ z.im_pos
    rw [e]
    have hr : Continuous (fun z : ℍ => root0 z.im) := by
      simp only [root0, ← Real.sqrt_eq_rpow]
      exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp UpperHalfPlane.continuous_im)
    have hlog : Continuous (fun z : ℍ => (Real.log z.im : ℂ)) := by
      apply Complex.continuous_ofReal.comp
      apply continuous_iff_continuousAt.mpr
      intro z
      exact ContinuousAt.comp' (f := UpperHalfPlane.im) (x := z)
        (Real.continuousAt_log z.im_pos.ne') UpperHalfPlane.continuous_im.continuousAt
    exact (continuous_const.mul hr).add (hr.mul hlog)
  · have e : (fun z : ℍ => completedConstant z.im s) = fun z =>
        completedRiemannZeta₀ (2 * s) * (z.im : ℂ) ^ s +
        completedRiemannZeta₀ (2 * s - 1) * (z.im : ℂ) ^ (1 - s) -
        (z.im : ℂ) ^ s / (2 * s) - (z.im : ℂ) ^ (1 - s) / (2 * (1 - s)) +
        ((z.im : ℂ) ^ s - (z.im : ℂ) ^ (1 - s)) / (2 * s - 1) := by
      funext z
      rw [completedConstant, reflectionHeightQuotient_eq_div _ _ h, heightDifference]
    rw [e]
    have A := height_cpow_spatial s
    have B := height_cpow_spatial (1 - s)
    exact ((((continuous_const.mul A).add (continuous_const.mul B)).sub (A.div_const _)).sub
      (B.div_const _)).add ((A.sub B).div_const _)

theorem completed_principal_spatial (t : ℝ) : Continuous (completedActualEisenstein (criticalPoint t)) := by
  have hs : (criticalPoint t).re = 1 / 2 := by norm_num [criticalPoint, Complex.mul_re]
  have hroot : Continuous (fun z : ℍ => (Real.sqrt z.im : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp UpperHalfPlane.continuous_im)
  exact (constant_spatial (criticalPoint t)).add
    ((continuous_const.mul hroot).mul (principal_nonzero_spatial _ hs))

theorem principal_spatial (t : ℝ) : Continuous (principalOrdinary (criticalPoint t)) :=
  continuous_const.mul (completed_principal_spatial t)

end ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110
end
