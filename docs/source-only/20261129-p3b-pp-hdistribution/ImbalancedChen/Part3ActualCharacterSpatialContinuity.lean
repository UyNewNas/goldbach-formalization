import ImbalancedChen.Part3ActualOppositeContinuousWeight
import ImbalancedChen.Part3ComplexOrderKPositiveFloor
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Local normal convergence of the actual signed Young Fourier series
on the critical line, and spatial continuity of its literal normalization. -/
noncomputable section
open Set Filter MeasureTheory Complex
open scoped UpperHalfPlane Topology

namespace ComplexOrderKBridgeSourceOnly

open RealOrderKExceptionalSourceOnly
open ImbalancedChen.Part3.ComplexOrderKEntire20261025a

theorem complexOrderK_continuousAt_positive (ν : ℂ) {q : ℝ} (hq : 0 < q) :
    ContinuousAt (complexOrderK ν) q := by
  let δ := q / 2
  have hδ : 0 < δ := half_pos hq
  let C := Real.exp (2 * (|ν.re| + 1) ^ 2 / δ)
  have h_exp : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi (0 : ℝ)) := by
    simpa only [neg_one_mul] using (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0)
  unfold ContinuousAt complexOrderK
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun u => C * Real.exp (-u))
  · apply Eventually.of_forall
    intro q'
    have h : Continuous (complexOrderIntegrand ν q') := by
      unfold complexOrderIntegrand
      fun_prop
    exact h.aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (half_lt_self hq)] with q' hq'
    exact (ae_restrict_mem measurableSet_Ioi).mono (fun u hu =>
      (complexOrderIntegrand_norm_le_real ν q' u).trans
        (real_cosh_strip_envelope hδ (le_of_lt hq') le_rfl (le_of_lt hu)))
  · exact h_exp.const_mul C
  · apply ae_of_all
    intro u
    have h : Continuous (fun q' => complexOrderIntegrand ν q' u) := by
      unfold complexOrderIntegrand
      fun_prop
    exact h.continuousAt

end ComplexOrderKBridgeSourceOnly

namespace ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110
open ComplexOrderKBridgeSourceOnly

def weightedDivisor {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ) (s : ℂ) : ℂ :=
  ∑ c ∈ n.natAbs.divisors,
    χ (c : ZMod q) * star (χ ((n / (c : ℤ) : ℤ) : ZMod q)) * (c : ℂ) ^ (1 - 2 * s)

def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ) (s : ℂ) : ℂ :=
  ((|(n : ℝ)| : ℝ) : ℂ) ^ (s - 1 / 2) * weightedDivisor χ n s

def continuedCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ) (y : ℝ) (s : ℂ) : ℂ :=
  if n = 0 then 0 else 2 * (Real.sqrt y : ℂ) * amplitude χ n s *
    complexOrderK (s - 1 / 2) (2 * Real.pi * |(n : ℝ)| * y)

end ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110

namespace ImbalancedChen.Part3.ActualCharacterOriginalCuspFourier20261110
open ActualCharacterCompletedFourier20261110

theorem realized_amplitude_critical_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℤ) (t : ℝ) :
    ‖amplitude χ n (1 / 2 + (t : ℂ) * I)‖ ≤ n.natAbs.divisors.card := by
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  have hs₁ : (s - 1 / 2).re = 0 := by norm_num [s, Complex.mul_re]
  have hs₂ : (1 - 2 * s).re = 0 := by norm_num [s, Complex.mul_re]
  by_cases hn : n = 0
  · simp [amplitude, weightedDivisor, hn]
  have hn' : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  change ‖amplitude χ n s‖ ≤ _
  rw [amplitude, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hn', hs₁, Real.rpow_zero, one_mul]
  unfold weightedDivisor
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _c ∈ n.natAbs.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro c hc
      have hp : 0 < (c : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hc
      rw [norm_mul, norm_mul, norm_star, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hp, hs₂, Real.rpow_zero, mul_one]
      exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) (χ.norm_le_one _)
    _ = _ := by simp

end ImbalancedChen.Part3.ActualCharacterOriginalCuspFourier20261110

namespace ImbalancedChen.Part3.ActualCharacterPoissonRows20261110

def gauss {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  gaussSum χ ZMod.stdAddChar

end ImbalancedChen.Part3.ActualCharacterPoissonRows20261110

namespace ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110
open ActualCharacterCompletedFourier20261110 ActualCharacterPoissonRows20261110

def completedFamily {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (z : ℍ) : ℂ :=
  ∑' n : ℤ, continuedCoefficient χ n z.im s * fourier n (z.re : UnitAddCircle)

def reciprocalL {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q) (u : ℂ) : ℂ :=
  if η = 1 then (u - 1) / DirichletCharacter.LFunctionTrivChar₁ q u else (η.LFunction u)⁻¹

def uncompletionFactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ s / (q : ℂ) ^ s * gauss χ / Complex.Gamma s * reciprocalL (χ ^ 2) (2 * s)

def primitiveFamily {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (z : ℍ) : ℂ :=
  uncompletionFactor χ s * completedFamily χ s z

end ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110

namespace ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110

open ActualCharacterCompletedFourier20261110 ActualCharacterCriticalFamily20261110
open ActualCharacterOriginalCuspFourier20261110 ActualCriticalCuspEvaluation20261110
open ComplexOrderKBridgeSourceOnly

private theorem kernel_cont (ν : ℂ) {c : ℝ} (hc : 0 < c) :
    Continuous (fun z : ℍ => complexOrderK ν (c * z.im)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have harg : Continuous (fun w : ℍ => c * w.im) := continuous_const.mul UpperHalfPlane.continuous_im
  exact ContinuousAt.comp' (f := fun w : ℍ => c * w.im) (x := z)
    (complexOrderK_continuousAt_positive ν (mul_pos hc z.im_pos)) harg.continuousAt

private theorem signed_term_cont {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℤ) :
    Continuous (fun z : ℍ => continuedCoefficient χ n z.im s * fourier n (z.re : UnitAddCircle)) := by
  by_cases hn : n = 0
  · simpa only [continuedCoefficient, if_pos hn, zero_mul] using
      (continuous_const : Continuous (fun _ : ℍ => (0 : ℂ)))
  · have hp : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    have hk := kernel_cont (s - 1 / 2) (show 0 < 2 * Real.pi * |(n : ℝ)| by positivity)
    simp only [continuedCoefficient, if_neg hn]
    exact (((continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp UpperHalfPlane.continuous_im))).mul continuous_const).mul hk).mul
      ((map_continuous (fourier n)).comp (show Continuous (fun z : ℍ => (z.re : UnitAddCircle)) by fun_prop))

private def bandBound (a b : ℝ) (n : ℤ) : ℝ :=
  (2 * Real.sqrt b * Real.exp (2 / ((2 * Real.pi * a) / 2))) *
    ((n.natAbs : ℝ) * Real.exp (-(Real.pi * a) * (n.natAbs : ℝ)))

private theorem band_summable {a : ℝ} (ha : 0 < a) (b : ℝ) : Summable (bandBound a b) := by
  have hp : Summable (fun k : ℕ => bandBound a b (k : ℤ)) := by
    simpa only [bandBound, Int.natAbs_natCast, pow_one] using
      (Real.summable_pow_mul_exp_neg_nat_mul 1 (mul_pos Real.pi_pos ha)).mul_left
        (2 * Real.sqrt b * Real.exp (2 / ((2 * Real.pi * a) / 2)))
  apply Summable.of_nat_of_neg_add_one hp
  have e (n : ℕ) : bandBound a b (-((n : ℤ) + 1)) = bandBound a b ((n + 1 : ℕ) : ℤ) := by
    rw [Int.natCast_succ]
    simp only [bandBound, Int.natAbs_neg]
  exact ((summable_nat_add_iff 1).mpr hp).congr (fun n => (e n).symm)

private theorem signed_term_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℤ)
    {a b : ℝ} (ha : 0 < a) (z : ℍ) (hz : z.im ∈ Icc a b) :
    ‖continuedCoefficient χ n z.im (criticalPoint t) * fourier n (z.re : UnitAddCircle)‖ ≤ bandBound a b n := by
  by_cases hn : n = 0
  · simp [continuedCoefficient, bandBound, hn]
  have hN : 1 ≤ (n.natAbs : ℝ) := by exact_mod_cast (Int.natAbs_pos.mpr hn)
  have hAbs : (n.natAbs : ℝ) = |(n : ℝ)| := by simp
  have hA : ‖amplitude χ n (criticalPoint t)‖ ≤ (n.natAbs : ℝ) := by
    have H := (realized_amplitude_critical_bound χ n t).trans
      (show (n.natAbs.divisors.card : ℝ) ≤ n.natAbs by exact_mod_cast Nat.card_divisors_le_self n.natAbs)
    simpa only [criticalPoint, mul_comm I] using H
  have harg : 2 * Real.pi * a ≤ 2 * Real.pi * (n.natAbs : ℝ) * z.im := by
    have HI := hz.1.trans (le_mul_of_one_le_left z.im_pos.le hN)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left HI (show 0 ≤ 2 * Real.pi by positivity)
  have hK := norm_complexOrderK_le_exp_neg_half (criticalPoint t - 1 / 2)
    (show 0 < 2 * Real.pi * a by positivity) harg
  have hKR : (criticalPoint t - 1 / 2).re = 0 := by norm_num [criticalPoint, Complex.mul_re]
  rw [hKR, abs_zero, zero_add, one_pow, mul_one] at hK
  have hE : Real.exp (-(2 * Real.pi * (n.natAbs : ℝ) * z.im) / 2) ≤
      Real.exp (-(Real.pi * a) * (n.natAbs : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hz.1 (show 0 ≤ Real.pi * (n.natAbs : ℝ) by positivity)]
  have hK' := hK.trans (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le)
  simp only [continuedCoefficient, if_neg hn, ← hAbs, norm_mul, fourier_apply, Circle.norm_coe, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsize := mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz.2) (by norm_num : (0 : ℝ) ≤ 2))
    hA (norm_nonneg _) (by positivity)
  calc
    _ ≤ (2 * Real.sqrt b * (n.natAbs : ℝ)) *
        (Real.exp (2 / ((2 * Real.pi * a) / 2)) * Real.exp (-(Real.pi * a) * (n.natAbs : ℝ))) :=
      mul_le_mul hsize hK' (norm_nonneg _) (by positivity)
    _ = _ := by unfold bandBound; ring

theorem completed_character_spatial {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Continuous (completedFamily χ (criticalPoint t)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let a := z.im / 2
  let b := z.im + 1
  have ha : 0 < a := half_pos z.im_pos
  have haz : a < z.im := half_lt_self z.im_pos
  have hzb : z.im < b := lt_add_one _
  have hloc : ContinuousOn (completedFamily χ (criticalPoint t)) (UpperHalfPlane.im ⁻¹' Icc a b) :=
    continuousOn_tsum (fun n => (signed_term_cont χ (criticalPoint t) n).continuousOn)
      (band_summable ha b) (fun n w hw => signed_term_bound χ t n ha w hw)
  exact hloc.continuousAt (UpperHalfPlane.continuous_im.continuousAt (Icc_mem_nhds haz hzb))

theorem primitive_character_spatial {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Continuous (primitiveFamily χ (criticalPoint t)) :=
  continuous_const.mul (completed_character_spatial χ t)

end ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110
end
