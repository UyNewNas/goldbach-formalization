import ImbalancedChen.Part3ActualPrincipalSpatialContinuity

/-! Functional equation of the original level-one completed Eisenstein
Fourier series, with its regularized central constant term. -/
noncomputable section
open Set MeasureTheory Complex
open scoped UpperHalfPlane

namespace ImbalancedChen.Part3.CompletedEisensteinReflection20261025a

open ImbalancedChen.Part3ActualRamanujanDirichletSeries
open ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence
open ComplexOrderKBridgeSourceOnly

private theorem order_even (nu : ℂ) (q : ℝ) :
    complexOrderK (-nu) q = complexOrderK nu q := by
  unfold complexOrderK
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun u => by
    simp only [complexOrderIntegrand, neg_mul, Complex.cosh_neg])

private theorem normalized_divisor_reflection (N : ℕ) (hN : 0 < N) (s : ℂ) :
    (N : ℂ) ^ ((1 - s) - 1 / 2) * divisorFactor N (2 * (1 - s)) =
      (N : ℂ) ^ (s - 1 / 2) * divisorFactor N (2 * s) := by
  unfold divisorFactor
  calc
    _ = (N : ℂ) ^ ((1 - s) - 1 / 2) *
        ∑ d ∈ N.divisors, ((N / d : ℕ) : ℂ) ^ (1 - 2 * (1 - s)) := by
      congr 1
      exact (Nat.sum_div_divisors N
        (fun d : ℕ => (d : ℂ) ^ (1 - 2 * (1 - s)))).symm
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdiv : d ∣ N := Nat.dvd_of_mem_divisors hd
      have hqpos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hN hdiv) hdpos
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
      have hqC : ((N / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
      have hprod : (d : ℂ) * ((N / d : ℕ) : ℂ) = (N : ℂ) := by
        exact_mod_cast Nat.mul_div_cancel' hdiv
      rw [← hprod]
      simp only [Complex.natCast_mul_natCast_cpow,
        Complex.cpow_def_of_ne_zero hdC, Complex.cpow_def_of_ne_zero hqC,
        ← Complex.exp_add]
      congr 1
      ring

private theorem fourierBesselTerm_reflection (n : ℕ) (s : ℂ) (y x : ℝ) :
    fourierBesselTerm n (1 - s) y x = fourierBesselTerm n s y x := by
  unfold fourierBesselTerm
  rw [normalized_divisor_reflection (n + 1) (by omega) s]
  rw [show (1 - s) - 1 / 2 = -(s - 1 / 2) by ring, order_even]

private theorem nonzeroFrequencyPair_reflection (n : ℕ) (s : ℂ) (y x : ℝ) :
    nonzeroFrequencyPair n (1 - s) y x = nonzeroFrequencyPair n s y x := by
  unfold nonzeroFrequencyPair
  rw [fourierBesselTerm_reflection, fourierBesselTerm_reflection]

private theorem nonzeroFrequencyPair_sum_reflection (s : ℂ) (y x : ℝ) :
    (∑' n : ℕ, nonzeroFrequencyPair n (1 - s) y x) =
      ∑' n : ℕ, nonzeroFrequencyPair n s y x :=
  tsum_congr (fun n => nonzeroFrequencyPair_reflection n s y x)

private theorem reflectionHeightQuotient_reflection (y : ℝ) (s : ℂ) :
    reflectionHeightQuotient y (1 - s) = reflectionHeightQuotient y s := by
  by_cases hs : s = 1 / 2
  · subst s
    norm_num
  · have href : 1 - s ≠ (1 / 2 : ℂ) := by
      intro h
      apply hs
      linear_combination -h
    rw [reflectionHeightQuotient_eq_div y (1 - s) href,
      reflectionHeightQuotient_eq_div y s hs]
    have hnum : heightDifference y (1 - s) = -heightDifference y s := by
      unfold heightDifference
      rw [show (1 : ℂ) - (1 - s) = s by ring]
      ring
    rw [hnum, show (2 : ℂ) * (1 - s) - 1 = -(2 * s - 1) by ring,
      neg_div_neg_eq]

private theorem completedConstant_reflection (y : ℝ) (s : ℂ) :
    completedConstant y (1 - s) = completedConstant y s := by
  have hA : completedRiemannZeta₀ (2 * (1 - s)) =
      completedRiemannZeta₀ (2 * s - 1) := by
    calc
      _ = completedRiemannZeta₀ (1 - (2 * s - 1)) := by congr 1; ring
      _ = _ := completedRiemannZeta₀_one_sub (2 * s - 1)
  have hB : completedRiemannZeta₀ (2 * (1 - s) - 1) =
      completedRiemannZeta₀ (2 * s) := by
    calc
      _ = completedRiemannZeta₀ (1 - 2 * s) := by congr 1; ring
      _ = _ := completedRiemannZeta₀_one_sub (2 * s)
  unfold completedConstant
  rw [hA, hB, show (1 : ℂ) - (1 - s) = s by ring,
    reflectionHeightQuotient_reflection]
  ring

theorem completedEisensteinFourier_reflection (s : ℂ) (y : ℝ) (_hy : 0 < y)
    (x : ℝ) (_hs0 : s ≠ 0) (_hs1 : s ≠ 1) :
    completedEisensteinFourier (1 - s) y x = completedEisensteinFourier s y x := by
  unfold completedEisensteinFourier
  rw [completedConstant_reflection, nonzeroFrequencyPair_sum_reflection]

end ImbalancedChen.Part3.CompletedEisensteinReflection20261025a

namespace ImbalancedChen.Part3.PrimeCompletedChannelReflection20261026b

open CompletedEisensteinReflection20261025a CompletedActualEisensteinIdentity20261025a

theorem completedActual_reflection (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (z : UpperHalfPlane) : completedActualEisenstein (1 - s) z = completedActualEisenstein s z :=
  completedEisensteinFourier_reflection s z.im z.im_pos z.re hs0 hs1

end ImbalancedChen.Part3.PrimeCompletedChannelReflection20261026b
end
