import ImbalancedChen.Part3ActualPrincipalSignedDilation
import ImbalancedChen.Part3ActualCharacterOriginalCuspFourier
import Mathlib.NumberTheory.ArithmeticFunction.Zeta

/-! Coprime removal for the actual principal and character dilation
coefficients used by the original continuous packet.  Every coefficient
below is the existing physical coefficient.  The arithmetic functions are
private finite-convolution proofs of its multiplicativity. -/
namespace ImbalancedChen.Part3.ActualContinuousCoprimeRemoval20261208

noncomputable section
open Complex Finset
open scoped BigOperators
open ImbalancedChen.Part3ActualRamanujanDirichletSeries
open NormalizedEisensteinPrimeAmplitude20261026b
open ActualPrincipalOldformRemoval20261102r
open ActualCharacterCompletedFourier20261110
open ActualCharacterCriticalFamily20261110
open ActualCharacterOriginalCuspFourier20261110
open ActualCriticalCuspEvaluation20261110

private def powerArithmetic (w : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (n : ℂ) ^ (1 - w), by simp⟩

private theorem powerArithmetic_mult (w : ℂ) :
    (powerArithmetic w).IsMultiplicative := by
  classical
  constructor
  · simp [powerArithmetic]
  · intro a b _hab
    by_cases ha : a = 0
    · simp [powerArithmetic, ha]
    by_cases hb : b = 0
    · simp [powerArithmetic, hb]
    simp only [powerArithmetic, ArithmeticFunction.coe_mk, if_neg ha, if_neg hb,
      if_neg (mul_ne_zero ha hb), Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

private def divisorArithmetic (w : ℂ) : ArithmeticFunction ℂ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * powerArithmetic w

private theorem divisorArithmetic_apply (n : ℕ) (w : ℂ) :
    divisorArithmetic w n = divisorFactor n w := by
  rw [divisorArithmetic, ArithmeticFunction.coe_zeta_mul_apply]
  unfold divisorFactor
  apply Finset.sum_congr rfl
  intro d hd
  simp only [powerArithmetic, ArithmeticFunction.coe_mk,
    if_neg (Nat.pos_of_mem_divisors hd).ne']

private theorem normalized_mul {a n : ℕ} (han : a.Coprime n) (s : ℂ) :
    normalizedDivisorAmplitude (a * n) s =
      normalizedDivisorAmplitude a s * normalizedDivisorAmplitude n s := by
  have hm : (divisorArithmetic (2 * s)).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast.mul (powerArithmetic_mult (2 * s))
  have hd : divisorFactor (a * n) (2 * s) =
      divisorFactor a (2 * s) * divisorFactor n (2 * s) := by
    simpa only [divisorArithmetic_apply] using hm.map_mul_of_coprime han
  unfold normalizedDivisorAmplitude
  rw [hd, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  ring

/-- The actual principal coefficient retains its zero branch when the
complementary dilation does not divide the original frequency. -/
theorem principal_dilation_removal (e A n : ℕ) (he : 0 < e)
    (hAe : A.Coprime e) (hAn : A.Coprime n) (s : ℂ) :
    principalDilationAmplitude e (A * n) s =
      normalizedDivisorAmplitude A s * principalDilationAmplitude e n s := by
  have hgate : e ∣ A * n ↔ e ∣ n := hAe.symm.dvd_mul_left
  by_cases hen : e ∣ n
  · have heAn : e ∣ A * n := hgate.mpr hen
    have hquot : A * n / e = A * (n / e) := by
      apply Nat.eq_of_mul_eq_mul_left he
      calc
        e * (A * n / e) = A * n := Nat.mul_div_cancel' heAn
        _ = A * (e * (n / e)) := by rw [Nat.mul_div_cancel' hen]
        _ = e * (A * (n / e)) := by ring
    have hcop : A.Coprime (n / e) := hAn.of_dvd_right (Nat.div_dvd_of_dvd hen)
    simp only [principalDilationAmplitude, if_pos heAn, if_pos hen, hquot,
      normalized_mul hcop]
    ring
  · have heAn : ¬ e ∣ A * n := fun h => hen (hgate.mp h)
    simp [principalDilationAmplitude, hen, heAn]

/-- The actual principal multiplier has the exact divisor bound at every
real height, including the central parameter. -/
theorem principal_multiplier_bound (A : ℕ) (t : ℝ) :
    ‖normalizedDivisorAmplitude A (criticalPoint t)‖ ≤ (A.divisors.card : ℝ) := by
  by_cases hA : A = 0
  · simp [hA, normalizedDivisorAmplitude, divisorFactor]
  have hpos : 0 < A := Nat.pos_of_ne_zero hA
  have hpower : ‖(A : ℂ) ^ (criticalPoint t - 1 / 2)‖ = 1 := by
    rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hpos)]
    norm_num [criticalPoint, Complex.mul_re]
  rw [normalizedDivisorAmplitude, norm_mul, hpower, one_mul]
  unfold divisorFactor
  calc
    ‖∑ c ∈ A.divisors, (c : ℂ) ^ (1 - 2 * criticalPoint t)‖ ≤
        ∑ c ∈ A.divisors, ‖(c : ℂ) ^ (1 - 2 * criticalPoint t)‖ := norm_sum_le _ _
    _ = ∑ _c ∈ A.divisors, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hc))]
      norm_num [criticalPoint, Complex.mul_re]
    _ = (A.divisors.card : ℝ) := by simp

private def characterArithmetic {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else χ (n : ZMod q), by simp⟩

private def conjugateArithmetic {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else star (χ (n : ZMod q)), by simp⟩

private theorem characterArithmetic_mult {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (characterArithmetic χ).IsMultiplicative := by
  constructor
  · simp [characterArithmetic]
  · intro a b _hab
    by_cases ha : a = 0
    · simp [characterArithmetic, ha]
    by_cases hb : b = 0
    · simp [characterArithmetic, hb]
    simp only [characterArithmetic, ArithmeticFunction.coe_mk, if_neg ha, if_neg hb,
      if_neg (mul_ne_zero ha hb), Nat.cast_mul, map_mul]

private theorem conjugateArithmetic_mult {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (conjugateArithmetic χ).IsMultiplicative := by
  constructor
  · simp [conjugateArithmetic]
  · intro a b _hab
    by_cases ha : a = 0
    · simp [conjugateArithmetic, ha]
    by_cases hb : b = 0
    · simp [conjugateArithmetic, hb]
    simp only [conjugateArithmetic, ArithmeticFunction.coe_mk, if_neg ha, if_neg hb,
      if_neg (mul_ne_zero ha hb), Nat.cast_mul, map_mul, star_mul]
    ring

private def weightedArithmetic {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    ArithmeticFunction ℂ :=
  (characterArithmetic χ).pmul (powerArithmetic (2 * s)) * conjugateArithmetic χ

private theorem weightedArithmetic_mult {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (weightedArithmetic χ s).IsMultiplicative :=
  ((characterArithmetic_mult χ).pmul (powerArithmetic_mult (2 * s))).mul
    (conjugateArithmetic_mult χ)

private theorem weightedArithmetic_apply {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) (s : ℂ) :
    weightedArithmetic χ s n = weightedDivisor χ (n : ℤ) s := by
  rw [weightedArithmetic, ArithmeticFunction.mul_apply]
  rw [Nat.sum_divisorsAntidiagonal
    (fun a b => ((characterArithmetic χ).pmul (powerArithmetic (2 * s))) a *
      conjugateArithmetic χ b)]
  simp only [weightedDivisor, Int.natAbs_natCast]
  apply Finset.sum_congr rfl
  intro c hc
  have hc0 : c ≠ 0 := (Nat.pos_of_mem_divisors hc).ne'
  have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hc).2
  have hcdiv : c ∣ n := (Nat.mem_divisors.mp hc).1
  have hquot0 : n / c ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hcdiv)
      (Nat.pos_of_ne_zero hc0)).ne'
  change (characterArithmetic χ c * powerArithmetic (2 * s) c) *
      conjugateArithmetic χ (n / c) =
    χ (c : ZMod q) * star (χ (((n : ℤ) / (c : ℤ)) : ZMod q)) *
      (c : ℂ) ^ (1 - 2 * s)
  simp only [characterArithmetic, conjugateArithmetic,
    powerArithmetic, ArithmeticFunction.coe_mk, if_neg hc0, if_neg hquot0,
    ← Int.natCast_ediv, Int.cast_natCast]
  ring

private theorem amplitude_nat_eq {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) (s : ℂ) :
    amplitude χ (n : ℤ) s = (n : ℂ) ^ (s - 1 / 2) * weightedArithmetic χ s n := by
  rw [weightedArithmetic_apply]
  simp only [amplitude, Int.cast_natCast,
    abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n),
    Complex.ofReal_natCast]

private theorem amplitude_nat_mul {q : ℕ} (χ : DirichletCharacter ℂ q)
    {A n : ℕ} (hAn : A.Coprime n) (s : ℂ) :
    amplitude χ ((A * n : ℕ) : ℤ) s =
      amplitude χ (A : ℤ) s * amplitude χ (n : ℤ) s := by
  rw [amplitude_nat_eq χ (A * n) s, amplitude_nat_eq χ A s, amplitude_nat_eq χ n s,
    (weightedArithmetic_mult χ s).map_mul_of_coprime hAn,
    Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  ring

private theorem weightedDivisor_neg_nat {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) (s : ℂ) :
    weightedDivisor χ (-(n : ℤ)) s =
      star (χ (-1 : ZMod q)) * weightedDivisor χ (n : ℤ) s := by
  simp only [weightedDivisor, Int.natAbs_neg, Int.natAbs_natCast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hc).ne'
  have hcn : c ∣ n := (Nat.mem_divisors.mp hc).1
  have hfac : (n : ℤ) = (c : ℤ) * ((n / c : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hcn).symm
  have hdiv : -(n : ℤ) / (c : ℤ) = -((n / c : ℕ) : ℤ) := by
    conv_lhs => rw [hfac, ← mul_neg, Int.mul_ediv_cancel_left _ hc0]
  have hχneg : χ (-((n / c : ℕ) : ZMod q)) =
      χ (-1 : ZMod q) * χ ((n / c : ℕ) : ZMod q) := by
    rw [← neg_one_mul ((n / c : ℕ) : ZMod q), map_mul]
  rw [hdiv]
  simp only [← Int.natCast_ediv, Int.cast_neg, Int.cast_natCast, hχneg, star_mul]
  ring

private theorem amplitude_neg_nat {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) (s : ℂ) :
    amplitude χ (-(n : ℤ)) s =
      star (χ (-1 : ZMod q)) * amplitude χ (n : ℤ) s := by
  unfold amplitude
  rw [weightedDivisor_neg_nat]
  simp only [Int.cast_neg, abs_neg]
  ring

private theorem infinity_nat_removal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (e : ℕ+) (A n : ℕ) (hAe : A.Coprime (e : ℕ)) (hAn : A.Coprime n) (s : ℂ) :
    infinityK χ e ((A * n : ℕ) : ℤ) s =
      amplitude χ (A : ℤ) s * infinityK χ e (n : ℤ) s := by
  have hgate : (e : ℕ) ∣ A * n ↔ (e : ℕ) ∣ n := hAe.symm.dvd_mul_left
  by_cases hen : (e : ℕ) ∣ n
  · have heAn : (e : ℕ) ∣ A * n := hgate.mpr hen
    have hquot : A * n / (e : ℕ) = A * (n / (e : ℕ)) := by
      apply Nat.eq_of_mul_eq_mul_left e.pos
      calc
        (e : ℕ) * (A * n / (e : ℕ)) = A * n := Nat.mul_div_cancel' heAn
        _ = A * ((e : ℕ) * (n / (e : ℕ))) := by rw [Nat.mul_div_cancel' hen]
        _ = (e : ℕ) * (A * (n / (e : ℕ))) := by ring
    have hcop : A.Coprime (n / (e : ℕ)) := hAn.of_dvd_right (Nat.div_dvd_of_dvd hen)
    simp only [infinityK, Int.natCast_dvd_natCast, if_pos heAn, if_pos hen,
      ← Int.natCast_ediv, hquot, amplitude_nat_mul χ hcop]
    ring
  · have heAn : ¬ (e : ℕ) ∣ A * n := fun h => hen (hgate.mp h)
    simp only [infinityK, Int.natCast_dvd_natCast, if_neg heAn, if_neg hen, mul_zero]

private theorem infinity_neg_nat {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (e : ℕ+) (n : ℕ) (s : ℂ) :
    infinityK χ e (-(n : ℤ)) s =
      star (χ (-1 : ZMod q)) * infinityK χ e (n : ℤ) s := by
  simp only [infinityK, dvd_neg, Int.natCast_dvd_natCast]
  by_cases hen : (e : ℕ) ∣ n
  · simp only [if_pos hen]
    have he0 : ((e : ℕ) : ℤ) ≠ 0 := by exact_mod_cast e.ne_zero
    have hfac : (n : ℤ) = ((e : ℕ) : ℤ) * ((n / (e : ℕ) : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hen).symm
    have hdiv : -(n : ℤ) / ((e : ℕ) : ℤ) = -((n / (e : ℕ) : ℕ) : ℤ) := by
      conv_lhs => rw [hfac, ← mul_neg, Int.mul_ediv_cancel_left _ he0]
    rw [hdiv]
    simp only [← Int.natCast_ediv, amplitude_neg_nat]
    ring
  · simp only [if_neg hen, mul_zero]

/-- Signed removal for the actual physical character dilation coefficient.
The same sign and the same complementary dilation occur on both sides. -/
theorem character_infinity_removal {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (e : ℕ+) (A n : ℕ)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (_hA : 0 < A) (_hn : 0 < n)
    (hAe : A.Coprime (e : ℕ)) (hAn : A.Coprime n) (s : ℂ) :
    infinityK χ e (ε * (A : ℤ) * (n : ℤ)) s =
      amplitude χ (A : ℤ) s * infinityK χ e (ε * (n : ℤ)) s := by
  have H : infinityK χ e (ε * ((A * n : ℕ) : ℤ)) s =
      amplitude χ (A : ℤ) s * infinityK χ e (ε * (n : ℤ)) s := by
    rcases hε with rfl | rfl
    · simpa only [one_mul] using infinity_nat_removal χ e A n hAe hAn s
    · simp only [neg_one_mul, infinity_neg_nat]
      rw [infinity_nat_removal χ e A n hAe hAn s]
      ring
  simpa only [Nat.cast_mul, mul_assoc] using H

end
end ImbalancedChen.Part3.ActualContinuousCoprimeRemoval20261208
