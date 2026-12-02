import ImbalancedChen.Part3ActualPrincipalFourierEntire
import ImbalancedChen.Part3ActualPrincipalCriticalIdentity
import ImbalancedChen.Part3PrincipalRealScalarSums
import ImbalancedChen.Part3PrincipalRealLatticeFourier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Signed Fourier coefficient of the actual completed Eisenstein dilation.
The original divisor gate and both signed frequencies are retained. -/

noncomputable section
open Set MeasureTheory Complex
open scoped Topology BigOperators UpperHalfPlane
open ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence
open ImbalancedChen.Part3ActualRamanujanDirichletSeries
open ImbalancedChen.Part3.CompletedEisensteinReflection20261025a
open ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a
open ImbalancedChen.Part3.FiniteLevelEisensteinOldforms20261025a
open ImbalancedChen.Part3.PrimeLevelEisensteinDegeneracy20261025a
open ImbalancedChen.Part3.PrincipalRealPositiveC20261202 (horizontalPoint)
open ImbalancedChen.Part3.NormalizedEisensteinPrimeAmplitude20261026b
open ComplexOrderKBridgeSourceOnly
open ImbalancedChen.Part3.PowerSeedFourierLaplaceFubini
open private integral_fourierPhase from ImbalancedChen.Part3PrincipalRealLatticeFourier

namespace ImbalancedChen.Part3.CompletedEisensteinIntegerMean20261026a

theorem scaledTerm_continuous (n : ℕ) (s : ℂ) (y : ℝ) (k : ℤ) :
    Continuous (fun x : ℝ => fourierBesselTerm n s y ((k : ℝ) * x)) := by
  unfold fourierBesselTerm phase
  fun_prop

theorem scaledTerm_norm (n : ℕ) (s : ℂ) (y : ℝ) (k : ℤ) (x : ℝ) :
    ‖fourierBesselTerm n s y ((k : ℝ) * x)‖ = ‖fourierBesselTerm n s y 0‖ := by
  simp [fourierBesselTerm, phase, Complex.norm_exp, Complex.mul_re]

theorem scaledSum_continuous (s : ℂ) {y : ℝ} (hy : 0 < y) (k : ℤ) :
    Continuous (fun x : ℝ => ∑' n, fourierBesselTerm n s y ((k : ℝ) * x)) :=
  continuous_tsum (fun n => scaledTerm_continuous n s y k)
    (fourierBessel_norm_summable s hy 0) (fun n x => (scaledTerm_norm n s y k x).le)

theorem scaledPairSum_eq (s : ℂ) {y : ℝ} (hy : 0 < y) (k : ℤ) (x : ℝ) :
    (∑' n, nonzeroFrequencyPair n s y ((k : ℝ) * x)) =
      (∑' n, fourierBesselTerm n s y ((k : ℝ) * x)) +
      (∑' n, fourierBesselTerm n s y (((-k : ℤ) : ℝ) * x)) := by
  simp only [nonzeroFrequencyPair, Int.cast_neg, neg_mul]
  exact (fourierBessel_norm_summable s hy _).of_norm.tsum_add
    (fourierBessel_norm_summable s hy _).of_norm

theorem scaledPairSum_continuous (s : ℂ) {y : ℝ} (hy : 0 < y) (k : ℤ) :
    Continuous (fun x : ℝ => ∑' n, nonzeroFrequencyPair n s y ((k : ℝ) * x)) := by
  simp_rw [scaledPairSum_eq s hy k]
  exact (scaledSum_continuous s hy k).add (scaledSum_continuous s hy (-k))

end ImbalancedChen.Part3.CompletedEisensteinIntegerMean20261026a

open ImbalancedChen.Part3.CompletedEisensteinIntegerMean20261026a

namespace ImbalancedChen.Part3.CompletedKWeightedIntegral20261026b

def integerPhase (j : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ) * Complex.I)

theorem integerPhase_continuous (j : ℤ) : Continuous (integerPhase j) := by
  unfold integerPhase
  fun_prop

theorem integerPhase_norm (j : ℤ) (x : ℝ) : ‖integerPhase j x‖ = 1 := by
  simp [integerPhase, Complex.norm_exp, Complex.mul_re]

theorem integerPhase_integral (j : ℤ) :
    (∫ x in (0 : ℝ)..1, integerPhase j x) = if j = 0 then 1 else 0 := by
  have hphase : integerPhase j = fourierPhase (-j) := by
    funext x
    unfold integerPhase fourierPhase
    congr 1
    push_cast
    ring
  simpa only [hphase, neg_eq_zero] using integral_fourierPhase (-j)

theorem weightedTerm_eq (n : ℕ) (s : ℂ) (y : ℝ) (k m : ℤ) (x : ℝ) :
    fourierBesselTerm n s y ((k : ℝ) * x) * integerPhase (-m) x =
      fourierBesselTerm n s y 0 * integerPhase (((n + 1 : ℕ) : ℤ) * k - m) x := by
  have hphase :
      phase (n + 1) ((k : ℝ) * x) * integerPhase (-m) x =
        integerPhase (((n + 1 : ℕ) : ℤ) * k - m) x := by
    unfold phase integerPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hzero : phase (n + 1) 0 = 1 := by simp [phase]
  unfold fourierBesselTerm
  rw [hzero, mul_one, mul_assoc, hphase]

theorem weightedTerm_continuous (n : ℕ) (s : ℂ) (y : ℝ) (k m : ℤ) :
    Continuous (fun x : ℝ =>
      fourierBesselTerm n s y ((k : ℝ) * x) * integerPhase (-m) x) :=
  (scaledTerm_continuous n s y k).mul (integerPhase_continuous (-m))

theorem weightedTerm_norm (n : ℕ) (s : ℂ) (y : ℝ) (k m : ℤ) (x : ℝ) :
    ‖fourierBesselTerm n s y ((k : ℝ) * x) * integerPhase (-m) x‖ =
      ‖fourierBesselTerm n s y 0‖ := by
  rw [norm_mul, integerPhase_norm, mul_one, scaledTerm_norm]

theorem weightedTerm_integral (n : ℕ) (s : ℂ) (y : ℝ) (k m : ℤ) :
    (∫ x in (0 : ℝ)..1,
      fourierBesselTerm n s y ((k : ℝ) * x) * integerPhase (-m) x) =
        if ((n + 1 : ℕ) : ℤ) * k = m then fourierBesselTerm n s y 0 else 0 := by
  simp_rw [weightedTerm_eq]
  rw [intervalIntegral.integral_const_mul, integerPhase_integral]
  simp only [sub_eq_zero, mul_ite, mul_one, mul_zero]

/-- Termwise Fourier integration of the actual infinite K series. -/
theorem weightedSum_integral (s : ℂ) {y : ℝ} (hy : 0 < y) (k m : ℤ) :
    (∫ x in (0 : ℝ)..1,
      (∑' n, fourierBesselTerm n s y ((k : ℝ) * x)) * integerPhase (-m) x) =
        ∑' n : ℕ, if ((n + 1 : ℕ) : ℤ) * k = m then fourierBesselTerm n s y 0 else 0 := by
  let F : ℕ → ℝ → ℂ := fun n x =>
    fourierBesselTerm n s y ((k : ℝ) * x) * integerPhase (-m) x
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    intro n
    exact ((weightedTerm_continuous n s y k m).intervalIntegrable 0 1).1
  have hnorm (n : ℕ) : (∫ x in Ioc (0 : ℝ) 1, ‖F n x‖) =
      ‖fourierBesselTerm n s y 0‖ := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [F, weightedTerm_norm]
    simp
  have hsum : Summable (fun n => ∫ x in Ioc (0 : ℝ) 1, ‖F n x‖) := by
    simpa only [hnorm] using fourierBessel_norm_summable s hy 0
  simp_rw [← tsum_mul_right]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  apply tsum_congr
  intro n
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact weightedTerm_integral n s y k m

end ImbalancedChen.Part3.CompletedKWeightedIntegral20261026b

open ImbalancedChen.Part3.CompletedKWeightedIntegral20261026b

namespace ImbalancedChen.Part3.CompletedIntegerNonzeroFourier20261026b

def selectedK (k : ℕ+) (r : ℕ) (s : ℂ) (y : ℝ) : ℂ :=
  if (k : ℕ) ∣ r then fourierBesselTerm (r / (k : ℕ) - 1) s y 0 else 0

/-- Divisibility is proved from the literal integer frequency equation. -/
theorem selector_positive (k : ℕ+) (r : ℕ) (hr : 0 < r) (s : ℂ) (y : ℝ) :
    (∑' n : ℕ, if ((n + 1 : ℕ) : ℤ) * ((k : ℕ) : ℤ) = (r : ℤ)
      then fourierBesselTerm n s y 0 else 0) = selectedK k r s y := by
  classical
  by_cases hd : (k : ℕ) ∣ r
  · have hq : 0 < r / (k : ℕ) := Nat.div_pos (Nat.le_of_dvd hr hd) k.pos
    have hq1 : 1 ≤ r / (k : ℕ) := hq
    have hmNat : (r / (k : ℕ) - 1 + 1) * (k : ℕ) = r := by
      rw [Nat.sub_add_cancel hq1, Nat.div_mul_cancel hd]
    have hm : (((r / (k : ℕ) - 1 + 1 : ℕ) : ℤ) * ((k : ℕ) : ℤ)) = (r : ℤ) := by
      exact_mod_cast hmNat
    rw [selectedK, if_pos hd, tsum_eq_single (r / (k : ℕ) - 1)]
    · rw [if_pos hm]
    · intro n hn
      apply if_neg
      intro he
      have hk : ((k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast k.ne_zero
      have hh := mul_right_cancel₀ hk (he.trans hm.symm)
      have hhNat : n + 1 = r / (k : ℕ) - 1 + 1 := by exact_mod_cast hh
      exact hn (by omega)
  · rw [selectedK, if_neg hd]
    have hzero (n : ℕ) : ((n + 1 : ℕ) : ℤ) * ((k : ℕ) : ℤ) ≠ (r : ℤ) := by
      intro he
      have heNat : (n + 1) * (k : ℕ) = r := by exact_mod_cast he
      exact hd ⟨n + 1, by simpa [mul_comm] using heNat.symm⟩
    simp only [if_neg (hzero _), tsum_zero]

theorem selector_opposite (k : ℕ+) (r : ℕ) (hr : 0 < r) (s : ℂ) (y : ℝ) :
    (∑' n : ℕ, if ((n + 1 : ℕ) : ℤ) * ((k : ℕ) : ℤ) = -(r : ℤ)
      then fourierBesselTerm n s y 0 else 0) = 0 := by
  have hzero (n : ℕ) : ((n + 1 : ℕ) : ℤ) * ((k : ℕ) : ℤ) ≠ -(r : ℤ) := by
    have hp : 0 < ((n + 1 : ℕ) : ℤ) * ((k : ℕ) : ℤ) :=
      mul_pos (by omega) (by exact_mod_cast k.pos)
    have hrZ : 0 < (r : ℤ) := by exact_mod_cast hr
    omega
  simp only [if_neg (hzero _), tsum_zero]

theorem weightedSum_positive (k : ℕ+) (r : ℕ) (hr : 0 < r)
    (s : ℂ) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1,
      (∑' n, fourierBesselTerm n s y (((k : ℕ) : ℝ) * x)) * integerPhase (-(r : ℤ)) x) =
        selectedK k r s y := by
  simpa using (weightedSum_integral s hy ((k : ℕ) : ℤ) (r : ℤ)).trans
    (selector_positive k r hr s y)

theorem weightedSum_negative (k : ℕ+) (r : ℕ) (hr : 0 < r)
    (s : ℂ) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1,
      (∑' n, fourierBesselTerm n s y ((-((k : ℕ) : ℝ)) * x)) * integerPhase (-(r : ℤ)) x) = 0 := by
  have h := weightedSum_integral s hy (-((k : ℕ) : ℤ)) (r : ℤ)
  simp only [Int.cast_neg, Int.cast_natCast, mul_neg] at h
  rw [h]
  have hh : ∀ n : ℕ, (-(((n + 1 : ℕ) : ℤ) * ((k : ℕ) : ℤ)) = (r : ℤ)) ↔
      (((n + 1 : ℕ) : ℤ) * ((k : ℕ) : ℤ) = -(r : ℤ)) := by intro n; omega
  simp_rw [hh]
  exact selector_opposite k r hr s y

private theorem weightedPairSum_split (k : ℕ+) (s : ℂ) {y : ℝ} (hy : 0 < y) (j : ℤ) :
    (∫ x in (0 : ℝ)..1, (∑' n, nonzeroFrequencyPair n s y (((k : ℕ) : ℝ) * x)) * integerPhase j x) =
      (∫ x in (0 : ℝ)..1, (∑' n, fourierBesselTerm n s y (((k : ℕ) : ℝ) * x)) * integerPhase j x) +
      (∫ x in (0 : ℝ)..1, (∑' n, fourierBesselTerm n s y (-((k : ℕ) : ℝ) * x)) * integerPhase j x) := by
  have hpair (x : ℝ) := scaledPairSum_eq s hy ((k : ℕ) : ℤ) x
  simp only [Int.cast_natCast, Int.cast_neg] at hpair
  have hpos : Continuous (fun x : ℝ => ∑' n, fourierBesselTerm n s y (((k : ℕ) : ℝ) * x)) := by
    simpa only [Int.cast_natCast] using scaledSum_continuous s hy ((k : ℕ) : ℤ)
  have hneg : Continuous (fun x : ℝ => ∑' n, fourierBesselTerm n s y (-((k : ℕ) : ℝ) * x)) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using scaledSum_continuous s hy (-((k : ℕ) : ℤ))
  have hp := integerPhase_continuous j
  simp_rw [hpair, add_mul]
  exact intervalIntegral.integral_add
    (f := fun x => (∑' n, fourierBesselTerm n s y (((k : ℕ) : ℝ) * x)) * integerPhase j x)
    (g := fun x => (∑' n, fourierBesselTerm n s y (-((k : ℕ) : ℝ) * x)) * integerPhase j x)
    ((hpos.mul hp).intervalIntegrable 0 1) ((hneg.mul hp).intervalIntegrable 0 1)

theorem weightedPairSum_positive (k : ℕ+) (r : ℕ) (hr : 0 < r)
    (s : ℂ) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1,
      (∑' n, nonzeroFrequencyPair n s y (((k : ℕ) : ℝ) * x)) * integerPhase (-(r : ℤ)) x) =
        selectedK k r s y := by
  rw [weightedPairSum_split k s hy, weightedSum_positive k r hr s hy,
    weightedSum_negative k r hr s hy, add_zero]

/-- Negative frequency is evaluated directly by the same two selected
series; no real-valuedness or conjugation premise is needed. -/
theorem weightedPairSum_negative (k : ℕ+) (r : ℕ) (hr : 0 < r)
    (s : ℂ) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1,
      (∑' n, nonzeroFrequencyPair n s y (((k : ℕ) : ℝ) * x)) * integerPhase (r : ℤ) x) =
        selectedK k r s y := by
  have h := weightedSum_integral s hy (-((k : ℕ) : ℤ)) (-(r : ℤ))
  simp only [Int.cast_neg, Int.cast_natCast, neg_neg, mul_neg, neg_inj] at h
  have hmatch : (∫ x in (0 : ℝ)..1,
      (∑' n, fourierBesselTerm n s y (-((k : ℕ) : ℝ) * x)) * integerPhase (r : ℤ) x) =
        selectedK k r s y := h.trans (selector_positive k r hr s y)
  have hzero := weightedSum_integral s hy ((k : ℕ) : ℤ) (-(r : ℤ))
  simp only [neg_neg] at hzero
  have hz : (∫ x in (0 : ℝ)..1,
      (∑' n, fourierBesselTerm n s y (((k : ℕ) : ℝ) * x)) * integerPhase (r : ℤ) x) = 0 :=
    hzero.trans (selector_opposite k r hr s y)
  rw [weightedPairSum_split k s hy, hz, hmatch, zero_add]

def integerDilationCoefficient (k : ℕ+) (r : ℕ) (s : ℂ) (y : ℝ) : ℂ :=
  2 * (Real.sqrt (((k : ℕ) : ℝ) * y) : ℂ) * selectedK k r s (((k : ℕ) : ℝ) * y)

/-- Exact regrouping: the selected K argument is 2*pi*r*y, while its
divisor coefficient uses the quotient frequency r/k. -/
theorem integerDilationCoefficient_eq (k : ℕ+) (r : ℕ) (hr : 0 < r)
    (s : ℂ) (y : ℝ) :
    integerDilationCoefficient k r s y =
      if (k : ℕ) ∣ r then
        2 * (Real.sqrt (((k : ℕ) : ℝ) * y) : ℂ) *
          (((r / (k : ℕ) : ℕ) : ℂ) ^ (s - 1 / 2) *
            divisorFactor (r / (k : ℕ)) (2 * s) *
              complexOrderK (s - 1 / 2) (2 * Real.pi * r * y))
      else 0 := by
  by_cases hd : (k : ℕ) ∣ r
  · have hq : 1 ≤ r / (k : ℕ) := Nat.div_pos (Nat.le_of_dvd hr hd) k.pos
    have hm : ((r / (k : ℕ) : ℕ) : ℝ) * ((k : ℕ) : ℝ) = (r : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hd
    have harg : 2 * Real.pi * ((r / (k : ℕ) : ℕ) : ℝ) * (((k : ℕ) : ℝ) * y) =
        2 * Real.pi * r * y := by
      calc
        _ = 2 * Real.pi * (((r / (k : ℕ) : ℕ) : ℝ) * ((k : ℕ) : ℝ)) * y := by ring
        _ = _ := by rw [hm]
    simp only [integerDilationCoefficient, selectedK, if_pos hd,
      fourierBesselTerm, Nat.sub_add_cancel hq, phase, mul_zero,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [harg]
  · simp [integerDilationCoefficient, selectedK, hd]

theorem completedFourier_nonzero_integral (k : ℕ+) (r : ℕ) (hr : 0 < r)
    (s : ℂ) {y : ℝ} (hy : 0 < y) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (∫ x in (0 : ℝ)..1,
      completedEisensteinFourier s y (((k : ℕ) : ℝ) * x) * integerPhase (ε * (r : ℤ)) x) =
        2 * (Real.sqrt y : ℂ) * selectedK k r s y := by
  have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have hc : Continuous (fun x : ℝ => ∑' n, nonzeroFrequencyPair n s y (((k : ℕ) : ℝ) * x)) := by
    simpa only [Int.cast_natCast] using scaledPairSum_continuous s hy ((k : ℕ) : ℤ)
  have hp := integerPhase_continuous (ε * (r : ℤ))
  unfold completedEisensteinFourier
  simp_rw [add_mul, mul_assoc (2 * (Real.sqrt y : ℂ))]
  rw [intervalIntegral.integral_add
    (f := fun x => completedConstant y s * integerPhase (ε * (r : ℤ)) x)
    (g := fun x => 2 * (Real.sqrt y : ℂ) *
      ((∑' n, nonzeroFrequencyPair n s y (((k : ℕ) : ℝ) * x)) * integerPhase (ε * (r : ℤ)) x))
    ((continuous_const.mul hp).intervalIntegrable 0 1)
    ((continuous_const.mul (hc.mul hp)).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rcases hε with rfl | rfl
  · simp only [one_mul]
    rw [integerPhase_integral, if_neg hrZ, mul_zero, zero_add,
      weightedPairSum_negative k r hr s hy]
  · simp only [neg_one_mul]
    rw [integerPhase_integral, if_neg (neg_ne_zero.mpr hrZ), mul_zero, zero_add,
      weightedPairSum_positive k r hr s hy]

/-- The genuine full-level continued family at the actual integer dilation.
All s are retained; in particular there is no central completion division. -/
theorem completed_integer_nonzero_integral (k : ℕ+) (r : ℕ) (hr : 0 < r)
    (s : ℂ) (y : ℝ) (hy : 0 < y) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (∫ x in (0 : ℝ)..1,
      completedActualEisenstein s (pnatDilate k (horizontalPoint y hy x)) *
        integerPhase (ε * (r : ℤ)) x) = integerDilationCoefficient k r s y := by
  have hky : 0 < ((k : ℕ) : ℝ) * y := mul_pos (by exact_mod_cast k.pos) hy
  simpa [completedActualEisenstein, pnatDilate, dilate, horizontalPoint,
    Complex.mul_re, Complex.mul_im, integerDilationCoefficient] using
      completedFourier_nonzero_integral k r hr s hky ε hε

end ImbalancedChen.Part3.CompletedIntegerNonzeroFourier20261026b

open ImbalancedChen.Part3.CompletedIntegerNonzeroFourier20261026b

namespace ImbalancedChen.Part3.ActualPrincipalOldformRemoval20261102r

def principalDilationAmplitude (k r : ℕ) (s : ℂ) : ℂ :=
  if k ∣ r then
    (Real.sqrt ((k : ℕ) : ℝ) : ℂ) * normalizedDivisorAmplitude (r / k) s
  else 0

/-- Genuine Fourier integral of the continued full-level oldform.
Both choices of the signed integer frequency are explicit. -/
theorem completed_integer_fourier_eq_principalAmplitude
    (k : ℕ+) (r : ℕ) (hr : 0 < r) (s : ℂ)
    (y : ℝ) (hy : 0 < y) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (∫ x in (0 : ℝ)..1,
      completedActualEisenstein s (pnatDilate k (horizontalPoint y hy x)) *
        integerPhase (ε * (r : ℤ)) x) =
      2 * (Real.sqrt y : ℂ) * principalDilationAmplitude k r s *
        complexOrderK (s - 1 / 2) (2 * Real.pi * r * y) := by
  rw [completed_integer_nonzero_integral k r hr s y hy ε hε]
  rw [integerDilationCoefficient_eq k r hr s y]
  by_cases hd : (k : ℕ) ∣ r
  · simp only [principalDilationAmplitude, if_pos hd, normalizedDivisorAmplitude]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((k : ℕ) : ℝ)) y, Complex.ofReal_mul]
    ring
  · simp [principalDilationAmplitude, hd]

end ImbalancedChen.Part3.ActualPrincipalOldformRemoval20261102r
