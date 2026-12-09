import ImbalancedChen.Part3ActualNativeRGeometric
import ImbalancedChen.Part3ActualYoungOrdinaryParameter
import Mathlib.Tactic

/-! The actual continuous Fourier rows are measurable in spectral height.
The finite native/channel/dilation continuity proof is recovered from the
historical `Part3OriginalCumulativeContinuousRemoval.lean`; its unrelated
packet/removal consumers are not imported. The sole new final adaptation
divides the existing native coefficient by its nonzero Gamma prefactor.
No spectral large-sieve or measurability hypothesis is introduced. -/
namespace ImbalancedChen.Part3.ActualContinuousCoefficientMeasurable20261209

noncomputable section
open Complex Set Filter Topology Matrix MeasureTheory
open scoped BigOperators UpperHalfPlane MatrixGroups
open ActualContinuousClassFourier20261110 ActualOrdinaryContinuousModes20261110
open ActualYoungCriticalProjection20261110 ActualYoungFormalClass20261110
open ActualYoungDilationInverse20261110 ActualYoungCuspCoefficients20261110
open ActualCuspDenominatorClasses20261110 ActualCriticalCuspEvaluation20261110
open ActualCharacterCompletedFourier20261110 ActualCharacterCriticalFamily20261110
open ActualCharacterOriginalCuspFourier20261110 ActualYoungCriticalCusps20261110
open ActualPrincipalOldformRemoval20261102r
open NormalizedEisensteinPrimeAmplitude20261026b
open ImbalancedChen.Part3ActualRamanujanDirichletSeries
open GeometricCriticalEisenstein20261123

local instance bandNe (N : ℕ) [NeZero N] (f : Div N) : NeZero (band N f.1) :=
  ⟨(Nat.gcd_pos_of_pos_left _
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp f.2).1 (NeZero.pos N))).ne'⟩

private theorem point_cont : Continuous criticalPoint := by
  unfold criticalPoint
  fun_prop

private theorem const_power {α : Type*} [TopologicalSpace α] {s : α → ℂ}
    (hs : Continuous s) (c : ℂ) (hc : c ≠ 0) : Continuous (fun x => c ^ s x) :=
  (show Differentiable ℂ (fun u : ℂ => c ^ u) from
    fun _ => differentiableAt_id.const_cpow (.inl hc)).continuous.comp hs

private theorem reciprocal_cont {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Continuous (fun t => reciprocalL χ (2 * criticalPoint t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have ht : 1 ≤ (2 * criticalPoint t).re := by
    norm_num [criticalPoint, Complex.mul_re]
  have hi : ContinuousAt (fun r : ℝ => (2 : ℂ) * criticalPoint r) t :=
    (continuous_const.mul point_cont).continuousAt
  have ho := (reciprocalL_differentiableAt χ _ ht).continuousAt.comp
    (f := fun r : ℝ => (2 : ℂ) * criticalPoint r) hi
  exact ho

private theorem inverse_gamma_cont :
    Continuous (fun t => (Complex.Gamma (criticalPoint t))⁻¹) := by
  simpa only [one_div, Function.comp_def] using
    (Complex.differentiable_one_div_Gamma.continuous.comp point_cont)

private theorem principal_cont :
    Continuous (fun t => principalFactor (criticalPoint t)) := by
  simp only [principalFactor, div_eq_mul_inv]
  exact ((const_power point_cont _
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).mul inverse_gamma_cont).mul
      (reciprocal_cont _)

private theorem uncompletion_cont {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Continuous (fun t => uncompletionFactor χ (criticalPoint t)) := by
  let hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hden (t : ℝ) : (q : ℂ) ^ criticalPoint t ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl hq)
  unfold uncompletionFactor
  simp only [div_eq_mul_inv]
  exact ((((const_power point_cont _
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).mul
      ((const_power point_cont _ hq).inv₀ hden)).mul continuous_const).mul
        inverse_gamma_cont).mul (reciprocal_cont _)

private theorem principal_amp_cont (n : ℕ) :
    Continuous (fun t => normalizedDivisorAmplitude n (criticalPoint t)) := by
  by_cases hn : n = 0
  · simpa [hn, normalizedDivisorAmplitude, divisorFactor] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  · have hnum : Continuous (fun t : ℝ => (n : ℂ) ^ (criticalPoint t - 1 / 2)) :=
      const_power (point_cont.sub continuous_const) (n : ℂ)
        (Nat.cast_ne_zero.mpr hn)
    unfold normalizedDivisorAmplitude divisorFactor
    apply hnum.mul
    apply continuous_finsetSum
    intro d hd
    exact const_power (continuous_const.sub (continuous_const.mul point_cont)) _
      (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne')

private theorem char_amp_cont {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ) :
    Continuous (fun t => amplitude χ n (criticalPoint t)) := by
  by_cases hn : n = 0
  · simpa [hn, amplitude, weightedDivisor] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  · have hnr : (|(n : ℝ)| : ℝ) ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hn)
    unfold amplitude weightedDivisor
    apply (const_power (point_cont.sub continuous_const) _
      (Complex.ofReal_ne_zero.mpr hnr)).mul
    apply continuous_finsetSum
    intro d hd
    exact continuous_const.mul
      (const_power (continuous_const.sub (continuous_const.mul point_cont)) _
        (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'))

private theorem infR_cont {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (d : ℕ+) (n : ℤ) :
    Continuous (infR χ d n) := by
  unfold infR
  by_cases h : q = 1
  · simp only [if_pos h, principalDilationAmplitude]
    by_cases hd : (d : ℕ) ∣ n.natAbs
    · simp only [if_pos hd]
      exact principal_cont.mul (continuous_const.mul (principal_amp_cont _))
    · simpa only [if_neg hd, mul_zero] using
        (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  · simp only [if_neg h, infinityK]
    by_cases hd : ((d : ℕ) : ℤ) ∣ n
    · simp only [if_pos hd]
      exact ((continuous_const.mul (uncompletion_cont χ)).mul
        (char_amp_cont χ _)).div_const _
    · simpa [hd] using
        (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))

private theorem dilationR_cont {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (N : ℕ) (hN : 0 < N)
    (d : ℕ+) (hle : q ^ 2 * (d : ℕ) ∣ N) (one : Bool) (n : ℤ) :
    Continuous (dilationR χ N hN d hle one n) := by
  cases one
  · exact infR_cont χ d n
  · exact continuous_const.mul (continuous_const.mul (infR_cont χ _ n))

private theorem coefficient_cont {q L : ℕ}
    (χ : DirichletCharacter ℂ q) (hL : 0 < L) (j b : Div L) :
    Continuous (fun t => dilationCoefficient χ (criticalPoint t) j b) := by
  classical
  let A := fun t => kernelMatrix χ (criticalPoint t) L
  have hentry (i k : Div L) : Continuous (fun t => A t i k) := by
    have ht (d : ℕ) : Continuous (fun t => twist χ (criticalPoint t) d) := by
      unfold twist posPower
      exact continuous_const.mul ((point_cont.neg.mul continuous_const).cexp)
    exact (ht _).mul (ht _)
  have hc : Continuous A := continuous_pi (fun i => continuous_pi (hentry i))
  have hu : Continuous (fun t : ℝ =>
      (A t).updateRow b (Pi.single j (1 : ℂ) : Div L → ℂ)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    by_cases h : i = b
    · subst i
      simpa only [Matrix.updateRow_self] using
        (continuous_const : Continuous
          (fun _ : ℝ => (Pi.single j (1 : ℂ) : Div L → ℂ) k))
    · simpa only [Matrix.updateRow_ne h] using hentry i k
  have hlevel : Continuous
      (fun t => levelFactor (q ^ 2 * L) (q * j.1) (criticalPoint t)) :=
    (point_cont.mul continuous_const).cexp
  have hden (t : ℝ) :
      (A t).det * levelFactor (q ^ 2 * L) (q * j.1) (criticalPoint t) ≠ 0 :=
    mul_ne_zero
      (kernel_det_ne_zero χ (by norm_num [criticalPoint, Complex.mul_re]) L hL)
      (Complex.exp_ne_zero _)
  simpa only [dilationCoefficient, Matrix.adjugate_apply, A,
    Pi.div_def, Pi.mul_def] using
    hu.matrix_det.div (hc.matrix_det.mul hlevel) hden

private theorem channelR_cont {N : ℕ} [NeZero N]
    (i : CharacterSlots N) (one : Bool) (n : ℤ) :
    Continuous (channelR i one n) := by
  let : NeZero i.2.conductor := ⟨i.2.conductor_ne_zero⟩
  unfold channelR
  apply continuous_finsetSum
  intro b _
  exact (coefficient_cont _ (originalSlot i).pos _ _).mul
    (dilationR_cont _ N (NeZero.pos N) _ (legal (originalSlot i) b) one n)

private theorem nativeR_cont {N : ℕ} [NeZero N]
    (a : Parameters N) (one : Bool) (n : ℤ) :
    Continuous (nativeR a one n) := by
  unfold nativeR
  apply continuous_finsetSum
  intro ξ _
  exact continuous_const.mul (channelR_cont (⟨a.1, ξ⟩ : CharacterSlots N) one n)

/-- Measurability in spectral height of the same signed, physical
`printedR` used by the original F041 `regularMeasure` and `row`. -/
theorem printedR_measurable {N : ℕ} [NeZero N]
    (a : Parameters N) (one : Bool) (n : ℤ) :
    Measurable (fun t : ℝ => printedR a one n t) := by
  by_cases hn : n = 0
  · subst n
    simp [printedR]
  have hgamma : Continuous (fun t => gammaScale (criticalPoint t)) := by
    simpa only [gammaScale, div_eq_mul_inv, Pi.mul_def] using
      (const_power point_cont (Real.pi : ℂ)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).mul inverse_gamma_cont
  have hne (t : ℝ) : gammaScale (criticalPoint t) ≠ 0 := by
    unfold gammaScale
    exact div_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (.inl
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num [criticalPoint, Complex.mul_re]))
  have heq : (fun t : ℝ => printedR a one n t) =
      fun t => nativeR a one n t / gammaScale (criticalPoint t) := by
    funext t
    apply (eq_div_iff (hne t)).mpr
    calc
      printedR a one n t * gammaScale (criticalPoint t) =
          gammaScale (criticalPoint t) * printedR a one n t := mul_comm _ _
      _ = nativeR a one n t := (nativeR_eq_geometric a one n hn t).symm
  rw [heq]
  exact (nativeR_cont a one n).measurable.div hgamma.measurable

end
end ImbalancedChen.Part3.ActualContinuousCoefficientMeasurable20261209
