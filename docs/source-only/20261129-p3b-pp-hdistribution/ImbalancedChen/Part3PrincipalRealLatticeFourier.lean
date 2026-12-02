import ImbalancedChen.Part3PrincipalRealPositiveC
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The actual signed Eisenstein lattice on a horizontal circle and
Fourier interchange with its positive first-coordinate row series. -/

namespace ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202

noncomputable section

open Set MeasureTheory Filter Matrix
open scoped UpperHalfPlane Topology
open RealEisensteinSeedConvergence PrincipalRealPositiveC20261202
open PowerSeedPeriodization PowerSeedFourierLaplaceFubini

def realLatticeHorizontal (s y : ℝ) (hy : 0 < y) (x : ℝ) : ℝ :=
  ∑' v : Fin 2 → ℤ, seed s (horizontalPoint y hy x) v

private theorem row_nonneg (s : ℝ) (z : ℍ) (c : ℤ) : 0 ≤ integerCRow s z c :=
  tsum_nonneg fun _ => by unfold seed; positivity

private theorem row_summable (s : ℝ) (hs : 1 < s) (z : ℍ) (c : ℤ) :
    Summable (fun d : ℤ => seed s z ![c, d]) := by
  apply (seed_summable s hs z).comp_injective
  intro d k h
  exact congrFun h 1

theorem integerCRow_zero_real (s : ℝ) (hs : 1 < s) (z : ℍ) :
    integerCRow s z 0 =
      2 * z.im ^ s * ∑' d : ℕ+, ((d : ℕ) : ℝ) ^ (-(2 * s)) := by
  have he : -(2 * s) ≠ 0 := by linarith only [hs]
  have hd (d : ℤ) : seed s z ![0, d] = z.im ^ s * |(d : ℝ)| ^ (-(2 * s)) := by
    simp [seed, Complex.norm_intCast]
  have hEven : (fun d : ℤ => seed s z ![(0 : ℤ), d]).Even := by
    intro d
    change seed s z ![0, -d] = seed s z ![0, d]
    rw [hd, hd, Int.cast_neg, abs_neg]
  unfold integerCRow
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hEven (row_summable s hs z 0)]
  have hAbs (d : ℕ+) : |((d : ℕ) : ℝ)| = ((d : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  simp only [hd, Int.cast_zero, abs_zero, Real.zero_rpow he, mul_zero, zero_add, nsmul_eq_mul,
    Nat.cast_ofNat, Int.cast_natCast, hAbs]
  rw [tsum_mul_left, mul_assoc]

private def seedMajorant (s A y : ℝ) (hy : 0 < y) (v : Fin 2 → ℤ) : ℝ :=
  (y ^ s * EisensteinSeries.r ⟨⟨A, y⟩, hy⟩ ^ (-(2 * s))) * ‖v‖ ^ (-(2 * s))

private theorem seedMajorant_summable (s : ℝ) (hs : 1 < s) (A y : ℝ) (hy : 0 < y) :
    Summable (seedMajorant s A y hy) :=
  (EisensteinSeries.summable_one_div_norm_rpow (by linarith only [hs] : 2 < 2 * s)).mul_left _

private def positiveRowMajorant (s A y : ℝ) (hy : 0 < y) (c : ℕ+) : ℝ :=
  ∑' d : ℤ, seedMajorant s A y hy ![(c : ℤ), d]

private theorem positiveRowMajorant_summable (s : ℝ) (hs : 1 < s) (A y : ℝ) (hy : 0 < y) :
    Summable (positiveRowMajorant s A y hy) := by
  let e := (finTwoArrowEquiv ℤ).symm
  have hm : Summable (fun p : ℤ × ℤ => seedMajorant s A y hy ![p.1, p.2]) :=
    e.summable_iff.mpr (seedMajorant_summable s hs A y hy)
  apply hm.prod.comp_injective
  intro c d h
  apply Subtype.ext
  change ((c : ℕ) : ℤ) = ((d : ℕ) : ℤ) at h
  exact Int.ofNat.inj h

private theorem bound_positiveRow (s : ℝ) (hs : 1 < s) (A y : ℝ) (hy : 0 < y)
    (c : ℕ+) {x : ℝ} (hx : |x| ≤ A) :
    integerCRow s (horizontalPoint y hy x) (c : ℤ) ≤ positiveRowMajorant s A y hy c := by
  have hmajor : Summable (fun d : ℤ => seedMajorant s A y hy ![(c : ℤ), d]) := by
    apply (seedMajorant_summable s hs A y hy).comp_injective
    intro d k h
    exact congrFun h 1
  exact (row_summable s hs (horizontalPoint y hy x) (c : ℤ)).tsum_le_tsum
    (fun d => seed_bound_on_boundedStrip s hs A y y hy ![(c : ℤ), d]
      (horizontalPoint y hy x) ⟨hx, le_rfl⟩ le_rfl) hmajor

private theorem positiveRow_continuous (s : ℝ) (hs : 1 < s) (y : ℝ) (hy : 0 < y) (c : ℕ+) :
    Continuous (fun x => integerCRow s (horizontalPoint y hy x) (c : ℤ)) := by
  let _ : NeZero (c : ℕ) := ⟨c.ne_zero⟩
  have he : (fun x => integerCRow s (horizontalPoint y hy x) (c : ℤ)) =
      fun x => ((c : ℕ) : ℝ) ^ (-(2 * s)) *
        ∑ u : ZMod (c : ℕ), periodizedPowerSeed s y (x + (u.val : ℝ) / ((c : ℕ) : ℝ)) :=
    funext fun x => positiveCRow_periodized (c : ℕ) s hs y hy x
  rw [he]
  apply continuous_const.mul
  exact continuous_finsetSum _ fun _ _ =>
    (periodizedPowerSeed_continuous (by linarith only [hs]) hy).comp (continuous_id.add_const _)

theorem realLatticeHorizontal_continuous (s : ℝ) (hs : 1 < s) (y : ℝ) (hy : 0 < y) :
    Continuous (realLatticeHorizontal s y hy) := by
  have he : realLatticeHorizontal s y hy = fun x =>
      2 * y ^ s * (∑' d : ℕ+, ((d : ℕ) : ℝ) ^ (-(2 * s))) +
        2 * ∑' c : ℕ+, integerCRow s (horizontalPoint y hy x) (c : ℤ) := by
    funext x
    unfold realLatticeHorizontal
    rw [signed_real_lattice_tsum s hs, integerCRow_zero_real s hs]
    rfl
  rw [he]
  apply continuous_const.add
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro x
  let A := |x| + 1
  have hloc : ContinuousOn (fun u => ∑' c : ℕ+, integerCRow s (horizontalPoint y hy u) (c : ℤ))
      (Icc (-A) A) := by
    apply continuousOn_tsum (fun c => (positiveRow_continuous s hs y hy c).continuousOn)
      (positiveRowMajorant_summable s hs A y hy)
    intro c u hu
    rw [Real.norm_of_nonneg (row_nonneg s _ _)]
    exact bound_positiveRow s hs A y hy c (abs_le.mpr hu)
  refine hloc.continuousAt (Icc_mem_nhds ?_ ?_)
  · dsimp [A]
    linarith [neg_abs_le x]
  · dsimp [A]
    linarith [le_abs_self x]

theorem realLatticeHorizontal_periodic (s : ℝ) (hs : 1 < s) (y : ℝ) (hy : 0 < y) :
    Function.Periodic (realLatticeHorizontal s y hy) 1 := by
  intro x
  unfold realLatticeHorizontal
  rw [signed_real_lattice_tsum s hs, signed_real_lattice_tsum s hs,
    integerCRow_zero_real s hs, integerCRow_zero_real s hs]
  have hp (c : ℕ+) :
      integerCRow s (horizontalPoint y hy (x + 1)) (c : ℤ) =
        integerCRow s (horizontalPoint y hy x) (c : ℤ) := by
    let _ : NeZero (c : ℕ) := ⟨c.ne_zero⟩
    rw [positiveCRow_periodized (c : ℕ) s hs, positiveCRow_periodized (c : ℕ) s hs]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [show x + 1 + (u.val : ℝ) / ((c : ℕ) : ℝ) =
      (x + (u.val : ℝ) / ((c : ℕ) : ℝ)) + 1 by ring, periodizedPowerSeed_periodic s y]
  simp_rw [hp]
  rfl

def realLatticeTraceCircle (s : ℝ) (hs : 1 < s) (y : ℝ) (hy : 0 < y) :
    C(UnitAddCircle, ℂ) where
  toFun u := ((realLatticeHorizontal_periodic s hs y hy).lift u : ℂ)
  continuous_toFun := by
    unfold Function.Periodic.lift
    exact Complex.continuous_ofReal.comp
      ((realLatticeHorizontal_continuous s hs y hy).quotient_liftOn' _)

@[simp] theorem realLatticeTraceCircle_coe (s : ℝ) (hs : 1 < s) (y : ℝ) (hy : 0 < y) (x : ℝ) :
    realLatticeTraceCircle s hs y hy (x : UnitAddCircle) = (realLatticeHorizontal s y hy x : ℂ) := rfl

def realLatticeScalarFourier (s y : ℝ) (hy : 0 < y) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, fourierPhase n x * (realLatticeHorizontal s y hy x : ℂ)

theorem realLatticeTraceCircle_fourierCoeff (s : ℝ) (hs : 1 < s) (y : ℝ) (hy : 0 < y)
    (n : ℤ) :
    fourierCoeff (realLatticeTraceCircle s hs y hy) n =
      realLatticeScalarFourier s y hy n := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0]
  simp only [div_one, one_smul, zero_add, smul_eq_mul, native_fourier_phase,
    realLatticeTraceCircle_coe, realLatticeScalarFourier]

private def positiveRowTerm (s y : ℝ) (hy : 0 < y) (n : ℤ) (c : ℕ+) (x : ℝ) : ℂ :=
  fourierPhase n x * (integerCRow s (horizontalPoint y hy x) (c : ℤ) : ℂ)

private theorem positiveRowTerm_integrable (s : ℝ) (hs : 1 < s) (y : ℝ) (hy : 0 < y)
    (n : ℤ) (c : ℕ+) :
    IntegrableOn (positiveRowTerm s y hy n c) (Ioc (0 : ℝ) 1) := by
  have hp : Continuous (fourierPhase n) := by unfold fourierPhase; fun_prop
  exact ((hp.mul (Complex.continuous_ofReal.comp (positiveRow_continuous s hs y hy c))).intervalIntegrable 0 1).1

theorem positiveRowIntegral_norm_summable (s : ℝ) (hs : 1 < s) (y : ℝ) (hy : 0 < y) (n : ℤ) :
    Summable (fun c : ℕ+ => ∫ x in Ioc (0 : ℝ) 1,
      ‖fourierPhase n x * (integerCRow s (horizontalPoint y hy x) (c : ℤ) : ℂ)‖) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hμ : μ.real univ = 1 := by simp [μ, measureReal_def]
  apply (positiveRowMajorant_summable s hs 1 y hy).of_nonneg_of_le
    (fun c => integral_nonneg (fun x => norm_nonneg _))
  intro c
  have hbound : ∀ᵐ x ∂μ, ‖positiveRowTerm s y hy n c x‖ ≤ positiveRowMajorant s 1 y hy c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [positiveRowTerm, norm_mul, fourierPhase_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (row_nonneg s _ _)]
    exact bound_positiveRow s hs 1 y hy c (by rw [abs_of_pos hx.1]; exact hx.2)
  have h := integral_mono_ae (positiveRowTerm_integrable s hs y hy n c).norm
    (integrable_const (positiveRowMajorant s 1 y hy c)) hbound
  rw [integral_const] at h
  change (∫ x, ‖positiveRowTerm s y hy n c x‖ ∂μ) ≤ μ.real univ • _ at h
  simpa only [hμ, one_smul, positiveRowTerm] using h

theorem positiveRows_intervalIntegral_tsum (s : ℝ) (hs : 1 < s) (y : ℝ) (hy : 0 < y) (n : ℤ) :
    (∫ x in (0 : ℝ)..1,
      fourierPhase n x * (↑(∑' c : ℕ+, integerCRow s (horizontalPoint y hy x) (c : ℤ)) : ℂ)) =
      ∑' c : ℕ+, positiveCScalarFourier (c : ℕ) s y hy n := by
  have hsummable := positiveRowIntegral_norm_summable s hs y hy n
  have hswap := integral_tsum_of_summable_integral_norm
    (positiveRowTerm_integrable s hs y hy n) hsummable
  simp_rw [positiveCScalarFourier, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp_rw [Complex.ofReal_tsum, ← tsum_mul_left]
  exact hswap.symm

private theorem integral_fourierPhase (n : ℤ) :
    (∫ x in (0 : ℝ)..1, fourierPhase n x) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [fourierPhase]
  · have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hc : -(2 * (Real.pi : ℂ) * (n : ℂ)) * Complex.I ≠ 0 := by
      exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero
        (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) hnc)) Complex.I_ne_zero
    have hperiod : fourierPhase n 1 = 1 := by
      have h := fourierPhase_add_int n 1 0
      simpa [fourierPhase] using h
    simp only [if_neg hn]
    unfold fourierPhase at hperiod ⊢
    rw [integral_exp_mul_complex hc]
    simpa using congrArg
      (fun v : ℂ => (v - 1) / (-(2 * (Real.pi : ℂ) * (n : ℂ)) * Complex.I)) hperiod

theorem realLatticeScalarFourier_eq_rows (s : ℝ) (hs : 1 < s) (y : ℝ) (hy : 0 < y) (n : ℤ) :
    realLatticeScalarFourier s y hy n =
      (if n = 0 then (integerCRow s (horizontalPoint y hy 0) 0 : ℂ) else 0) +
        2 * ∑' c : ℕ+, positiveCScalarFourier (c : ℕ) s y hy n := by
  let A : ℂ := (integerCRow s (horizontalPoint y hy 0) 0 : ℂ)
  have hpoint (x : ℝ) :
      fourierPhase n x * (realLatticeHorizontal s y hy x : ℂ) =
      fourierPhase n x * A +
        2 * (fourierPhase n x *
          (↑(∑' c : ℕ+, integerCRow s (horizontalPoint y hy x) (c : ℤ)) : ℂ)) := by
    unfold realLatticeHorizontal A
    rw [signed_real_lattice_tsum s hs, integerCRow_zero_real s hs,
      integerCRow_zero_real s hs]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [show (horizontalPoint y hy x).im = y from rfl,
      show (horizontalPoint y hy 0).im = y from rfl]
    ring
  have hphase : Continuous (fourierPhase n) := by unfold fourierPhase; fun_prop
  have hf₁ : IntervalIntegrable (fun x => fourierPhase n x * A) volume 0 1 :=
    (hphase.mul continuous_const).intervalIntegrable 0 1
  have hsum : Continuous (fun x => ∑' c : ℕ+, integerCRow s (horizontalPoint y hy x) (c : ℤ)) := by
    have he (x : ℝ) :
        (∑' c : ℕ+, integerCRow s (horizontalPoint y hy x) (c : ℤ)) =
          (realLatticeHorizontal s y hy x - integerCRow s (horizontalPoint y hy 0) 0) / 2 := by
      unfold realLatticeHorizontal
      rw [signed_real_lattice_tsum s hs, integerCRow_zero_real s hs, integerCRow_zero_real s hs]
      rw [show (horizontalPoint y hy x).im = y from rfl,
        show (horizontalPoint y hy 0).im = y from rfl]
      ring
    simp_rw [he]
    exact ((realLatticeHorizontal_continuous s hs y hy).sub continuous_const).div_const 2
  have hf₂ : IntervalIntegrable (fun x =>
      2 * (fourierPhase n x *
        (↑(∑' c : ℕ+, integerCRow s (horizontalPoint y hy x) (c : ℤ)) : ℂ))) volume 0 1 :=
    (continuous_const.mul (hphase.mul (Complex.continuous_ofReal.comp hsum))).intervalIntegrable 0 1
  unfold realLatticeScalarFourier
  simp_rw [hpoint]
  rw [intervalIntegral.integral_add hf₁ hf₂, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, positiveRows_intervalIntegral_tsum s hs y hy n,
    integral_fourierPhase]
  by_cases hn : n = 0 <;> simp [hn, A]

end
end ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202
