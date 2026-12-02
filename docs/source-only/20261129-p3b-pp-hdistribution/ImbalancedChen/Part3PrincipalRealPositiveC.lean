import ImbalancedChen.Part3PowerSeedPeriodization
import ImbalancedChen.Part3RealPowerSeedConstantMode
import ImbalancedChen.Part3RealEisensteinSeedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Signed integer lattice rows and the Fourier coefficients of the
unrestricted positive-first-coordinate rows on the initial real domain. -/
namespace ImbalancedChen.Part3.PrincipalRealPositiveC20261202

noncomputable section

open Set MeasureTheory Matrix
open scoped UpperHalfPlane
open RealEisensteinSeedConvergence PowerSeedGaussianLaplace
open PowerSeedFourierLaplaceFubini PowerSeedPeriodization

def horizontalPoint (y : ℝ) (hy : 0 < y) (x : ℝ) : ℍ :=
  ⟨⟨x, y⟩, hy⟩

def integerCRow (s : ℝ) (z : ℍ) (c : ℤ) : ℝ :=
  ∑' d : ℤ, seed s z ![c, d]

theorem integerCRow_even (s : ℝ) (z : ℍ) : (integerCRow s z).Even := by
  intro c
  unfold integerCRow
  calc
    _ = ∑' d : ℤ, seed s z ![-c, -d] := ((Equiv.neg ℤ).tsum_eq _).symm
    _ = _ := by
      apply tsum_congr
      intro d
      have hlin : ((-c : ℤ) : ℂ) * (z : ℂ) + ((-d : ℤ) : ℂ) =
          -((c : ℂ) * (z : ℂ) + (d : ℂ)) := by push_cast; ring
      simp only [seed, Matrix.cons_val_zero, Matrix.cons_val_one, hlin, norm_neg]

theorem signed_real_lattice_tsum (s : ℝ) (hs : 1 < s) (z : ℍ) :
    (∑' v : Fin 2 → ℤ, seed s z v) =
      integerCRow s z 0 + 2 * ∑' c : ℕ+, integerCRow s z (c : ℤ) := by
  let e := (finTwoArrowEquiv ℤ).symm
  have hsum : Summable (fun p : ℤ × ℤ => seed s z ![p.1,p.2]) :=
    e.summable_iff.mpr (seed_summable s hs z)
  have hrow : Summable (integerCRow s z) := hsum.prod
  calc
    _ = ∑' p : ℤ × ℤ, seed s z ![p.1,p.2] := (e.tsum_eq _).symm
    _ = ∑' c : ℤ, integerCRow s z c := hsum.tsum_prod
    _ = _ := by
      simpa only [nsmul_eq_mul, Nat.cast_ofNat] using
        tsum_int_eq_zero_add_two_mul_tsum_pnat (integerCRow_even s z) hrow

private def residueTranslate (c : ℕ) [NeZero c] (p : ZMod c × ℤ) : ℤ :=
  (p.1.val : ℤ) + (c : ℤ) * p.2

private def residueTranslateEquiv (c : ℕ) [NeZero c] : ZMod c × ℤ ≃ ℤ :=
  Equiv.ofBijective (residueTranslate c) (by
    constructor
    · intro p q hpq
      have hu : p.1 = q.1 := by
        have h := congrArg (fun d : ℤ => (d : ZMod c)) hpq
        simpa [residueTranslate] using h
      have hc : (c : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne c
      change (p.1.val : ℤ) + (c : ℤ) * p.2 =
        (q.1.val : ℤ) + (c : ℤ) * q.2 at hpq
      rw [hu] at hpq
      exact Prod.ext hu (mul_left_cancel₀ hc (add_left_cancel hpq))
    · intro d
      obtain ⟨k, hk⟩ := (ZMod.intCast_eq_iff c d (d : ZMod c)).mp rfl
      exact ⟨(d, k), hk.symm⟩)

/-- The true integer periodization has period one, by integer reindexing. -/
theorem periodizedPowerSeed_periodic (s y : ℝ) :
    Function.Periodic (periodizedPowerSeed s y) 1 := by
  intro x
  change (∑' k : ℤ, powerSeed s y (x + 1 + (k : ℝ))) =
    ∑' k : ℤ, powerSeed s y (x + (k : ℝ))
  calc
    _ = ∑' k : ℤ, powerSeed s y (x + ((k + 1 : ℤ) : ℝ)) := by
      apply tsum_congr
      intro k
      congr 1
      push_cast
      ring
    _ = _ := (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ => powerSeed s y (x + (k : ℝ)))

theorem shifted_periodized_phase_integrable {s y : ℝ}
    (hs : (1 / 2 : ℝ) < s) (hy : 0 < y) (n : ℤ) (a : ℝ) :
    IntervalIntegrable
      (fun x : ℝ => fourierPhase n x * (periodizedPowerSeed s y (x + a) : ℂ))
      volume 0 1 := by
  have hp : Continuous (fourierPhase n) := by unfold fourierPhase; fun_prop
  exact (hp.mul (Complex.continuous_ofReal.comp
    ((periodizedPowerSeed_continuous hs hy).comp (continuous_id.add_const a)))).intervalIntegrable 0 1

/-- The positive shift phase is proved, with the literal period-one sign. -/
theorem shifted_periodized_fourier {s y : ℝ}
    (_hs : (1 / 2 : ℝ) < s) (_hy : 0 < y) (n : ℤ) (a : ℝ) :
    (∫ x in (0 : ℝ)..1,
      fourierPhase n x * (periodizedPowerSeed s y (x + a) : ℂ)) =
      fourierPhase (-n) a *
        ∫ x in (0 : ℝ)..1, fourierPhase n x * (periodizedPowerSeed s y x : ℂ) := by
  have hphase (x : ℝ) :
      fourierPhase n x = fourierPhase (-n) a * fourierPhase n (x + a) := by
    unfold fourierPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hperiod : Function.Periodic
      (fun x : ℝ => fourierPhase n x * (periodizedPowerSeed s y x : ℂ)) 1 := by
    intro x
    have hp : fourierPhase n (x + 1) = fourierPhase n x := by
      simpa using fourierPhase_add_int n 1 x
    change fourierPhase n (x + 1) * (periodizedPowerSeed s y (x + 1) : ℂ) =
      fourierPhase n x * (periodizedPowerSeed s y x : ℂ)
    rw [hp, periodizedPowerSeed_periodic s y x]
  calc
    _ = fourierPhase (-n) a *
        ∫ x in (0 : ℝ)..1,
          fourierPhase n (x + a) * (periodizedPowerSeed s y (x + a) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _hx
      change fourierPhase n x * (periodizedPowerSeed s y (x + a) : ℂ) =
        fourierPhase (-n) a * (fourierPhase n (x + a) * (periodizedPowerSeed s y (x + a) : ℂ))
      rw [hphase x]
      ring
    _ = fourierPhase (-n) a *
        ∫ x in a..a + 1,
          fourierPhase n x * (periodizedPowerSeed s y x : ℂ) := by
      congr 1
      simpa only [zero_add, add_comm (1 : ℝ) a] using
        (intervalIntegral.integral_comp_add_right
          (f := fun x => fourierPhase n x * (periodizedPowerSeed s y x : ℂ))
          (a := (0 : ℝ)) (b := 1) a)
    _ = _ := by
      simpa only [zero_add] using congrArg (fun v : ℂ => fourierPhase (-n) a * v)
        (hperiod.intervalIntegral_add_eq a 0)

/-- Exact c^(-2s) factorization of the literal primitive-row seed at a
horizontal point. The factor is proved from the actual complex linear form. -/
theorem seed_positive_first_eq_powerSeed (c : ℕ) [NeZero c]
    (s y : ℝ) (hy : 0 < y) (d : ℤ) (x : ℝ) :
    seed s (horizontalPoint y hy x) ![(c : ℤ), d] =
      (c : ℝ) ^ (-(2 * s)) * powerSeed s y (x + (d : ℝ) / (c : ℝ)) := by
  have hc : 0 < (c : ℝ) := by exact_mod_cast NeZero.pos c
  let w := horizontalPoint y hy (x + (d : ℝ) / (c : ℝ))
  have hlinear : (c : ℂ) * (horizontalPoint y hy x : ℂ) + (d : ℂ) =
      (c : ℂ) * (w : ℂ) := by
    apply Complex.ext <;>
      simp [horizontalPoint, w, Complex.mul_re, Complex.mul_im]
    field_simp [hc.ne']
  have hnorm : ‖(c : ℂ) * (horizontalPoint y hy x : ℂ) + (d : ℂ)‖ =
      (c : ℝ) * ‖(w : ℂ)‖ := by
    rw [hlinear, norm_mul]
    simp
  have hw2 : ‖(w : ℂ)‖ ^ 2 = (x + (d : ℝ) / (c : ℝ)) ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, horizontalPoint, w, pow_two]
  have hpow : ‖(w : ℂ)‖ ^ (2 * s) =
      ((x + (d : ℝ) / (c : ℝ)) ^ 2 + y ^ 2) ^ s := by
    calc
      _ = (‖(w : ℂ)‖ ^ (2 : ℝ)) ^ s := Real.rpow_mul (norm_nonneg _) 2 s
      _ = _ := by rw [Real.rpow_two, hw2]
  have hseed : seed s (horizontalPoint y hy x) ![(c : ℤ), d] =
      y ^ s / ‖(c : ℂ) * (horizontalPoint y hy x : ℂ) + (d : ℂ)‖ ^ (2 * s) := by
    simp [seed_eq_quotient, horizontalPoint]
  rw [hseed, hnorm, Real.mul_rpow hc.le (norm_nonneg _), hpow,
    Real.rpow_neg hc.le]
  unfold powerSeed
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring


set_option maxHeartbeats 700000 in
theorem positiveCRow_periodized (c : ℕ) [NeZero c] (s : ℝ) (hs : 1 < s)
    (y : ℝ) (hy : 0 < y) (x : ℝ) :
    integerCRow s (horizontalPoint y hy x) (c : ℤ) =
      (c : ℝ) ^ (-(2 * s)) *
        ∑ u : ZMod c, periodizedPowerSeed s y (x + (u.val : ℝ) / (c : ℝ)) := by
  let z := horizontalPoint y hy x
  let e := residueTranslateEquiv c
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  let f (d : ℤ) := seed s z ![(c : ℤ), d]
  have hds : Summable f := by
    apply (seed_summable s hs z).comp_injective
    intro d f h
    exact congrFun h 1
  have hps : Summable (fun p : ZMod c × ℤ => seed s z ![(c : ℤ), residueTranslate c p]) :=
    e.summable_iff.mpr hds
  calc
    _ = ∑' p : ZMod c × ℤ, seed s z ![(c : ℤ), residueTranslate c p] :=
      (e.tsum_eq f).symm
    _ = ∑ u : ZMod c, ∑' k : ℤ, seed s z ![(c : ℤ), residueTranslate c (u,k)] := by
      rw [hps.tsum_prod, tsum_fintype]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [periodizedPowerSeed, ← tsum_mul_left]
      apply tsum_congr
      intro k
      change seed s (horizontalPoint y hy x) ![(c : ℤ), residueTranslate c (u,k)] = _
      rw [seed_positive_first_eq_powerSeed c s y hy]
      have hk : ((residueTranslate c (u, k) : ℤ) : ℝ) / (c : ℝ) =
          (u.val : ℝ) / (c : ℝ) + (k : ℝ) := by
        unfold residueTranslate
        push_cast
        rw [add_div, mul_div_cancel_left₀ _ hc]
      rw [hk, ← add_assoc]

theorem signed_real_lattice_periodized (s : ℝ) (hs : 1 < s)
    (y : ℝ) (hy : 0 < y) (x : ℝ) :
    (∑' v : Fin 2 → ℤ, seed s (horizontalPoint y hy x) v) =
      integerCRow s (horizontalPoint y hy x) 0 + 2 * (∑' c : ℕ+,
        letI : NeZero (c : ℕ) := ⟨c.ne_zero⟩
        ((c : ℕ) : ℝ) ^ (-(2 * s)) *
          ∑ u : ZMod (c : ℕ),
            periodizedPowerSeed s y (x + (u.val : ℝ) / ((c : ℕ) : ℝ))) := by
  rw [signed_real_lattice_tsum s hs]
  apply congrArg (fun a : ℝ => integerCRow s (horizontalPoint y hy x) 0 + 2 * a)
  exact tsum_congr fun c => by
    let _ : NeZero (c : ℕ) := ⟨c.ne_zero⟩
    exact positiveCRow_periodized (c : ℕ) s hs y hy x

theorem all_residues_shift_phase (c : ℕ) [NeZero c] (n : ℤ) :
    (∑ u : ZMod c, fourierPhase (-n) ((u.val : ℝ) / (c : ℝ))) =
      if (c : ℤ) ∣ n then (c : ℂ) else 0 := by
  have hphase (u : ZMod c) :
      fourierPhase (-n) ((u.val : ℝ) / (c : ℝ)) =
        ZMod.stdAddChar (u * (n : ZMod c)) := by
    have harg : u * (n : ZMod c) = ((((u.val : ℤ) * n) : ℤ) : ZMod c) := by simp
    rw [harg, ZMod.stdAddChar_coe]
    unfold fourierPhase
    congr 1
    push_cast
    ring
  simp_rw [hphase]
  have hsum := AddChar.sum_mulShift (n : ZMod c) (ZMod.isPrimitive_stdAddChar c)
  by_cases h : (c : ℤ) ∣ n <;> simpa [ZMod.intCast_zmod_eq_zero_iff_dvd, h] using hsum

def positiveCScalarFourier (c : ℕ) (s y : ℝ) (hy : 0 < y) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, fourierPhase n x * (integerCRow s (horizontalPoint y hy x) (c : ℤ) : ℂ)

theorem positiveCScalarFourier_eq (c : ℕ) [NeZero c] (s : ℝ) (hs : 1 < s)
    (y : ℝ) (hy : 0 < y) (n : ℤ) :
    positiveCScalarFourier c s y hy n =
      (((c : ℝ) ^ (-(2 * s)) : ℝ) : ℂ) * (if (c : ℤ) ∣ n then (c : ℂ) else 0) *
        (∫ x : ℝ, fourierPhase n x * (powerSeed s y x : ℂ)) := by
  have hs' : (1 / 2 : ℝ) < s := by linarith
  let g (u : ZMod c) (x : ℝ) :=
    fourierPhase n x * (periodizedPowerSeed s y (x + (u.val : ℝ) / (c : ℝ)) : ℂ)
  have hg (u : ZMod c) : IntervalIntegrable (g u) volume 0 1 :=
    shifted_periodized_phase_integrable hs' hy n _
  have hshift (u : ZMod c) :
      (∫ x in (0 : ℝ)..1, g u x) =
        fourierPhase (-n) ((u.val : ℝ) / (c : ℝ)) *
          ∫ x in (0 : ℝ)..1, fourierPhase n x * (periodizedPowerSeed s y x : ℂ) :=
    shifted_periodized_fourier hs' hy n _
  have hrow (x : ℝ) :
      fourierPhase n x * (integerCRow s (horizontalPoint y hy x) (c : ℤ) : ℂ) =
        (((c : ℝ) ^ (-(2 * s)) : ℝ) : ℂ) * ∑ u : ZMod c, g u x := by
    rw [positiveCRow_periodized c s hs y hy, Complex.ofReal_mul, Complex.ofReal_sum,
      mul_left_comm, Finset.mul_sum]
  unfold positiveCScalarFourier
  simp_rw [hrow]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun u _ => hg u)]
  simp_rw [hshift]
  rw [← Finset.sum_mul, all_residues_shift_phase, periodizedPowerSeed_fourier_unfold hs' hy,
    mul_assoc]

theorem positiveCScalarFourier_zero (c : ℕ) [NeZero c] (s : ℝ) (hs : 1 < s)
    (y : ℝ) (hy : 0 < y) :
    positiveCScalarFourier c s y hy 0 =
      (((c : ℝ) ^ (1 - 2 * s) *
        ((Real.sqrt Real.pi * Real.Gamma (s - 1 / 2) / Real.Gamma s) *
          y ^ (1 - s))) : ℝ) := by
  have hc : 0 < (c : ℝ) := by exact_mod_cast NeZero.pos c
  rw [positiveCScalarFourier_eq c s hs y hy,
    if_pos (dvd_zero _)]
  simp only [fourierPhase, Int.cast_zero, mul_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [integral_complex_ofReal (f := powerSeed s y)]
  rw [show (∫ x : ℝ, powerSeed s y x) = _ from
    Part3RealPowerSeedConstantMode.integral_powerSeed (by linarith only [hs]) hy]
  have hpow : (c : ℝ) ^ (1 - 2 * s) = (c : ℝ) ^ (-(2 * s)) * (c : ℝ) := by
    rw [sub_eq_neg_add, Real.rpow_add hc, Real.rpow_one]
  rw [hpow]
  push_cast
  rfl

theorem positiveCScalarFourier_nonzero (c : ℕ) [NeZero c] (s : ℝ) (hs : 1 < s)
    (y : ℝ) (hy : 0 < y) (n : ℤ) (hn : n ≠ 0) :
    positiveCScalarFourier c s y hy n =
      (if (c : ℤ) ∣ n then (((c : ℝ) ^ (1 - 2 * s) : ℝ) : ℂ) else 0) *
        (((2 * Real.pi ^ s / Real.Gamma s * |(n : ℝ)| ^ (s - 1 / 2) * Real.sqrt y *
          ImbalancedChen.Part3.RealOrderKExceptionalSourceOnly.realOrderK (s - 1 / 2)
            (2 * Real.pi * |(n : ℝ)| * y)) : ℝ) : ℂ) := by
  have hc : 0 < (c : ℝ) := by exact_mod_cast NeZero.pos c
  rw [positiveCScalarFourier_eq c s hs y hy,
    PowerSeedNonzeroFourierK.powerSeed_nonzero_fourier_actualK (by linarith only [hs]) hy hn]
  have hpow : (c : ℝ) ^ (1 - 2 * s) = (c : ℝ) ^ (-(2 * s)) * (c : ℝ) := by
    rw [sub_eq_neg_add, Real.rpow_add hc, Real.rpow_one]
  by_cases h : (c : ℤ) ∣ n
  · rw [if_pos h, if_pos h, hpow]
    push_cast
    rfl
  · simp [h]

end
end ImbalancedChen.Part3.PrincipalRealPositiveC20261202
