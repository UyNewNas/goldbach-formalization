import ImbalancedChen.Part3CommonIntervalFourier
import ImbalancedChen.Part3TwoLongSmooth
import Batteries.Tactic.OpenPrivate

/-! Finite Fourier completion of a sharp two-interval discrepancy. -/

namespace ImbalancedChen.P3BSharpTwoLongCompletion

noncomputable section
open Classical Finset Part3
open scoped BigOperators
open Part3.ActualIntervalGeometricSumSourceOnly (phaseAt)
open Part3.IntervalFourierChordLowerSourceOnly (normalized_interval_fourier_coeff_bound)
open Part3.IntervalHarmonicPairBoundSourceOnly
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open private cyclicCharacter_eq_exp from ImbalancedChen.Part3CommonIntervalFourier
open private longResidueMass twoLongProductError_eq_residueError from ImbalancedChen.Part3TwoLongSmooth
open private norm_completeKloosterman_le_divisor_weight from ImbalancedChen.Part3CompletedReciprocalWeil

private def intervalResidues (q L U : ℕ) (u : ZMod q) : ℂ :=
  longResidueMass q (Ioc L U) (fun _ => 1) u

private def sharpCoeff (q L U : ℕ) [NeZero q] (r : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * ZMod.dft (intervalResidues q L U) r

private def sharpMode {q : ℕ} [NeZero q] (r u : ZMod q) : ℂ :=
  ZMod.stdAddChar (r * u)

private theorem sharpCoeff_eq_sum (q L U : ℕ) [NeZero q] (r : ZMod q) :
    sharpCoeff q L U r = (q : ℂ)⁻¹ * ∑ n ∈ Ioc L U, sharpMode (-r) (n : ZMod q) := by
  unfold sharpCoeff
  congr 1
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul, intervalResidues, longResidueMass, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  simp only [mul_ite, mul_one, mul_zero, sharpMode]
  rw [sum_eq_single (n : ZMod q)]
  · rw [if_pos rfl]
    congr 1 <;> ring
  · intro x _ hx
    exact if_neg hx.symm
  · simp

private theorem norm_sharpCoeff_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) (L U : ℕ)
    (r : ZMod q) (hr : r ≠ 0) :
    ‖sharpCoeff q L U r‖ ≤ 1 / (2 * ((min r.val (q - r.val) : ℕ) : ℝ)) := by
  by_cases hLU : L ≤ U
  · let s := q - r.val
    have hv : r.val < q := ZMod.val_lt r
    have hv0 : r.val ≠ 0 := fun hz => hr ((ZMod.val_eq_zero r).mp hz)
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    have hsQ : s < q := by dsimp [s]; omega
    have hs : (s : ZMod q) = -r := by
      dsimp [s]
      rw [Nat.cast_sub hv.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    have hmin : min s (q - s) = min r.val (q - r.val) := by dsimp [s]; omega
    have hphase (n : ℕ) : sharpMode (-r) (n : ZMod q) = phaseAt ((s : ℝ) / q) n := by
      rw [sharpMode, ← hs, cyclicCharacter_eq_exp, ZMod.val_natCast_of_lt hsQ]
      unfold phaseAt
      push_cast
      congr 1
      ring
    rw [sharpCoeff_eq_sum, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div,
      ← Ico_add_one_add_one_eq_Ioc]
    simp_rw [hphase]
    simpa only [hmin] using (le_min_iff.mp
      (normalized_interval_fourier_coeff_bound q s (L + 1) (U + 1) hq hs1 hsQ
        (Nat.succ_le_succ hLU))).2
  · rw [sharpCoeff_eq_sum, Ioc_eq_empty_of_le (by omega), sum_empty, mul_zero, norm_zero]
    positivity

private def centeredSharp (q L U : ℕ) [NeZero q] (u : ZMod q) : ℂ :=
  ∑ r ∈ (univ : Finset (ZMod q)).erase 0, sharpCoeff q L U r * sharpMode r u

private theorem intervalResidues_eq_centered_add (q L U : ℕ) [NeZero q] (u : ZMod q) :
    intervalResidues q L U u = centeredSharp q L U u + sharpCoeff q L U 0 := by
  have hinv := congrArg (fun F : ZMod q → ℂ => F u)
    ((ZMod.dft (N := q) (E := ℂ)).symm_apply_apply (intervalResidues q L U))
  rw [ZMod.invDFT_apply] at hinv
  calc
    _ = ∑ r : ZMod q, sharpCoeff q L U r * sharpMode r u := by
      rw [← hinv]
      simp only [smul_eq_mul, mul_sum, sharpCoeff, sharpMode]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [centeredSharp, ← sum_erase_add _ _ (mem_univ (0 : ZMod q))]
      simp [sharpMode]

private theorem divisorMultiple_harmonic (q d : ℕ) (hq0 : 0 < q) (hd : 0 < d) (hdq : d ∣ q) :
    (∑ r ∈ (Icc 1 (q - 1)).filter (fun r => d ∣ r),
      (d : ℝ) / ((min r (q - r) : ℕ) : ℝ)) ≤ 2 * (1 + Real.log q) := by
  let Q := q / d
  have hq : d * Q = q := Nat.mul_div_cancel_left' hdq
  have hreindex :
      (∑ r ∈ (Icc 1 (q - 1)).filter (fun r => d ∣ r),
        (d : ℝ) / ((min r (q - r) : ℕ) : ℝ)) =
        ∑ k ∈ Icc 1 (Q - 1), (1 : ℝ) / ((min k (Q - k) : ℕ) : ℝ) := by
    refine sum_bij' (fun r _ => r / d) (fun k _ => d * k) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hrI, hrd⟩ := mem_filter.mp hr
      have hrmul : d * (r / d) = r := Nat.mul_div_cancel_left' hrd
      have hrPos := (mem_Icc.mp hrI).1
      have hrLt : r < q := by
        have hUpper := (mem_Icc.mp hrI).2
        omega
      have hkLt : r / d < Q := Nat.lt_of_mul_lt_mul_left
        (show d * (r / d) < d * Q by simpa only [hrmul, hq] using hrLt)
      have hkPos : 0 < r / d := by
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz, mul_zero] at hrmul
        omega
      exact mem_Icc.mpr ⟨hkPos, by omega⟩
    · intro k hk
      obtain ⟨hkPos, hkUpper⟩ := mem_Icc.mp hk
      have hkLt : k < Q := by omega
      have hrLt : d * k < q := hq ▸ Nat.mul_lt_mul_of_pos_left hkLt hd
      have hrPos : 0 < d * k := Nat.mul_pos hd hkPos
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hrPos, by omega⟩, dvd_mul_right d k⟩
    · intro r hr
      exact Nat.mul_div_cancel_left' (mem_filter.mp hr).2
    · intro k _
      exact Nat.mul_div_cancel_left k hd
    · intro r hr
      have hr := Nat.mul_div_cancel_left' (mem_filter.mp hr).2
      have hsub : q - r = d * (Q - r / d) := by rw [Nat.mul_sub, hq, hr]
      have hmin : min r (q - r) = d * min (r / d) (Q - r / d) := by
        rw [hsub, ← Nat.mul_min_mul_left, hr]
      rw [hmin, Nat.cast_mul]
      rw [mul_comm (d : ℝ), div_mul_cancel_right₀ (b := (d : ℝ))
        (by exact_mod_cast hd.ne'), one_div]
  rw [hreindex]
  have hQpos : 0 < Q := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hq
    omega
  have hLog : Real.log (Q : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by exact_mod_cast hQpos) (by exact_mod_cast Nat.div_le_self q d)
  exact (reciprocal_min_sum_le_log Q).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hLog 1) (by norm_num))

private def divisorWeight (q r : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, if d ∣ r then (d : ℝ) else 0

private theorem divisorWeight_nonneg (q r : ℕ) : 0 ≤ divisorWeight q r := by
  apply sum_nonneg
  intro d _
  split_ifs <;> positivity

private theorem sum_sharpCoeff_norm_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) (L U : ℕ) :
    (∑ r ∈ (univ : Finset (ZMod q)).erase 0, ‖sharpCoeff q L U r‖) ≤ 2 * (1 + Real.log q) := by
  calc
    _ ≤ ∑ r ∈ (univ : Finset (ZMod q)).erase 0, (1 : ℝ) / ((min r.val (q - r.val) : ℕ) : ℝ) := by
      apply sum_le_sum
      intro r hr
      exact (norm_sharpCoeff_le hq L U r (mem_erase.mp hr).1).trans
        (div_le_div_of_nonneg_left zero_le_one (by
          have hv := ZMod.val_lt r
          have hv0 : r.val ≠ 0 := fun hz => (mem_erase.mp hr).1 ((ZMod.val_eq_zero r).mp hz)
          exact_mod_cast (show 0 < min r.val (q - r.val) by omega)) (by linarith))
    _ ≤ _ := by
      rw [sum_nonzero_zmod_reindex q (fun r => (1 : ℝ) / ((min r (q - r) : ℕ) : ℝ))]
      exact reciprocal_min_sum_le_log q

private theorem sum_sharpCoeff_norm_mul_divisorWeight_le {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (L U : ℕ) :
    (∑ r ∈ (univ : Finset (ZMod q)).erase 0, ‖sharpCoeff q L U r‖ * divisorWeight q r.val) ≤
      (q.divisors.card : ℝ) * (2 * (1 + Real.log q)) := by
  calc
    _ ≤ ∑ r ∈ (univ : Finset (ZMod q)).erase 0,
        ((1 : ℝ) / ((min r.val (q - r.val) : ℕ) : ℝ)) * divisorWeight q r.val := by
      apply sum_le_sum
      intro r hr
      have hv := ZMod.val_lt r
      have hv0 : r.val ≠ 0 := fun hz => (mem_erase.mp hr).1 ((ZMod.val_eq_zero r).mp hz)
      have hmin : (0 : ℝ) < ((min r.val (q - r.val) : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < min r.val (q - r.val) by omega)
      exact mul_le_mul_of_nonneg_right ((norm_sharpCoeff_le hq L U r (mem_erase.mp hr).1).trans
        (div_le_div_of_nonneg_left zero_le_one hmin (by linarith))) (divisorWeight_nonneg q r.val)
    _ = ∑ d ∈ q.divisors, ∑ r ∈ (Icc 1 (q - 1)).filter (fun r => d ∣ r),
        (d : ℝ) / ((min r (q - r) : ℕ) : ℝ) := by
      rw [sum_nonzero_zmod_reindex q
        (fun r => ((1 : ℝ) / ((min r (q - r) : ℕ) : ℝ)) * divisorWeight q r)]
      simp only [divisorWeight, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_filter]
      apply sum_congr rfl
      intro r _
      split_ifs <;> ring
    _ ≤ ∑ _d ∈ q.divisors, 2 * (1 + Real.log q) := by
      apply sum_le_sum
      intro d hd
      exact divisorMultiple_harmonic q d (by omega) (Nat.pos_of_mem_divisors hd)
        (Nat.dvd_of_mem_divisors hd)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]

private theorem residueError_sum_left {q : ℕ} [NeZero q] {I : Type*}
    (b : (ZMod q)ˣ) (A : Finset I) (c : I → ℂ) (f : I → ZMod q → ℂ) (g : ZMod q → ℂ) :
    twoLongResidueError b (fun u => ∑ i ∈ A, c i * f i u) g =
      ∑ i ∈ A, c i * twoLongResidueError b (f i) g := by
  have hCount : (∑ u : (ZMod q)ˣ, (∑ i ∈ A, c i * f i u) * g (↑(b * u⁻¹) : ZMod q)) =
      ∑ i ∈ A, c i * ∑ u : (ZMod q)ˣ, f i u * g (↑(b * u⁻¹) : ZMod q) := by
    simp only [sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  have hMean : (∑ u : (ZMod q)ˣ, ∑ i ∈ A, c i * f i u) =
      ∑ i ∈ A, c i * ∑ u : (ZMod q)ˣ, f i u := by
    simp only [mul_sum]
    exact sum_comm
  unfold twoLongResidueError
  rw [hCount, hMean, sum_mul, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [mul_sub, mul_div_assoc, mul_assoc]

private theorem residueError_sum_right {q : ℕ} [NeZero q] {I : Type*}
    (b : (ZMod q)ˣ) (A : Finset I) (c : I → ℂ) (f : ZMod q → ℂ) (g : I → ZMod q → ℂ) :
    twoLongResidueError b f (fun u => ∑ i ∈ A, c i * g i u) =
      ∑ i ∈ A, c i * twoLongResidueError b f (g i) := by
  have hCount : (∑ u : (ZMod q)ˣ, f u * ∑ i ∈ A, c i * g i (↑(b * u⁻¹) : ZMod q)) =
      ∑ i ∈ A, c i * ∑ u : (ZMod q)ˣ, f u * g i (↑(b * u⁻¹) : ZMod q) := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro u _
    ring
  have hMean : (∑ u : (ZMod q)ˣ, ∑ i ∈ A, c i * g i u) =
      ∑ i ∈ A, c i * ∑ u : (ZMod q)ˣ, g i u := by
    simp only [mul_sum]
    exact sum_comm
  unfold twoLongResidueError
  rw [hCount, hMean, mul_sum, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [mul_sub, mul_div_assoc]
  ring

private theorem ramanujan_le_divisorWeight (q n : ℕ) [NeZero q] :
    ‖completeKloosterman q 0 (n : ℤ)‖ ≤ divisorWeight q n := by
  refine (completeKloosterman_zero_left_norm_le_gcd q (n : ℤ)).trans ?_
  rw [Int.natAbs_natCast]
  unfold divisorWeight
  have hg : q.gcd n ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q n, NeZero.ne q⟩
  simpa only [if_pos (Nat.gcd_dvd_right q n)] using
    (single_le_sum (f := fun d : ℕ => if d ∣ n then (d : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hg)

private theorem residueError_sharpModes_norm_le {q : ℕ} [NeZero q]
    (b : (ZMod q)ˣ) (r s : ZMod q) :
    ‖twoLongResidueError b (sharpMode r) (sharpMode s)‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt q * divisorWeight q r.val +
        divisorWeight q r.val * divisorWeight q s.val / q.totient := by
  have h := twoLongResidueError_modes b (r.val : ℤ) (s.val : ℤ)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  change ‖twoLongResidueError b (fun u => ZMod.stdAddChar (r * u))
    (fun u => ZMod.stdAddChar (s * u))‖ ≤ _
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.natCast_dvd_natCast, divisorWeight] using
      norm_completeKloosterman_le_divisor_weight q (r.val : ℤ)
        (((b : ZMod q).val : ℤ) * (s.val : ℤ))
  · rw [norm_div, norm_mul, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (ramanujan_le_divisorWeight q r.val) (ramanujan_le_divisorWeight q s.val)
        (norm_nonneg _) (divisorWeight_nonneg _ _)) (Nat.cast_nonneg _)

private theorem norm_twoLongResidueError_interval_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (b : (ZMod q)ˣ) (L U M V : ℕ) :
    ‖twoLongResidueError b (intervalResidues q L U) (intervalResidues q M V)‖ ≤
      4 * (q.divisors.card : ℝ)^2 * (1 + Real.log q)^2 * (Real.sqrt q + 1 / q.totient) := by
  let A := (univ : Finset (ZMod q)).erase 0
  let c (r : ZMod q) := sharpCoeff q L U r
  let d (s : ZMod q) := sharpCoeff q M V s
  let W (r : ZMod q) := divisorWeight q r.val
  let H := 2 * (1 + Real.log (q : ℝ))
  let tau := (q.divisors.card : ℝ)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hTau : 0 ≤ tau := Nat.cast_nonneg _
  have hC : (∑ r ∈ A, ‖c r‖ * W r) ≤ tau * H :=
    sum_sharpCoeff_norm_mul_divisorWeight_le hq L U
  have hD : (∑ s ∈ A, ‖d s‖ * W s) ≤ tau * H :=
    sum_sharpCoeff_norm_mul_divisorWeight_le hq M V
  have hD' : (∑ s ∈ A, ‖d s‖) ≤ H := sum_sharpCoeff_norm_le hq M V
  have hFactor (r : ZMod q) :
      (∑ s ∈ A, ‖d s‖ * (tau * Real.sqrt q * W r + W r * W s / q.totient)) =
        W r * (tau * Real.sqrt q * (∑ s ∈ A, ‖d s‖) +
          (∑ s ∈ A, ‖d s‖ * W s) / q.totient) := by
    simp only [mul_add, sum_add_distrib, mul_sum, sum_div]
    congr 1 <;> apply sum_congr rfl <;> intro s _ <;> ring
  have hEq : twoLongResidueError b (intervalResidues q L U) (intervalResidues q M V) =
      ∑ r ∈ A, c r * ∑ s ∈ A, d s * twoLongResidueError b (sharpMode r) (sharpMode s) := by
    rw [funext (intervalResidues_eq_centered_add q L U), twoLongResidueError_add_const_left,
      funext (intervalResidues_eq_centered_add q M V), twoLongResidueError_add_const_right]
    unfold centeredSharp
    rw [residueError_sum_left, show sharpCoeff q L U = c from rfl]
    apply sum_congr rfl
    intro r _
    rw [residueError_sum_right]
  rw [hEq]
  calc
    _ ≤ ∑ r ∈ A, ‖c r‖ * (∑ s ∈ A, ‖d s‖ *
        (tau * Real.sqrt q * W r + W r * W s / q.totient)) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (residueError_sharpModes_norm_le b r s) (norm_nonneg _)
    _ = (∑ r ∈ A, ‖c r‖ * W r) *
        (tau * Real.sqrt q * (∑ s ∈ A, ‖d s‖) + (∑ s ∈ A, ‖d s‖ * W s) / q.totient) := by
      simp_rw [hFactor, sum_mul, ← mul_assoc]
    _ ≤ (tau * H) * (tau * Real.sqrt q * H + (tau * H) / q.totient) := by
      refine mul_le_mul hC (add_le_add ?_ ?_) ?_ (mul_nonneg hTau hH)
      · exact mul_le_mul_of_nonneg_left hD' (by positivity)
      · exact div_le_div_of_nonneg_right hD (Nat.cast_nonneg _)
      · apply add_nonneg
        · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)
        · exact div_nonneg (sum_nonneg fun s _ => mul_nonneg (norm_nonneg _) (divisorWeight_nonneg _ _))
            (Nat.cast_nonneg _)
    _ = _ := by dsimp only [tau, H]; ring

/-- The literal right-closed interval discrepancy, with both weights equal to one. -/
theorem norm_twoLongProductError_Ioc_one_le (q a m L U M V : ℕ) (hq : 0 < q)
    (ha : a.Coprime q) :
    ‖twoLongProductError q a m (Ioc L U) (Ioc M V) (fun _ _ => 1)‖ ≤
      4 * (q.divisors.card : ℝ)^2 * (1 + Real.log q)^2 * (Real.sqrt q + 1 / q.totient) := by
  let _ : NeZero q := ⟨by omega⟩
  by_cases hq1 : q = 1
  · subst q
    simp [twoLongProductError, Nat.modEq_one] <;> positivity
  have hq2 : 2 ≤ q := by omega
  by_cases hm : m.Coprime q
  · have h := twoLongProductError_eq_residueError q a m (Ioc L U) (Ioc M V)
      (fun _ => 1) (fun _ => 1) ha hm
    simp only [one_mul] at h
    change _ = twoLongResidueError _ (intervalResidues q L U) (intervalResidues q M V) at h
    rw [h]
    exact norm_twoLongResidueError_interval_le hq2 _ L U M V
  · rw [twoLongProductError_eq_zero_of_nonunit q a m _ _ _ ha hm, norm_zero]
    positivity

end
end ImbalancedChen.P3BSharpTwoLongCompletion
