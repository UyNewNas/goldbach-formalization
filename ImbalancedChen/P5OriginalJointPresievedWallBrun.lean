import ImbalancedChen.U9CommonScaleBrunTitchmarsh
import ImbalancedChen.Part3PrimeAPDistribution
import ImbalancedChen.CurrentChenTrueLiNormalization

/-! F086: pointwise absolute AP majorant throughout the actual physical
153/256 range. Reuses the finite Selberg/Brun upper from the repository,
not an extra distribution input. SOURCE ONLY / UNCOMPILED. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedWallBrun

noncomputable section
open Classical Filter
open scoped BigOperators
open U9SemiprimeSwitch
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)

theorem chenPrimeAPCount_eq_primitiveAPPrimes (N q a : ℕ) :
    chenPrimeAPCount N a q = (primitiveAPPrimes 0 (N+1) q a).card := by
  have hs : (chenPrimePrefix N).filter (fun p => Nat.ModEq q p a) =
      primitiveAPPrimes 0 (N+1) q a := by
    ext p
    simp only [chenPrimePrefix, primitiveAPPrimes, primitiveAPInterval,
      Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, zero_le, true_and]
    tauto
  unfold chenPrimeAPCount
  rw [hs]

/-- Explicit pointwise bound for the exact inclusive AP count at every
nonzero modulus below the physical 153/256 ceiling. No beta or mask
condition is needed; the interval has not been shortened. -/
theorem chenPrimeAPCount_le_physicalBrun {N q : ℕ} (hN : 1 < N)
    (hq : 0 < q) (hcap : (q : ℝ) ≤ (N : ℝ) ^ (153/256 : ℝ)) (a : ℕ) :
    chenPrimeAPCount N a q ≤
      600 * (N : ℝ) / ((Nat.totient q : ℝ) * Real.log (N : ℝ)) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := zero_lt_one.trans hn
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hphi : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqN : (q : ℝ) ≤ N := hcap.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn.le
      (by norm_num : (153/256 : ℝ) ≤ 1))
  have hH : (q : ℝ) < 2*(N : ℝ) := by linarith
  obtain ⟨K,hK,hscale⟩ := exists_common_scale_choice q hq (2*(N : ℝ)) hH
  have hwidth : ((N+1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) ≤ 2*(N : ℝ) := by
    push_cast
    linarith
  have hBT := primitiveAPPrimes_common_scale_upper q K hq hK
    (2*(N : ℝ)) hH hscale 0 (N+1) a hwidth
  rw [← chenPrimeAPCount_eq_primitiveAPPrimes N q a] at hBT
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hn
  have hlogq : Real.log (q : ℝ) ≤ (153/256 : ℝ) * Real.log (N : ℝ) := by
    have h := Real.log_le_log hq0 hcap
    rwa [Real.log_rpow hn0] at h
  have hlogRatio : (2/5 : ℝ) * Real.log (N : ℝ) ≤ Real.log (2*(N : ℝ)/(q : ℝ)) := by
    rw [Real.log_div (by positivity) hq0.ne', Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hn0.ne']
    linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  have hden : (Nat.totient q : ℝ) * ((2/5 : ℝ)*Real.log (N : ℝ)) ≤
      (Nat.totient q : ℝ) * Real.log (2*(N : ℝ)/(q : ℝ)) :=
    mul_le_mul_of_nonneg_left hlogRatio hphi.le
  calc
    _ ≤ 120 * (2*(N : ℝ)) /
      ((Nat.totient q : ℝ)*Real.log (2*(N : ℝ)/(q : ℝ))) := hBT
    _ ≤ 120 * (2*(N : ℝ)) /
      ((Nat.totient q : ℝ)*((2/5 : ℝ)*Real.log (N : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by field_simp [hphi.ne',hlogN.ne'] <;> ring

/-- Actual li-centred signed discrepancy admits the positive majorant.
This is not an assertion of cancellation at long moduli. -/
theorem eventually_abs_APError_le_physicalBrun :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (N : ℝ) ^ (153/256 : ℝ) →
      |part3PrimeAPError N N q| ≤
        602 * (N : ℝ) / ((Nat.totient q : ℝ) * Real.log (N : ℝ)) := by
  filter_upwards [eventually_currentChen_trueLi_le 1 (by norm_num),
    eventually_ge_atTop (4 : ℕ)] with N hli hN
  intro q hq hcap
  have hN1 : 1 < N := by omega
  have hn : (1 : ℝ) < N := by exact_mod_cast hN1
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hn
  have hphi : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hLi0 : 0 ≤ trueLogarithmicIntegral N := by
    change 0 ≤ MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral
      (2/Real.log 2) (N : ℝ)
    exact MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg _
      (by positivity) (by exact_mod_cast (show 2 ≤ N by omega))
  have hLi : trueLogarithmicIntegral N ≤ 2*(N : ℝ)/Real.log (N : ℝ) := by
    simpa only [show (1:ℝ)+1=2 by norm_num] using hli
  have hcount0 : 0 ≤ chenPrimeAPCount N N q := by unfold chenPrimeAPCount; positivity
  unfold part3PrimeAPError
  calc
    _ ≤ |chenPrimeAPCount N N q| + |trueLogarithmicIntegral N/(Nat.totient q : ℝ)| :=
      abs_sub _ _
    _ = chenPrimeAPCount N N q + trueLogarithmicIntegral N/(Nat.totient q : ℝ) := by
      rw [abs_of_nonneg hcount0, abs_of_nonneg (div_nonneg hLi0 hphi.le)]
    _ ≤ 600*(N : ℝ)/((Nat.totient q : ℝ)*Real.log (N : ℝ)) +
        (2*(N : ℝ)/Real.log (N : ℝ))/(Nat.totient q : ℝ) :=
      add_le_add (chenPrimeAPCount_le_physicalBrun hN1 hq hcap N)
        (div_le_div_of_nonneg_right hLi hphi.le)
    _ = _ := by field_simp [hphi.ne',hlog.ne'] <;> ring

#print axioms chenPrimeAPCount_eq_primitiveAPPrimes
#print axioms chenPrimeAPCount_le_physicalBrun
#print axioms eventually_abs_APError_le_physicalBrun
end
end ImbalancedChen.P5Z.OriginalJointPresievedWallBrun
