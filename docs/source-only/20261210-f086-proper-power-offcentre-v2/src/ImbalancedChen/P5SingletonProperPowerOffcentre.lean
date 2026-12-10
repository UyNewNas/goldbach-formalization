import ImbalancedChen.P5SingletonProperPowerCount
import ImbalancedChen.P5U1011SingletonPrimeTrimCharts
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import ImbalancedChen.P3BM001ResidueSubpower
import ImbalancedChen.PowerErrorBudget

namespace ImbalancedChen.P5Z.SingletonProperPowerOffcentre
noncomputable section
open Classical Filter
open scoped BigOperators Topology
open Part3 SingletonProperPowerCount U1011SingletonPrimeTrimCharts

/-- Proper powers in the inclusive original source cap, with the exact
centre removed before applying the nonzero-difference divisor bound. -/
def offcentrePowers (N : ℕ) : Finset ℕ :=
  ((Finset.range (N+1)).erase N).filter (fun n => IsPrimePow n ∧ ¬n.Prime)

/-- Original rank-one proper-power congruence contribution with the
retained trim and normalized Mangoldt coefficient. The primitive mean
and the exact centre are separate obligations. -/
theorem eventually_offcentre_AP_paid (κ δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ → ℝ),
      (∀ q ∈ Q, |rho q| ≤ 1) →
      |∑ q ∈ Q, rho q * ∑ b ∈ offcentrePowers N,
        if Nat.ModEq q b N then primeTrim N κ (b : ℝ) * (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ)) else 0| ≤
        δ * singularNormalization N := by
  obtain ⟨Cτ,hCτ,htau⟩ := Part3.M001.divisor_pow_subpower 1
    (show (0 : ℝ) < 1/4 by norm_num)
  let C : ℝ := 4 / Real.log 2
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_powerLog_le_singularNormalization (C*Cτ) (3/4) 1
      (by norm_num) δ hδ] with N hN hpay
  intro Q rho hρ
  let S := offcentrePowers N
  let w := fun b : ℕ => primeTrim N κ (b : ℝ) * (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hbN (b : ℕ) (hb : b ∈ S) : b < N := by
    have h := Finset.mem_erase.mp (Finset.mem_filter.mp hb).1
    have hh := Finset.mem_range.mp h.2
    omega
  have hw (b : ℕ) (hb : b ∈ S) : |w b| ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg ((b : ℝ) / (N : ℝ) ^ (1-κ)-1)
    have h1 := Real.smoothTransition.le_one ((b : ℝ) / (N : ℝ) ^ (1-κ)-1)
    have hm : (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ)) ∈
        Set.Icc (0 : ℝ) 1 := by
      have hpp : IsPrimePow b := (Finset.mem_filter.mp hb).2.1
      obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff b).mp hpp
      have he : ArithmeticFunction.vonMangoldt (p ^ j) / Real.log ((p ^ j : ℕ) : ℝ) =
          (j : ℝ)⁻¹ := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow hj.ne',
          ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
        have hl : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
        have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
        field_simp
      rw [he]
      exact ⟨inv_nonneg.mpr (Nat.cast_nonneg _), inv_le_one_of_one_le₀ (by exact_mod_cast hj)⟩
    change |Real.smoothTransition _ * (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ))| ≤ 1
    rw [abs_of_nonneg (mul_nonneg h0 hm.1)]
    exact (mul_le_mul h1 hm.2 hm.1 zero_le_one).trans_eq (one_mul _)
  have hcard : (S.card : ℝ) ≤ C * (N : ℝ) ^ (1/2 : ℝ) * Real.log (N : ℝ) := by
    apply le_trans _ (properPowerCount_twoMul_le N hN)
    exact_mod_cast Finset.card_le_card (show S ⊆
      (Finset.range (2*N+1)).filter (fun n => IsPrimePow n ∧ ¬n.Prime) from by
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbN b hb; omega),
        (Finset.mem_filter.mp hb).2⟩)
  have hpoint (b : ℕ) (hb : b ∈ S) :
      |∑ q ∈ Q.filter (fun q => Nat.ModEq q b N), rho q| ≤
        Cτ * (N : ℝ) ^ (1/4 : ℝ) := by
    have hbn := hbN b hb
    have hsub : Q.filter (fun q => Nat.ModEq q b N) ⊆ (N-b).divisors := by
      intro q hq
      exact Nat.mem_divisors.mpr
        ⟨(dvd_sub_iff_modEq_of_le hbn.le).mpr (Finset.mem_filter.mp hq).2,by omega⟩
    have hd := htau (N-b) (by omega)
    rw [pow_one] at hd
    calc
      _ ≤ ∑ q ∈ Q.filter (fun q => Nat.ModEq q b N), |rho q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ Q.filter (fun q => Nat.ModEq q b N), (1 : ℝ) :=
        Finset.sum_le_sum fun q hq => hρ q (Finset.mem_filter.mp hq).1
      _ ≤ ((N-b).divisors.card : ℝ) := by
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ _ := hd.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le _ _))
          (by norm_num)) hCτ.le)
  change |∑ q ∈ Q, rho q * ∑ b ∈ S, if Nat.ModEq q b N then w b else 0| ≤ _
  have hswap : (∑ q ∈ Q, rho q * ∑ b ∈ S, if Nat.ModEq q b N then w b else 0) =
      ∑ b ∈ S, w b * ∑ q ∈ Q.filter (fun q => Nat.ModEq q b N), rho q := by
    simp only [Finset.sum_filter,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : Nat.ModEq q b N <;> simp [h,mul_comm]
  rw [hswap]
  calc
    _ ≤ ∑ b ∈ S, |w b * ∑ q ∈ Q.filter (fun q => Nat.ModEq q b N), rho q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ S, Cτ * (N : ℝ) ^ (1/4 : ℝ) := by
      apply Finset.sum_le_sum
      intro b hb
      rw [abs_mul]
      exact (mul_le_mul (hw b hb) (hpoint b hb) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (S.card : ℝ) * (Cτ * (N : ℝ) ^ (1/4 : ℝ)) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (C * (N : ℝ) ^ (1/2 : ℝ) * Real.log (N : ℝ)) *
        (Cτ * (N : ℝ) ^ (1/4 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (C*Cτ) * (N : ℝ) ^ (3/4 : ℝ) * Real.log (N : ℝ) := by
      rw [show (C * (N : ℝ) ^ (1/2 : ℝ) * Real.log (N : ℝ)) *
        (Cτ * (N : ℝ) ^ (1/4 : ℝ)) =
        (C*Cτ) * ((N : ℝ) ^ (1/2 : ℝ) * (N : ℝ) ^ (1/4 : ℝ)) *
          Real.log (N : ℝ) by ring,
        ← Real.rpow_add hNpos,show (1/2 : ℝ)+1/4=3/4 by norm_num]
    _ ≤ _ := by simpa only [pow_one] using hpay

end
end ImbalancedChen.P5Z.SingletonProperPowerOffcentre
