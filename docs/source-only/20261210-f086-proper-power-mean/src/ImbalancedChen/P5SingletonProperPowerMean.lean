import ImbalancedChen.P5SingletonProperPowerCount
import ImbalancedChen.P5U1011SingletonPrimeTrimCharts
import ImbalancedChen.TotientReciprocalBudget
import ImbalancedChen.PowerErrorBudget
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace ImbalancedChen.P5Z.SingletonProperPowerMean
noncomputable section
open Classical Filter
open scoped BigOperators Topology
open Part3 SingletonProperPowerCount U1011SingletonPrimeTrimCharts

/-- Pay the primitive mean on the entire original proper-power carrier,
including the exact centre. Only the congruence count needs a separate
zero-difference term. The same signed modulus coefficient is retained. -/
theorem eventually_proper_power_mean_paid (κ δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ → ℝ),
      Q ⊆ Finset.Icc 1 N → (∀ q ∈ Q, |rho q| ≤ 1) →
      |∑ q ∈ Q, rho q * ∑ b ∈ (Finset.range (N+1)).filter
        (fun b => IsPrimePow b ∧ ¬b.Prime),
        primeTrim N κ (b : ℝ) * (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ)) *
          ((if Nat.Coprime b q then (1 : ℝ) else 0) / (q.totient : ℝ))| ≤
        δ * singularNormalization N := by
  let C : ℝ := 4 / Real.log 2
  let D : ℝ := 4 * (1 + 1 / Real.log 2)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_powerLog_le_singularNormalization (C*D) (1/2) 2
      (by norm_num) δ hδ] with N hN hpay
  intro Q rho hQ hρ
  let S := (Finset.range (N+1)).filter (fun b => IsPrimePow b ∧ ¬b.Prime)
  let w := fun b : ℕ => primeTrim N κ (b : ℝ) * (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ))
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
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN2
  have hcard : (S.card : ℝ) ≤ C * (N : ℝ) ^ (1/2 : ℝ) * Real.log (N : ℝ) := by
    apply le_trans _ (properPowerCount_twoMul_le N hN)
    exact_mod_cast Finset.card_le_card (show S ⊆
      (Finset.range (2*N+1)).filter (fun n => IsPrimePow n ∧ ¬n.Prime) from by
      intro b hb
      have hh := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hh.1; omega),hh.2⟩)
  have hrec := sum_reciprocal_totient_subset_le_log Q N hQ
  rw [max_eq_right hN1] at hrec
  have hrec' : (∑ q ∈ Q, 1 / (q.totient : ℝ)) ≤ D * Real.log (N : ℝ) := by
    apply hrec.trans
    have hratio : 1 ≤ Real.log (N : ℝ) / Real.log 2 := (le_div_iff₀ hl2).2 (by simpa using hlog)
    dsimp [D]
    linarith only [hratio, show 4 * (1 + 1 / Real.log 2) * Real.log (N : ℝ) =
      4 * (Real.log (N : ℝ) + Real.log (N : ℝ) / Real.log 2) by ring]
  have hinner (q : ℕ) :
      |∑ b ∈ S, w b * ((if Nat.Coprime b q then (1 : ℝ) else 0) / (q.totient : ℝ))| ≤
        (S.card : ℝ) * (1 / (q.totient : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _b ∈ S, 1 / (q.totient : ℝ) := by
        apply Finset.sum_le_sum
        intro b hb
        rw [abs_mul]
        have hfrac : |(if Nat.Coprime b q then (1 : ℝ) else 0) / (q.totient : ℝ)| ≤
            1 / (q.totient : ℝ) := by
          split_ifs <;> simp [abs_of_nonneg (show 0 ≤ (q.totient : ℝ)⁻¹ by positivity)]
        exact (mul_le_mul (hw b hb) hfrac (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]
  change |∑ q ∈ Q, rho q * ∑ b ∈ S, w b *
      ((if Nat.Coprime b q then (1 : ℝ) else 0) / (q.totient : ℝ))| ≤ _
  calc
    _ ≤ ∑ q ∈ Q, |rho q * ∑ b ∈ S, w b *
      ((if Nat.Coprime b q then (1 : ℝ) else 0) / (q.totient : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Q, (S.card : ℝ) * (1 / (q.totient : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [abs_mul]
      exact (mul_le_mul (hρ q hq) (hinner q) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (S.card : ℝ) * ∑ q ∈ Q, 1 / (q.totient : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (C * (N : ℝ) ^ (1/2 : ℝ) * Real.log (N : ℝ)) * (D * Real.log (N : ℝ)) :=
      mul_le_mul hcard hrec' (by positivity) (by positivity)
    _ = (C*D) * (N : ℝ) ^ (1/2 : ℝ) * (Real.log (N : ℝ))^2 := by ring
    _ ≤ _ := hpay

end
end ImbalancedChen.P5Z.SingletonProperPowerMean
