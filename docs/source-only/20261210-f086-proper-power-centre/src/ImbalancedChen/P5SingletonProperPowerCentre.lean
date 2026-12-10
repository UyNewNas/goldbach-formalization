import ImbalancedChen.P5U1011SingletonPrimeTrimCharts
import ImbalancedChen.PowerErrorBudget
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace ImbalancedChen.P5Z.SingletonProperPowerCentre
noncomputable section
open Classical Filter
open scoped BigOperators Topology
open Part3 U1011SingletonPrimeTrimCharts

/-- The actual rank-one central congruence term, with the native FULL16
support exponent 153/256. At b=N every modulus satisfies the congruence.
The mean at the centre has already been included in the full mean term.
The support and amplitude premises are the existing native profile,
not additional terminal assumptions. -/
theorem eventually_proper_power_centre_paid (κ δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : Finset ℕ) (rho : ℕ → ℝ),
      (∀ q ∈ Q, 0 < q ∧ (q : ℝ) < (N : ℝ) ^ (153/256 : ℝ)) →
      (∀ q ∈ Q, |rho q| ≤ 1) →
      |∑ q ∈ Q, rho q * (if IsPrimePow N ∧ ¬N.Prime then
        primeTrim N κ (N : ℝ) * (ArithmeticFunction.vonMangoldt N / Real.log (N : ℝ))
        else 0)| ≤ δ * singularNormalization N := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_powerLog_le_singularNormalization 1 (153/256) 0
      (by norm_num) δ hδ] with N hN hpay
  intro Q rho hQ hρ
  let w := fun b : ℕ => primeTrim N κ (b : ℝ) * (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ))
  have hw (b : ℕ) (hb : IsPrimePow b) : |w b| ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg ((b : ℝ) / (N : ℝ) ^ (1-κ)-1)
    have h1 := Real.smoothTransition.le_one ((b : ℝ) / (N : ℝ) ^ (1-κ)-1)
    have hm : (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ)) ∈
        Set.Icc (0 : ℝ) 1 := by
      have hpp : IsPrimePow b := hb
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
  have hweight : |if IsPrimePow N ∧ ¬N.Prime then w N else 0| ≤ 1 := by
    split_ifs with h
    · exact hw N h.1
    · norm_num
  let T := (N : ℝ) ^ (153/256 : ℝ)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hsub : Q ⊆ Finset.Icc 1 ⌊T⌋₊ := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨(hQ q hq).1, Nat.le_floor (hQ q hq).2.le⟩
  have hcard : (Q.card : ℝ) ≤ T := by
    have h := Finset.card_le_card hsub
    have h' : Q.card ≤ ⌊T⌋₊ := by simpa using h
    exact (Nat.cast_le.mpr h').trans (Nat.floor_le hT)
  change |∑ q ∈ Q, rho q * (if IsPrimePow N ∧ ¬N.Prime then w N else 0)| ≤ _
  calc
    _ ≤ ∑ q ∈ Q, |rho q * (if IsPrimePow N ∧ ¬N.Prime then w N else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ Q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [abs_mul]
      exact (mul_le_mul (hρ q hq) hweight (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (Q.card : ℝ) := by simp
    _ ≤ T := hcard
    _ ≤ _ := by simpa only [T,one_mul,pow_zero,mul_one] using hpay

end
end ImbalancedChen.P5Z.SingletonProperPowerCentre
