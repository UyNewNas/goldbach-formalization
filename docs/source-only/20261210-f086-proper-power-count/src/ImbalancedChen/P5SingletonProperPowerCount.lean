import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace ImbalancedChen.P5Z.SingletonProperPowerCount
noncomputable section
open scoped Classical BigOperators

theorem properPowerCount_le (Y : ℕ) :
    ((Finset.range (Y + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤
      Nat.sqrt Y * Nat.log 2 Y := by
  let A := (Finset.Icc 1 (Nat.sqrt Y)).product (Finset.Icc 2 (Nat.log 2 Y))
  have hsub : ((Finset.range (Y + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)) ⊆
      A.image (fun a : ℕ × ℕ => a.1 ^ a.2) := by
    intro n hn
    obtain ⟨hnY, hpp, hnp⟩ := Finset.mem_filter.mp hn
    have hnY' := Nat.le_of_lt_succ (Finset.mem_range.mp hnY)
    obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hj1 : j ≠ 1 := by
      rintro rfl
      exact hnp (by simpa only [pow_one] using hp)
    have hj2 : 2 ≤ j := by omega
    have hsqrt : p ≤ Nat.sqrt Y :=
      Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hp.pos hj2).trans hnY')
    have hlog : j ≤ Nat.log 2 Y :=
      Nat.le_log_of_pow_le Nat.one_lt_two ((Nat.pow_le_pow_left hp.two_le j).trans hnY')
    exact Finset.mem_image.mpr ⟨(p, j),
      Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hsqrt⟩,
          Finset.mem_Icc.mpr ⟨hj2, hlog⟩⟩, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  dsimp only [A]
  rw [Finset.product_eq_sprod, Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.mul_le_mul_left _ (by omega)

theorem properPowerCount_twoMul_le (N : ℕ) (hN : 2 ≤ N) :
    (((Finset.range (2 * N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) ≤
      (4 / Real.log 2) * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hsqrt : (Nat.sqrt (2 * N) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ Real.sqrt ((2 * N : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
      _ = Real.sqrt (2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Real.sqrt_le_iff).mpr (by norm_num)) (Real.rpow_nonneg hNpos.le _)
  have hpow : (2 : ℝ) ^ Nat.log 2 (2 * N) ≤ (2 : ℝ) * N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * N ≠ 0)
  have hl := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
  rw [Real.log_pow, Real.log_mul (by norm_num) hNpos.ne'] at hl
  have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hN2
  have hlog : (Nat.log 2 (2 * N) : ℝ) ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
    calc
      _ ≤ (2 * Real.log (N : ℝ)) / Real.log 2 := by
        apply (le_div_iff₀ hlog2).mpr
        linarith only [hl, hle]
      _ = _ := by ring
  have hc : (((Finset.range (2 * N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ)
      ≤ (Nat.sqrt (2 * N) : ℝ) * (Nat.log 2 (2 * N) : ℝ) := by
    exact_mod_cast properPowerCount_le (2 * N)
  calc
    _ ≤ _ := hc
    _ ≤ (2 * (N : ℝ) ^ (1 / 2 : ℝ)) * ((2 / Real.log 2) * Real.log (N : ℝ)) :=
      mul_le_mul hsqrt hlog (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

end
end ImbalancedChen.P5Z.SingletonProperPowerCount
