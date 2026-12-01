import ImbalancedChen.P3BActualMellinConvolution
import ImbalancedChen.Part3SignedModulusPayment

/-! A short word of normalized factors, with separate group frequencies,
has the pointwise divisor order required of the medium complement. -/

namespace ImbalancedChen.P3BActualComplementaryCoefficientNorm

noncomputable section
open Finset
open scoped BigOperators ArithmeticFunction
open P3BActualMellinConvolution Part3.SignedModulusPayment

theorem norm_dirichlet_word_le_divisor_power (fs : List (ArithmeticFunction ℂ))
    (hNorm : ∀ f ∈ fs, ∀ n : ℕ, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖fs.prod n‖ ≤ (n.divisors.card : ℝ)^fs.length := by
  induction fs generalizing n with
  | nil =>
    by_cases hn : n = 1 <;> simp [ArithmeticFunction.one_apply, hn]
  | cons f fs ih =>
    by_cases hn : n = 0
    · subst n
      simp
    have hTail (g : ArithmeticFunction ℂ) (hg : g ∈ fs) (d : ℕ) : ‖g d‖ ≤ 1 :=
      hNorm g (List.mem_cons_of_mem _ hg) d
    have hDiv : n.divisorsAntidiagonal.card = n.divisors.card := by
      rw [← Nat.map_div_right_divisors]
      exact card_map _
    rw [List.prod_cons, ArithmeticFunction.mul_apply, List.length_cons]
    calc
      _ ≤ ∑ d ∈ n.divisorsAntidiagonal, ‖f d.1 * fs.prod d.2‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ n.divisorsAntidiagonal, (n.divisors.card : ℝ)^fs.length := by
        apply sum_le_sum
        intro d hd
        have hdvd : d.2 ∣ n := ⟨d.1, by
          rw [mul_comm]
          exact (Nat.mem_divisorsAntidiagonal.mp hd).1.symm⟩
        have hCard : (d.2.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
          exact_mod_cast card_divisors_le_of_dvd hn hdvd
        rw [norm_mul]
        calc
          _ ≤ 1 * (d.2.divisors.card : ℝ)^fs.length :=
            mul_le_mul (hNorm f (by simp) d.1) (ih hTail d.2) (norm_nonneg _) zero_le_one
          _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hCard _
      _ = _ := by rw [sum_const, nsmul_eq_mul, hDiv, pow_succ, mul_comm]

theorem norm_mixed_word_convolution_le_divisor_power
    (eta₀ eta₁ : ℝ) (fs gs : List (ArithmeticFunction ℂ))
    (hF : ∀ f ∈ fs, ∀ n : ℕ, ‖f n‖ ≤ 1) (hG : ∀ g ∈ gs, ∀ n : ℕ, ‖g n‖ ≤ 1) (n : ℕ) :
    ‖(mellinTwist eta₀ fs.prod * mellinTwist eta₁ gs.prod) n‖ ≤
      (n.divisors.card : ℝ)^(fs.length + gs.length) := by
  let words := fs.map (mellinTwist eta₀) ++ gs.map (mellinTwist eta₁)
  have hWord (f : ArithmeticFunction ℂ) (hf : f ∈ words) (m : ℕ) : ‖f m‖ ≤ 1 := by
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
      rw [norm_mellinTwist_apply]
      exact hF f' hf' m
    · obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
      rw [norm_mellinTwist_apply]
      exact hG f' hf' m
  simpa only [words, List.prod_append, List.length_append, List.length_map, ← mellinTwist_list_prod] using
    norm_dirichlet_word_le_divisor_power words hWord n

end
end ImbalancedChen.P3BActualComplementaryCoefficientNorm
