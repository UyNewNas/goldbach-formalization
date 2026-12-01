import ImbalancedChen.P3BActualSmoothFourierInsertion

/-! A common group frequency commutes with Dirichlet convolution.
Two different group frequencies stay inside the complementary divisor sum. -/

namespace ImbalancedChen.P3BActualMellinConvolution

noncomputable section
open Finset
open scoped BigOperators ArithmeticFunction

def mellinTwist (eta : ℝ) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => f n * (n : ℂ)^(Complex.I * (eta : ℂ)), by simp⟩

theorem mellinTwist_apply (eta : ℝ) (f : ArithmeticFunction ℂ) (n : ℕ) :
    mellinTwist eta f n = f n * (n : ℂ)^(Complex.I * (eta : ℂ)) := rfl

theorem norm_mellinTwist_apply (eta : ℝ) (f : ArithmeticFunction ℂ) (n : ℕ) :
    ‖mellinTwist eta f n‖ = ‖f n‖ := by
  by_cases hn : n = 0
  · simp [hn]
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hUnit : ‖(n : ℂ)^(Complex.I * (eta : ℂ))‖ = 1 := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hpos (Complex.I * (eta : ℂ))
  rw [mellinTwist_apply, norm_mul, hUnit, mul_one]

theorem mellinTwist_one (eta : ℝ) : mellinTwist eta (1 : ArithmeticFunction ℂ) = 1 := by
  ext n
  by_cases hn : n = 1
  · subst n
    simp [mellinTwist_apply]
  · simp [mellinTwist_apply, ArithmeticFunction.one_apply, hn]

theorem mellinTwist_mul (eta : ℝ) (f g : ArithmeticFunction ℂ) :
    mellinTwist eta (f * g) = mellinTwist eta f * mellinTwist eta g := by
  ext n
  simp only [mellinTwist_apply, ArithmeticFunction.mul_apply, sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [← (Nat.mem_divisorsAntidiagonal.mp hd).1, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  ring

theorem mellinTwist_list_prod (eta : ℝ) (fs : List (ArithmeticFunction ℂ)) :
    mellinTwist eta fs.prod = (fs.map (mellinTwist eta)).prod := by
  induction fs with
  | nil => simp [mellinTwist_one]
  | cons f fs ih => simp only [List.prod_cons, List.map_cons, mellinTwist_mul, ih]

theorem mixed_mellin_convolution_apply (eta₀ eta₁ : ℝ) (f g : ArithmeticFunction ℂ) (n : ℕ) :
    (mellinTwist eta₀ f * mellinTwist eta₁ g) n =
      ∑ d ∈ n.divisorsAntidiagonal, (f d.1 * g d.2) *
        ((d.1 : ℂ)^(Complex.I * (eta₀ : ℂ)) * (d.2 : ℂ)^(Complex.I * (eta₁ : ℂ))) := by
  simp only [ArithmeticFunction.mul_apply, mellinTwist_apply]
  apply sum_congr rfl
  intro d _
  ring

end
end ImbalancedChen.P3BActualMellinConvolution
