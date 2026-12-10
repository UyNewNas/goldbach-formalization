import ImbalancedChen.P5SingletonProperPowerFibre

/-! F086 S1 isolated finite identity, extracted from the timed-out
presieved VM consumer. Same rank-one trim and inclusive cap; only the
already present physical support and coefficient are parameters. No
analytic estimate or new terminal scope. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedProperPowerIdentity
noncomputable section
open Classical
open scoped BigOperators
open Part3 U1011SingletonPrimeTrimCharts SingletonProperPowerFibre

theorem trim_properPowerResidual_eq_real
  (N : ℕ) (κ : ℝ) (Q : Finset ℕ) (rho : ℕ → ℝ) :
    finiteProductSignedError (Finset.range (N+1)) Q N
      (fun q => (rho q : ℂ)) (labelledProperPowerResidual 1 N
        (fun p => primeTrim N κ (labelledProduct p : ℝ))) =
    ((∑ q ∈ Q, rho q *
      ∑ b ∈ (Finset.range (N+1)).filter (fun b => IsPrimePow b ∧ ¬b.Prime),
      ((if Nat.ModEq q b N then
        primeTrim N κ (b : ℝ) * (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ))
        else 0) -
        (primeTrim N κ (b : ℝ) * (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ))) *
          ((if Nat.Coprime b q then (1 : ℝ) else 0) / (q.totient : ℝ)))) : ℂ) := by
  unfold finiteProductSignedError
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_natCast, apply_ite Complex.ofReal,
    Complex.ofReal_zero, Complex.ofReal_one]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hb
  rw [properPowerResidual_one_eq N κ b hb]
  by_cases hp : IsPrimePow b ∧ ¬b.Prime
  · have hp' : properPrimePower b := hp
    simp [hp, hp', vonMangoldtOverLog, finiteProductKernel,
      Complex.ofReal_mul, Complex.ofReal_div] <;> split_ifs <;> ring
  · have hp' : ¬ properPrimePower b := hp
    simp [hp, hp']

end
end ImbalancedChen.P5Z.OriginalJointPresievedProperPowerIdentity
