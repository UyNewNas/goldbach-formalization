import ImbalancedChen.P5SingletonProperPowerFibre
import ImbalancedChen.P5SingletonNativeProperPowerPayment

/-!
F086 S1: SOURCE_ONLY; both imported candidates require acceptance first.
Pay the literal labelled rank-one residual in the original complex
primeProductSignedError_eq_vonMangoldt_sub_properPower decomposition.
The real sum is exactly the already paid full proper-power discrepancy,
on the same inclusive cap and native joint coefficient.
No new analytic estimate, chart multiplier, or scope extension.
-/
namespace ImbalancedChen.P5Z.SingletonNativeLabelledProperPower

noncomputable section
open Classical Filter
open scoped BigOperators Topology
open Part3 U1011SingletonPrimeTrimCharts
open U1011OriginalSixteenJointNearCapModulusConvolution
open SingletonProperPowerFibre SingletonNativeProperPowerPayment

theorem eventually_native_labelledProperPowerResidual_paid
    (κ δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, ∀ eta : ℚ, 0 < eta →
      ∀ E : ℕ × ℕ → Prop,
      ‖finiteProductSignedError (Finset.range (N+1))
        (modulusSupport n N eta E) N
        (fun q => (sigma n N eta E q : ℂ))
        (labelledProperPowerResidual 1 N
          (fun p => primeTrim N κ (labelledProduct p : ℝ)))‖ ≤
        δ * singularNormalization N := by
  filter_upwards [eventually_native_proper_power_paid κ δ hδ] with N hpaid
  intro n eta heta E
  have heq :
      finiteProductSignedError (Finset.range (N+1))
        (modulusSupport n N eta E) N
        (fun q => (sigma n N eta E q : ℂ))
        (labelledProperPowerResidual 1 N
          (fun p => primeTrim N κ (labelledProduct p : ℝ))) =
      ((∑ q ∈ modulusSupport n N eta E, sigma n N eta E q *
        ∑ b ∈ (Finset.range (N+1)).filter
          (fun b => IsPrimePow b ∧ ¬b.Prime),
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
        Complex.ofReal_mul, Complex.ofReal_div]
        <;> split_ifs <;> ring
    · have hp' : ¬ properPrimePower b := hp
      simp [hp, hp']
  rw [heq]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs]
  exact hpaid n eta heta E

end
end ImbalancedChen.P5Z.SingletonNativeLabelledProperPower
