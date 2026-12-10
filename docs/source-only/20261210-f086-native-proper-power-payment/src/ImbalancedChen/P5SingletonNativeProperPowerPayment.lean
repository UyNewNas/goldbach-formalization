import ImbalancedChen.P5SingletonProperPowerPayment
import ImbalancedChen.P5ZU1011OriginalSixteenJointNearCapModulusConvolution

/-!
F086 S1: source-only until strict compile, axiom/dependency audit and kernel replay.
Bind the previously checked full counted-side proper-power payment to the
actual JOINT FULL16 native modulus coefficient. No chart-count factor,
no new analytic input. The rank-one complex product-fibre identity and
the production native trim/PP consumer are separate pending obligations.
-/

namespace ImbalancedChen.P5Z.SingletonNativeProperPowerPayment

noncomputable section
open Classical Filter
open scoped BigOperators Topology
open Part3 U1011SingletonPrimeTrimCharts SingletonProperPowerPayment
open U1011OriginalSixteenJointNearCapModulusConvolution

/-- The native support and amplitude premises are discharged by the
existing physical modulus profile, with the threshold uniform in all
mesh indices, positive rational precisions and outer masks. -/
theorem eventually_native_proper_power_paid (κ δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, ∀ eta : ℚ, 0 < eta →
      ∀ E : ℕ × ℕ → Prop,
      |∑ q ∈ modulusSupport n N eta E, sigma n N eta E q *
        ∑ b ∈ (Finset.range (N+1)).filter
          (fun b => IsPrimePow b ∧ ¬b.Prime),
        ((if Nat.ModEq q b N then
          primeTrim N κ (b : ℝ) * (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ))
          else 0) -
          (primeTrim N κ (b : ℝ) * (ArithmeticFunction.vonMangoldt b / Real.log (b : ℝ))) *
            ((if Nat.Coprime b q then (1 : ℝ) else 0) / (q.totient : ℝ)))| ≤
        δ * singularNormalization N := by
  filter_upwards [eventually_proper_power_paid κ δ hδ,
    eventually_gt_atTop (1 : ℕ)] with N hpaid hN
  intro n eta heta E
  exact hpaid (modulusSupport n N eta E) (sigma n N eta E)
    (fun q hq => ⟨(modulusSupport_profile hN heta hq).1,
      (modulusSupport_profile hN heta hq).2.2.2⟩)
    (fun q _ => sigma_abs_le_one hN heta E q)

end
end ImbalancedChen.P5Z.SingletonNativeProperPowerPayment
