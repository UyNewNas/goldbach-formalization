import ImbalancedChen.P5OriginalJointPresievedVM
import ImbalancedChen.P5OriginalJointPresievedHBAggregate

/-! F086 S1: the exact original joint count consumer of the retained
presieved signed HB aggregate. Both conversion providers have passed
independent kernel replay. No analytic bound is asserted here. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedHBCount
noncomputable section
open Classical Filter
open scoped BigOperators Topology
open Part3 U1011SingletonPrimeTrimCharts
open OriginalCommonBetaActualParameters OriginalJointPresievedCompiler
open OriginalJointPresievedCentrePayment
open OriginalJointPresievedVM OriginalJointPresievedHBAggregate

theorem eventually_original_joint_upper_heathBrownCharts
    (κ reserve : ℝ) (hk : 0 < κ) (hk1 : κ < 1) (hr : 0 < reserve) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, ∀ eta : ℚ, 0 < eta →
      ∀ nu epsilon : ℝ, 0 < nu → 0 < epsilon →
      epsilon < epsilonBudget n eta nu → ∀ E : ℕ × ℕ → Prop,
      let w := (N : ℝ) ^ (nu * epsilon ^ 2)
      let B := (N : ℝ) ^ (nu * epsilon)
      currentChenUpsilon10 N + currentChenUpsilon11 N E ≤
        (∑ t ∈ U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E,
          U11Adaptive.weight N t) +
        ((chenPrimePrefix N).card : ℝ) * jointDensity n N eta w B E +
        (∑ j ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.range (Nat.log 2 N + 2)),
          ∑ a : Fin 1 → Fin 3,
            finiteProductSignedError (Finset.range (N+1))
              (activeSupport n N eta w B E) N
              (fun q => (jointPresievedSigma n N eta w B E q : ℂ))
              (labelledHeathBrownOrderMass 1 N (fun i => (2 : ℝ) ^ (j i))
                (fun p => primeTrim N κ (labelledProduct p : ℝ) *
                  originalDyadicChartWeight nativeCutoff 0 j p) a)).re +
        reserve * singularNormalization N := by
  filter_upwards [eventually_original_joint_upper_trim_vonMangoldt κ reserve hk hk1 hr] with N h
  intro n eta heta nu epsilon hnu he heBudget E
  have hc := h n eta heta nu epsilon hnu he heBudget E
  dsimp only at hc ⊢
  rw [presieved_trim_vonMangoldt_eq_heathBrownCharts] at hc
  exact hc

end
end ImbalancedChen.P5Z.OriginalJointPresievedHBCount
