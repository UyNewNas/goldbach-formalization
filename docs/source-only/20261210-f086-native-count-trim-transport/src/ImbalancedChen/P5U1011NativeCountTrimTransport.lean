import ImbalancedChen.P5ZU1011SameRhoNativePrimeMeanTransport
import ImbalancedChen.P5U1011NativeSingletonTrimPaid

/-! F086 S1: integrate the exact original count upper bound with the
already kernel-replayed native chart transfer, on the same Q, sigma and
counted-side prime. Split only the existing arbitrary positive error budget.
This does not estimate the retained signed chart sum or the density main. -/
namespace ImbalancedChen.P5Z.U1011NativeCountTrimTransport

noncomputable section
open Classical Filter
open scoped BigOperators Topology
open Part3 U1011SingletonPrimeTrimCharts
open U1011OriginalSixteenJointNearCapModulusConvolution
open U1011SameRhoNativePrimeMeanTransport U1011NativeSingletonTrimPaid

theorem eventually_original_count_upper_trim_charts
    (κ ε : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, ∀ eta : ℚ, 0 < eta → ∀ E : ℕ × ℕ → Prop,
      currentChenUpsilon10 N + currentChenUpsilon11 N E ≤
        (∑ t ∈ U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E,
          U11Adaptive.weight N t) + piMain n N eta E +
        (∑ j ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.range (Nat.log 2 N + 2)),
          primeProductSignedError 1 N N (modulusSupport n N eta E)
            (sigma n N eta E)
            (fun p => primeTrim N κ (labelledProduct p : ℝ) *
              originalDyadicChartWeight nativeCutoff 0 j p)) +
        ε * singularNormalization N := by
  filter_upwards [eventually_original_count_upper_primitivePP (ε/2) (half_pos hε),
    eventually_native_chart_transfer κ hκ hκ1 (ε/2) (half_pos hε)] with N hcount htrim
  intro n eta heta E
  have hc := hcount n eta heta E
  have ht := htrim n eta heta E
  have hweight : singletonPP n N eta E =
      primeProductSignedError 1 N N (modulusSupport n N eta E)
        (sigma n N eta E) (fun _ => 1) := rfl
  rw [← hweight] at ht
  have hh := (le_abs_self _).trans ht
  linarith only [hc, hh]

end
end ImbalancedChen.P5Z.U1011NativeCountTrimTransport
