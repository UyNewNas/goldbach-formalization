import ImbalancedChen.P5U1011SingletonTrimAsymptotic
import ImbalancedChen.P5ZU1011OriginalSixteenJointNearCapModulusConvolution

namespace ImbalancedChen.P5Z.U1011NativeSingletonTrimPaid
noncomputable section
open Classical Filter
open scoped BigOperators Topology
open Part3 U1011SingletonPrimeTrimCharts U1011SingletonTrimAsymptotic
open U1011OriginalSixteenJointNearCapModulusConvolution

/-- Exact native joint FULL16 modulus coefficient, with the rank-one
counted prime on the other side. The threshold precedes every mesh,
positive rational precision and outer mask. All modulus support and
amplitude conditions are discharged by existing native suppliers. -/
theorem eventually_native_trim_paid (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, ∀ eta : ℚ, 0 < eta →
      ∀ E : ℕ × ℕ → Prop,
      |primeProductSignedError 1 N N (modulusSupport n N eta E)
        (sigma n N eta E) (fun p => 1-primeTrim N κ (labelledProduct p : ℝ))| ≤
        δ * singularNormalization N := by
  filter_upwards [trim_residual_paid κ hκ hκ1 δ hδ,
    eventually_gt_atTop (1 : ℕ)] with N hpaid hN
  intro n eta heta E
  have hQ : modulusSupport n N eta E ⊆ Finset.Icc 1 N := by
    intro q hq
    have hd := modulusSupport_profile hN heta hq
    have hpow : (N : ℝ) ^ (153 / 256 : ℝ) ≤ N := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ N by exact_mod_cast Nat.le_of_lt hN) theta_lt_one.le
    exact Finset.mem_Icc.mpr ⟨hd.1, by exact_mod_cast hd.2.2.2.le.trans hpow⟩
  exact hpaid _ _ hQ (fun q _ => sigma_abs_le_one hN heta E q)

/-- Direct payment at the literal rank-one native PP expression (the
native singleton weight of the constant one is definitionally this
weight). No claim that the source-only downstream transport is compiled. -/
theorem eventually_native_chart_transfer (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, ∀ eta : ℚ, 0 < eta →
      ∀ E : ℕ × ℕ → Prop,
      |primeProductSignedError 1 N N (modulusSupport n N eta E)
          (sigma n N eta E) (fun _ => 1) -
        ∑ j ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.range (Nat.log 2 N + 2)),
          primeProductSignedError 1 N N (modulusSupport n N eta E)
            (sigma n N eta E)
            (fun p => primeTrim N κ (labelledProduct p : ℝ) *
              originalDyadicChartWeight nativeCutoff 0 j p)| ≤
        δ * singularNormalization N := by
  filter_upwards [eventually_native_trim_paid κ hκ hκ1 δ hδ] with N hN
  intro n eta heta E
  rw [singletonPP_eq_trim_charts_add_residual, add_sub_cancel_left]
  exact hN n eta heta E

end
end ImbalancedChen.P5Z.U1011NativeSingletonTrimPaid
