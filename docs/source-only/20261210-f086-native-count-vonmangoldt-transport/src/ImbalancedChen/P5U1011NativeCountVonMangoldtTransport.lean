import ImbalancedChen.P5ZU1011SameRhoNativePrimeMeanTransport
import ImbalancedChen.P5U1011NativeSingletonTrimPaid
import ImbalancedChen.P5SingletonNativeLabelledProperPower

/-! F086 S1, exact native rank-one analytic invoice. Pay primitive corrections,
the low prime trim and the aggregate proper-power residual once each.
Keep the same full native Q, sigma, inclusive source cap and primitive kernel.
The retained normalized von Mangoldt error is NOT estimated here. -/
namespace ImbalancedChen.P5Z.U1011NativeCountVonMangoldtTransport

noncomputable section
open Classical Filter
open scoped BigOperators Topology
open Part3 U1011SingletonPrimeTrimCharts
open U1011OriginalSixteenJointNearCapModulusConvolution
open U1011SameRhoNativePrimeMeanTransport U1011NativeSingletonTrimPaid
open SingletonNativeLabelledProperPower

theorem eventually_original_count_upper_trim_vonMangoldt
    (κ ε : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, ∀ eta : ℚ, 0 < eta → ∀ E : ℕ × ℕ → Prop,
      currentChenUpsilon10 N + currentChenUpsilon11 N E ≤
        (∑ t ∈ U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E,
          U11Adaptive.weight N t) + piMain n N eta E +
        (finiteProductSignedError (Finset.range (N+1))
          (modulusSupport n N eta E) N
          (fun q => (sigma n N eta E q : ℂ))
          (labelledVonMangoldtProductMass 1 N
            (fun p => primeTrim N κ (labelledProduct p : ℝ)))).re +
        ε * singularNormalization N := by
  have hthird : 0 < ε / 3 := by positivity
  filter_upwards [eventually_original_count_upper_primitivePP (ε/3) hthird,
    eventually_native_trim_paid κ hκ hκ1 (ε/3) hthird,
    eventually_native_labelledProperPowerResidual_paid κ (ε/3) hthird]
    with N hcount htrim hpower
  intro n eta heta E
  let Q := modulusSupport n N eta E
  let rho := sigma n N eta E
  let W : (Fin 1 → Fin (N + 1)) → ℝ :=
    fun p => primeTrim N κ (labelledProduct p : ℝ)
  have hB : ∀ t ∈ labelledPrimeTuples 1 N, W t ≠ 0 →
      labelledProduct t ∈ Finset.range (N+1) := by
    intro t _ _
    rw [P5S1SingletonPP.labelledProduct_singleton]
    exact Finset.mem_range.mpr (t 0).isLt
  have hsplit : singletonPP n N eta E =
      primeProductSignedError 1 N N Q rho W +
        primeProductSignedError 1 N N Q rho
          (fun p => 1 - primeTrim N κ (labelledProduct p : ℝ)) := by
    change primeProductSignedError 1 N N Q rho (fun _ => 1) = _
    unfold primeProductSignedError
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    dsimp [W]
    ring
  have hdecomp := primeProductSignedError_eq_vonMangoldt_sub_properPower
    1 N N Q (Finset.range (N+1)) rho W hB
  have hre := congrArg Complex.re hdecomp
  simp only [Complex.ofReal_re, Complex.sub_re] at hre
  have hc := hcount n eta heta E
  have ht := (le_abs_self _).trans (htrim n eta heta E)
  have hp := hpower n eta heta E
  have hres : -(finiteProductSignedError (Finset.range (N+1)) Q N
      (fun q => (rho q : ℂ)) (labelledProperPowerResidual 1 N W)).re ≤
      (ε/3) * singularNormalization N :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hp)
  change _ ≤ _ + _ + (finiteProductSignedError (Finset.range (N+1)) Q N
    (fun q => (rho q : ℂ)) (labelledVonMangoldtProductMass 1 N W)).re +
      ε * singularNormalization N
  change primeProductSignedError 1 N N Q rho
    (fun p => 1 - primeTrim N κ (labelledProduct p : ℝ)) ≤
      (ε/3) * singularNormalization N at ht
  rw [hsplit] at hc
  linarith only [hc, ht, hre, hres]

end
end ImbalancedChen.P5Z.U1011NativeCountVonMangoldtTransport
