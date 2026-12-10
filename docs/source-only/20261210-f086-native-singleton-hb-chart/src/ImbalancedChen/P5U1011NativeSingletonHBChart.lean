import ImbalancedChen.P5U1011NativeCountVonMangoldtTransport
import ImbalancedChen.Part3LabelledHeathBrown

/-! F086 S1: exact HB order expansion on the actual retained singleton
dyadic chart, at its ORIGINAL physical scale 2^(j i).
No rough mask is added to the counted prime, and no estimate or chart
multiplicity bound is claimed. The same native modulus and signed rho
are preserved in every order. -/
namespace ImbalancedChen.P5Z.U1011NativeSingletonHBChart

noncomputable section
open Classical
open scoped BigOperators
open Part3 U1011SingletonPrimeTrimCharts
open U1011OriginalSixteenJointNearCapModulusConvolution

theorem native_chart_vonMangoldt_eq_heathBrownOrders
    (n N : ℕ) (eta : ℚ) (E : ℕ × ℕ → Prop) (κ : ℝ)
    (j : Fin 1 → ℕ) :
    let W : (Fin 1 → Fin (N + 1)) → ℝ :=
      fun p => primeTrim N κ (labelledProduct p : ℝ) *
        originalDyadicChartWeight nativeCutoff 0 j p
    finiteProductSignedError (Finset.range (N+1))
      (modulusSupport n N eta E) N
      (fun q => (sigma n N eta E q : ℂ))
      (labelledVonMangoldtProductMass 1 N W) =
    ∑ a : Fin 1 → Fin 3, finiteProductSignedError (Finset.range (N+1))
      (modulusSupport n N eta E) N
      (fun q => (sigma n N eta E q : ℂ))
      (labelledHeathBrownOrderMass 1 N (fun i => (2 : ℝ) ^ (j i)) W a) := by
  dsimp only
  let W : (Fin 1 → Fin (N + 1)) → ℝ :=
    fun p => primeTrim N κ (labelledProduct p : ℝ) *
      originalDyadicChartWeight nativeCutoff 0 j p
  let R : Fin 1 → ℝ := fun i => (2 : ℝ) ^ (j i)
  have hR : ∀ i, 0 ≤ R i := by intro i; dsimp [R]; positivity
  have hW : ∀ t, W t ≠ 0 → ∀ i : Fin 1, ((t i).val : ℝ) ≤ 2 * R i := by
    intro t ht i
    have hchart : originalDyadicChartWeight nativeCutoff 0 j t ≠ 0 := by
      intro hz
      apply ht
      simp [W, hz]
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    have hwin : originalDyadicWindow nativeCutoff (j 0 : ℤ) ((t 0).val : ℝ) ≠ 0 := by
      simpa only [originalDyadicChartWeight, Fin.prod_univ_one, zero_add] using hchart
    have hs := originalDyadicWindow_support nativeCutoff (j 0 : ℤ) ((t 0).val : ℝ)
      (fun s hs => Real.smoothTransition.one_of_one_le (by linarith))
      (fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith)) hwin
    have hb : ((t 0).val : ℝ) / (2 : ℝ) ^ (j 0) < 2 := by
      simpa only [zpow_natCast] using hs.2
    exact ((div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ (j 0))).mp hb).le
  change finiteProductSignedError _ _ _ _ (labelledVonMangoldtProductMass 1 N W) =
    ∑ a : Fin 1 → Fin 3, finiteProductSignedError _ _ _ _
      (labelledHeathBrownOrderMass 1 N R W a)
  unfold finiteProductSignedError
  simp_rw [labelledVonMangoldtProductMass_eq_sum_heathBrownOrders 1 N R W hR hW,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm (s := Finset.range (N+1)), Finset.mul_sum]

end
end ImbalancedChen.P5Z.U1011NativeSingletonHBChart
