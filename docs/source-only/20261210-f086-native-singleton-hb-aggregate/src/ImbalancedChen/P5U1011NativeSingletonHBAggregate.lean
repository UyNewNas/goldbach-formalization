import ImbalancedChen.P5U1011NativeSingletonHBChart

/-! F086 S1: assemble the retained singleton von Mangoldt mass on the
original finite dyadic carrier, including the zero and unit labels.
Apply the existing exact HB identity to every actual chart. No bound
on the signed aggregate is asserted. -/
namespace ImbalancedChen.P5Z.U1011NativeSingletonHBAggregate

noncomputable section
open Classical
open scoped BigOperators
open Part3 U1011SingletonPrimeTrimCharts
open U1011OriginalSixteenJointNearCapModulusConvolution
open U1011NativeSingletonHBChart

theorem native_trim_vonMangoldt_eq_heathBrownCharts
    (n N : ℕ) (eta : ℚ) (E : ℕ × ℕ → Prop) (κ : ℝ) :
    finiteProductSignedError (Finset.range (N+1))
      (modulusSupport n N eta E) N
      (fun q => (sigma n N eta E q : ℂ))
      (labelledVonMangoldtProductMass 1 N
        (fun p => primeTrim N κ (labelledProduct p : ℝ))) =
      ∑ j ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.range (Nat.log 2 N + 2)),
        ∑ a : Fin 1 → Fin 3,
          finiteProductSignedError (Finset.range (N+1))
            (modulusSupport n N eta E) N
            (fun q => (sigma n N eta E q : ℂ))
            (labelledHeathBrownOrderMass 1 N (fun i => (2 : ℝ) ^ (j i))
              (fun p => primeTrim N κ (labelledProduct p : ℝ) *
                originalDyadicChartWeight nativeCutoff 0 j p) a) := by
  let J := Fintype.piFinset (fun _ : Fin 1 => Finset.range (Nat.log 2 N + 2))
  let W : (Fin 1 → Fin (N+1)) → ℝ :=
    fun p => primeTrim N κ (labelledProduct p : ℝ)
  let C (j : Fin 1 → ℕ) (p : Fin 1 → Fin (N+1)) :=
    originalDyadicChartWeight nativeCutoff 0 j p
  have hcoeff (t : Fin 1 → Fin (N+1)) :
      ((W t * labelledVonMangoldtWeight t : ℝ) : ℂ) =
        ∑ j ∈ J, ((W t * C j t * labelledVonMangoldtWeight t : ℝ) : ℂ) := by
    by_cases hz : labelledVonMangoldtWeight t = 0
    · simp [hz]
    have hpos : ∀ i : Fin 1, 1 ≤ (t i).val := by
      intro i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      by_contra! h
      have hzero : (t 0).val = 0 := by omega
      apply hz
      simp [labelledVonMangoldtWeight, Fin.prod_univ_one, hzero, vonMangoldtOverLog]
    have hpartition : (∑ j ∈ J, C j t) = 1 := by
      apply originalDyadicChartWeight_sum_eq_one
      · intro s hs
        exact Real.smoothTransition.one_of_one_le (by linarith)
      · intro s hs
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
      · intro i
        have hi : (1 : ℝ) ≤ (t i).val := by exact_mod_cast hpos i
        norm_num
        linarith only [hi]
      · intro i
        have hindex : (0 : ℤ) - 1 + ((Nat.log 2 N + 2 : ℕ) : ℤ) =
            ((Nat.log 2 N + 1 : ℕ) : ℤ) := by omega
        rw [hindex, zpow_natCast, div_le_one (by positivity)]
        exact_mod_cast (Nat.le_of_lt_succ (t i).isLt).trans
          (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) N).le
    rw [← Complex.ofReal_sum, ← Finset.sum_mul, ← Finset.mul_sum, hpartition, mul_one]
  have hmass (b : ℕ) :
      labelledVonMangoldtProductMass 1 N W b =
        ∑ j ∈ J, labelledVonMangoldtProductMass 1 N (fun p => W p * C j p) b := by
    unfold labelledVonMangoldtProductMass finiteProductMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    by_cases hb : labelledProduct t = b
    · simpa only [if_pos hb] using hcoeff t
    · simp [hb]
  calc
    _ = ∑ j ∈ J, finiteProductSignedError (Finset.range (N+1))
          (modulusSupport n N eta E) N
          (fun q => (sigma n N eta E q : ℂ))
          (labelledVonMangoldtProductMass 1 N (fun p => W p * C j p)) := by
      change finiteProductSignedError _ _ _ _ (labelledVonMangoldtProductMass 1 N W) = _
      unfold finiteProductSignedError
      simp_rw [hmass, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_comm (s := Finset.range (N+1)), Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact native_chart_vonMangoldt_eq_heathBrownOrders n N eta E κ j

end
end ImbalancedChen.P5Z.U1011NativeSingletonHBAggregate
