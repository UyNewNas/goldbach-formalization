import ImbalancedChen.P5OriginalJointPresievedCentrePayment
import ImbalancedChen.P5U1011SingletonPrimeTrimCharts
import ImbalancedChen.Part3LabelledHeathBrown

/-! F086 S1. Exact same-presieved HB aggregate, reusing the two audited
native proof bodies with ONLY the physical support and coefficient changed.
No old/native coefficient equality, no roughness or distribution bound.
No need to wait for the count consumer to compile: this is an independent
finite identity on the same active presieved support. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedHBAggregate
noncomputable section
open Classical
open scoped BigOperators
open Part3 U1011SingletonPrimeTrimCharts
open OriginalJointPresievedCompiler OriginalJointPresievedCentrePayment

private theorem presieved_chart_vonMangoldt_eq_heathBrownOrders
    (n N : ℕ) (eta : ℚ) (w B : ℝ) (E : ℕ × ℕ → Prop) (κ : ℝ)
    (j : Fin 1 → ℕ) :
    let W : (Fin 1 → Fin (N + 1)) → ℝ :=
      fun p => primeTrim N κ (labelledProduct p : ℝ) *
        originalDyadicChartWeight nativeCutoff 0 j p
    finiteProductSignedError (Finset.range (N+1))
      (activeSupport n N eta w B E) N
      (fun q => (jointPresievedSigma n N eta w B E q : ℂ))
      (labelledVonMangoldtProductMass 1 N W) =
    ∑ a : Fin 1 → Fin 3, finiteProductSignedError (Finset.range (N+1))
      (activeSupport n N eta w B E) N
      (fun q => (jointPresievedSigma n N eta w B E q : ℂ))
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

theorem presieved_trim_vonMangoldt_eq_heathBrownCharts
    (n N : ℕ) (eta : ℚ) (w B : ℝ) (E : ℕ × ℕ → Prop) (κ : ℝ) :
    finiteProductSignedError (Finset.range (N+1))
      (activeSupport n N eta w B E) N
      (fun q => (jointPresievedSigma n N eta w B E q : ℂ))
      (labelledVonMangoldtProductMass 1 N
        (fun p => primeTrim N κ (labelledProduct p : ℝ))) =
      ∑ j ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.range (Nat.log 2 N + 2)),
        ∑ a : Fin 1 → Fin 3,
          finiteProductSignedError (Finset.range (N+1))
            (activeSupport n N eta w B E) N
            (fun q => (jointPresievedSigma n N eta w B E q : ℂ))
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
          (activeSupport n N eta w B E) N
          (fun q => (jointPresievedSigma n N eta w B E q : ℂ))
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
      exact presieved_chart_vonMangoldt_eq_heathBrownOrders n N eta w B E κ j

end
end ImbalancedChen.P5Z.OriginalJointPresievedHBAggregate
