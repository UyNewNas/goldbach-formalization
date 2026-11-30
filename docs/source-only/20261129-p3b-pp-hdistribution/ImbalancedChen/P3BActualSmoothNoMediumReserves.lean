import ImbalancedChen.P3BActualSmoothNoMediumGeometry
import ImbalancedChen.P3BActualSmoothBlockOrders

/-!
# Eventual numerical reserves for the actual two-long branch

At fixed width the two active dyadic labels give one complete scale.
One target threshold supplies the short and long power margins for every
active row of the actual chart.
-/

namespace ImbalancedChen.P3BActualSmoothNoMediumReserves

noncomputable section
open Filter
open scoped BigOperators
open Part3 P4B P3BActualSmoothChartPartition P3BActualSmoothRoughCutoff
open P3BActualSmoothNoMediumGeometry P3BActualSmoothBlockOrders
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicOccurrenceFamily
open P5Z.ActualHBDyadicProductWindow P5Z.ActualHBMediumBranchPartition
open P5Z.ActualRoughHeathBrownWords

private theorem chartScale_lt_twice_coordinate
    {b kappa width : ℝ} {N : ℕ} {j : Fin 2 → ℕ} {t : Fin 2 → Fin (N + 1)}
    (hChart : chartWeight b kappa width N j t ≠ 0) (i : Fin 2) :
    (2 : ℝ) ^ j i < 2 * ((t i).val : ℝ) := by
  unfold chartWeight at hChart
  have hProd := (mul_ne_zero_iff.mp hChart).2
  unfold originalDyadicChartWeight at hProd
  have hWindow := Finset.prod_ne_zero_iff.mp hProd i (Finset.mem_univ i)
  have hWindow' : originalDyadicWindow dyadicCutoff (j i : ℤ) ((t i).val : ℝ) ≠ 0 := by
    simpa only [zero_add] using hWindow
  have hRatio := (originalDyadicWindow_support dyadicCutoff (j i : ℤ) ((t i).val : ℝ)
    (fun s hs => smoothGateUpperStep_eq_one (by norm_num) (sub_nonneg.mpr hs))
    (fun s hs => smoothGateUpperStep_eq_zero (by norm_num) (by linarith)) hWindow').1
  rw [zpow_natCast] at hRatio
  have h := (lt_div_iff₀ (by positivity)).mp hRatio
  linarith only [h]

/-- The finite numerical reserves hold after one threshold for all active
integer tuples and both original chart labels. -/
theorem eventually_actual_smooth_chart_noMedium_reserves
    {b kappa width alpha a zeta : ℝ} (hb : 0 < b) (hwidth : 0 < width)
    (hzeta : 0 < zeta) (hshort : 18 * zeta < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - alpha) :
    ∀ᶠ N : ℕ in atTop, ∀ (j : Fin 2 → ℕ) (t : Fin 2 → Fin (N + 1)),
      chartWeight b kappa width N j t ≠ 0 →
        (∀ i : Fin 2, completeChartScale j ^ a ≤ (2 : ℝ) ^ j i) ∧
          8192 < completeChartScale j ^ (a - 18 * zeta) ∧
          8 < completeChartScale j ^ (3 * zeta / 4) := by
  have ha : 0 < a := by linarith only [hzeta, hshort]
  have halpha : 0 < alpha := ha.trans hgapExponent
  let C : ℝ := 4 * Real.exp width
  have hExp : 1 ≤ Real.exp width := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hwidth.le
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hExp]
  have hCpow : 1 ≤ C ^ a := Real.one_le_rpow hC ha.le
  have hGroupEventually := eventually_const_mul_rpow_le_rpow (2 * C ^ a) hgapExponent
  have hShortEventually : ∀ᶠ N : ℕ in atTop, 8192 < (N : ℝ) ^ (a * (a - 18 * zeta)) :=
    ((tendsto_rpow_atTop (mul_pos ha (sub_pos.mpr hshort))).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (8192 : ℝ))
  have hPositiveLong : 0 < a * (3 * zeta / 4) := by positivity
  have hLongEventually : ∀ᶠ N : ℕ in atTop, 8 < (N : ℝ) ^ (a * (3 * zeta / 4)) :=
    ((tendsto_rpow_atTop hPositiveLong).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (8 : ℝ))
  filter_upwards [hGroupEventually, hShortEventually, hLongEventually,
    eventually_ge_atTop (2 : ℕ)] with N hGroupN hShortN hLongN hN
  intro j t hChart
  let X := completeChartScale j
  let R (i : Fin 2) : ℝ := (2 : ℝ) ^ j i
  let p := primeTuplePoint N t
  have hROne (i : Fin 2) : 1 ≤ R i := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hRPos (i : Fin 2) : 0 < R i := zero_lt_one.trans_le (hROne i)
  have hLower (i : Fin 2) : R i < 2 * p i := chartScale_lt_twice_coordinate hChart i
  have hp : p ∈ positivePrimeOrthant := by
    intro i
    change 0 < p i
    linarith only [hLower i, hRPos i]
  have hProfile : smoothPrimeVariableProfile b N (manuscriptHalfProductCutoff kappa N) width p ≠ 0 := by
    unfold chartWeight at hChart
    simpa only [p, ← smoothPhysicalPairOuterRamp_eq_primeVariableProfile] using
      (mul_ne_zero_iff.mp hChart).1
  have hPrime := smoothPrimeVariableProfile_nonzero_above_rpow hb halpha hN hwidth hgap hp hProfile
  have hNReal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hProduct := smoothPrimeVariableProfile_nonzero_product_lt_exp_mul_N
    hNReal hwidth hp hProfile
  have hXNonneg : 0 ≤ X := mul_nonneg (hRPos 0).le (hRPos 1).le
  have hXUpper : X ≤ C * (N : ℝ) := by
    calc
      X ≤ (2 * p 0) * (2 * p 1) :=
        mul_le_mul (hLower 0).le (hLower 1).le (hRPos 1).le
          (mul_nonneg (by norm_num) (hp 0).le)
      _ = 4 * (p 0 * p 1) := by ring
      _ ≤ C * (N : ℝ) := by
        simpa only [C, mul_assoc] using
          mul_le_mul_of_nonneg_left hProduct.le (by norm_num : (0 : ℝ) ≤ 4)
  have hScaled (i : Fin 2) : C ^ a * (N : ℝ) ^ a ≤ R i := by
    have hHalf : C ^ a * (N : ℝ) ^ a ≤ (N : ℝ) ^ alpha / 2 :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hGroupN)
    have hRLower : (N : ℝ) ^ alpha / 2 ≤ R i :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by
        simpa only [mul_comm] using ((hPrime i).trans (chartWeight_coordinate_lt_twice_scale hChart i)).le)
    exact hHalf.trans hRLower
  have hGroup (i : Fin 2) : X ^ a ≤ R i := by
    calc
      _ ≤ (C * (N : ℝ)) ^ a := Real.rpow_le_rpow hXNonneg hXUpper ha.le
      _ = C ^ a * (N : ℝ) ^ a := Real.mul_rpow (zero_le_one.trans hC) (Nat.cast_nonneg N)
      _ ≤ _ := hScaled i
  have hLow : (N : ℝ) ^ a ≤ X := by
    calc
      _ ≤ C ^ a * (N : ℝ) ^ a :=
        le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg N) _) hCpow
      _ ≤ R 0 := hScaled 0
      _ ≤ X := le_mul_of_one_le_right (hRPos 0).le (hROne 1)
  have hPowers {d : ℝ} (hd : 0 ≤ d) : (N : ℝ) ^ (a * d) ≤ X ^ d := by
    rw [Real.rpow_mul (Nat.cast_nonneg N)]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg N) _) hLow hd
  exact ⟨hGroup, hShortN.trans_le (hPowers (sub_nonneg.mpr hshort.le)),
    hLongN.trans_le (hPowers (by positivity))⟩

/-- The concrete block-pair weight supplies both active row coefficients.
After the common threshold, its no-medium branch has exactly two long
occurrences and their roles are the original one or logarithm factors. -/
theorem eventually_active_noMedium_blockPair_has_two_long
    (K : ℕ) {b kappa width alpha a zeta : ℝ} (hb : 0 < b) (hwidth : 0 < width)
    (hzeta : 0 < zeta) (hshort : 18 * zeta < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - alpha) :
    ∀ᶠ N : ℕ in atTop, ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
      (pair : List Block × List Block) (t : Fin 2 → Fin (N + 1)),
      blockPairWeight K b kappa width N j order pair t ≠ 0 →
        let A := originalLower (completeChartScale j) zeta
        let B := originalUpper (completeChartScale j) zeta
        let bs : Fin 2 → List Block := ![pair.1, pair.2]
        firstMedium A B (pair.1 ++ pair.2) = none →
          (∀ i : Fin 2, (longBlocks B (bs i)).length = 1) ∧
          (longBlocks B (pair.1 ++ pair.2)).length = 2 ∧
          ∀ i : Fin 2, ∀ rb ∈ (roles (order i).val).zip (bs i), B < (lower rb.2 : ℝ) →
            rb.1 = .one ∨ rb.1 = .logarithm := by
  filter_upwards [eventually_actual_smooth_chart_noMedium_reserves
    hb hwidth hzeta hshort hgapExponent hgap] with N hReserves
  intro j order pair t hActive A B bs hBranch
  let coeff (i : Fin 2) (row : List Block) : ℂ := blockCoefficient (chartRoughness K j)
    ((2 * (2 : ℝ) ^ j i) ^ (1 / 3 : ℝ)) (order i).val (t i).val row
  let weighted (i : Fin 2) (row : List Block) : ℂ :=
    (((-1 : ℝ) ^ (order i).val * (Nat.choose 3 ((order i).val + 1) : ℝ) : ℝ) : ℂ) *
      coeff i row / (Real.log (t i).val : ℂ)
  change (chartWeight b kappa width N j t : ℂ) *
    (weighted 0 pair.1 * weighted 1 pair.2) ≠ 0 at hActive
  have hChartCast := (mul_ne_zero_iff.mp hActive).1
  have hChart : chartWeight b kappa width N j t ≠ 0 := by
    intro hZero
    exact hChartCast (by rw [hZero, Complex.ofReal_zero])
  have hWeighted := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hActive).2
  have hCoeff (i : Fin 2) : coeff i (bs i) ≠ 0 := by
    fin_cases i
    · change coeff 0 pair.1 ≠ 0
      intro hZero
      exact hWeighted.1 (by simp only [weighted, hZero, mul_zero, zero_div])
    · change coeff 1 pair.2 ≠ 0
      intro hZero
      exact hWeighted.2 (by simp only [weighted, hZero, mul_zero, zero_div])
  obtain ⟨hGroup, hShort, hLong⟩ := hReserves j t hChart
  exact active_projected_noMedium_has_one_long_in_each_group K j order t bs hzeta.le
    hChart hCoeff hGroup hShort hLong hBranch

end
end ImbalancedChen.P3BActualSmoothNoMediumReserves
