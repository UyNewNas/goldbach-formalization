import ImbalancedChen.P3BActualSmoothRoughCutoff
import ImbalancedChen.P5OriginalHBMediumChartReserves

/-!
# The two long occurrences on an actual projected chart

The absence of a medium block is tested on the concatenation of the two
actual role words. Each word has a long occurrence, and their shared physical
product bound permits exactly two in total.
-/

namespace ImbalancedChen.P3BActualSmoothNoMediumGeometry

noncomputable section
open scoped BigOperators
open Part3 P4B P3BActualSmoothChartPartition P3BActualSmoothRoughCutoff
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicOccurrenceFamily
open P5Z.ActualHBDyadicProductWindow P5Z.ActualHBMediumBranchPartition
open P5Z.ActualRoughHeathBrownWords P5Z.OriginalHBMediumChartReserves

/-- The original complete dyadic scale uses both group labels. -/
def completeChartScale (j : Fin 2 → ℕ) : ℝ :=
  (2 : ℝ) ^ j 0 * (2 : ℝ) ^ j 1

private theorem scale_lt_twice_coordinate_of_chartWeight_ne_zero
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

/-- On a nonzero projected chart row with no medium occurrence, each actual
Heath–Brown word has exactly one long occurrence. The complete product gives
the bound on the concatenation. Both long roles come from an integer one
factor or the original logarithm factor. -/
theorem active_projected_noMedium_has_one_long_in_each_group
    (K : ℕ) {b kappa width a zeta : ℝ} {N : ℕ}
    (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (t : Fin 2 → Fin (N + 1))
    (bs : Fin 2 → List Block) (hzeta : 0 ≤ zeta)
    (hChart : chartWeight b kappa width N j t ≠ 0)
    (hActive : ∀ i : Fin 2, blockCoefficient (chartRoughness K j)
      ((2 * (2 : ℝ) ^ j i) ^ (1 / 3 : ℝ)) (order i).val (t i).val (bs i) ≠ 0)
    (hGroup : ∀ i : Fin 2, completeChartScale j ^ a ≤ (2 : ℝ) ^ j i)
    (hShortGrowth : 8192 < completeChartScale j ^ (a - 18 * zeta))
    (hLongGrowth : 8 < completeChartScale j ^ (3 * zeta / 4)) :
    let A := originalLower (completeChartScale j) zeta
    let B := originalUpper (completeChartScale j) zeta
    firstMedium A B (bs 0 ++ bs 1) = none →
      (∀ i : Fin 2, (longBlocks B (bs i)).length = 1) ∧
      (longBlocks B (bs 0 ++ bs 1)).length = 2 ∧
      ∀ i : Fin 2, ∀ rb ∈ (roles (order i).val).zip (bs i), B < (lower rb.2 : ℝ) →
        rb.1 = .one ∨ rb.1 = .logarithm := by
  intro A B hBranch
  let X := completeChartScale j
  let R (i : Fin 2) : ℝ := (2 : ℝ) ^ j i
  let y (i : Fin 2) : ℝ := (2 * R i) ^ (1 / 3 : ℝ)
  have hROne (i : Fin 2) : 1 ≤ R i := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hRPos (i : Fin 2) : 0 < R i := zero_lt_one.trans_le (hROne i)
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le (hROne 0) (hROne 1)
  have hXPos : 0 < X := zero_lt_one.trans_le hX
  have hRUpper (i : Fin 2) : R i ≤ X := by
    change R i ≤ R 0 * R 1
    fin_cases i
    · exact le_mul_of_one_le_right (hRPos 0).le (hROne 1)
    · exact le_mul_of_one_le_left (hRPos 1).le (hROne 0)
  have hCoordUpper (i : Fin 2) : ((t i).val : ℝ) < 2 * R i :=
    chartWeight_coordinate_lt_twice_scale hChart i
  have hCoordLower (i : Fin 2) : R i / 128 ≤ ((t i).val : ℝ) := by
    have h := scale_lt_twice_coordinate_of_chartWeight_ne_zero hChart i
    linarith only [h, (Nat.cast_nonneg (t i).val : (0 : ℝ) ≤ (t i).val)]
  have hz : 0 ≤ chartRoughness K j := by
    unfold chartRoughness roughChartCutoff chartXplus
    positivity
  have hy (i : Fin 2) : 0 ≤ y i :=
    Real.rpow_nonneg (mul_nonneg (by norm_num) (hRPos i).le) _
  have hCube (i : Fin 2) : y i ^ (3 : ℕ) = 2 * R i := by
    have hBase : 0 ≤ 2 * R i := mul_nonneg (by norm_num) (hRPos i).le
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBase]
    norm_num
  have hEachBranch (i : Fin 2) : firstMedium A B (bs i) = none := by
    apply firstMedium_none.mpr
    intro c hc
    apply (firstMedium_none.mp hBranch) c
    fin_cases i
    · exact List.mem_append.mpr (Or.inl hc)
    · exact List.mem_append.mpr (Or.inr hc)
  have hEach (i : Fin 2) :
      ((longBlocks B (bs i)).length = 1 ∨ (longBlocks B (bs i)).length = 2) ∧
        (∀ rb ∈ (roles (order i).val).zip (bs i), B < (lower rb.2 : ℝ) →
          rb.1 = .one ∨ rb.1 = .logarithm) := by
    have hR4 : R i ≤ 4 * X := by linarith only [hRUpper i, hX]
    have hn4 : ((t i).val : ℝ) ≤ 4 * X := by linarith only [hCoordUpper i, hRUpper i, hX]
    exact original_actual_noMedium_from_chart hz hX hzeta (by norm_num : (0 : ℝ) ≤ 4)
      (Finset.mem_range.mpr (order i).isLt) (hActive i) (hGroup i) hR4
      (hCoordLower i) hn4 (hy i) (hCube i) hShortGrowth
      (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using hLongGrowth)
      (hEachBranch i)
  have hRaw (i : Fin 2) : rawProduct (bs i) ≤ ((t i).val : ℝ) := by
    unfold rawProduct
    exact_mod_cast (actual_block_product_window hz (hActive i)).2.1
  have hRawCombined : rawProduct (bs 0 ++ bs 1) ≤ 4 * X := by
    rw [show rawProduct (bs 0 ++ bs 1) = rawProduct (bs 0) * rawProduct (bs 1) by
      simp only [rawProduct, List.map_append, List.prod_append, Nat.cast_mul]]
    calc
      _ ≤ ((t 0).val : ℝ) * ((t 1).val : ℝ) :=
        mul_le_mul (hRaw 0) (hRaw 1) (rawProduct_nonneg _) (Nat.cast_nonneg _)
      _ ≤ (2 * R 0) * (2 * R 1) :=
        mul_le_mul (hCoordUpper 0).le (hCoordUpper 1).le (Nat.cast_nonneg _)
          (mul_nonneg (by norm_num) (hRPos 0).le)
      _ = 4 * X := by change (2 * R 0) * (2 * R 1) = 4 * (R 0 * R 1); ring
  have hBCube : B ^ (3 : ℕ) = X * X ^ (3 * zeta / 4) := by
    change (X ^ (1 / 3 + zeta / 4)) ^ (3 : ℕ) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXPos.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (1 / 3 + zeta / 4) * (3 : ℝ) = 1 + 3 * zeta / 4 by ring,
      Real.rpow_add hXPos, Real.rpow_one]
  have hBOne : 1 ≤ B := Real.one_le_rpow hX (by linarith only [hzeta])
  have hComplete : rawProduct (bs 0 ++ bs 1) < B ^ (3 : ℕ) := by
    rw [hBCube]
    calc
      _ ≤ 4 * X := hRawCombined
      _ = X * 4 := mul_comm _ _
      _ < X * X ^ (3 * zeta / 4) :=
        mul_lt_mul_of_pos_left ((by norm_num : (4 : ℝ) ≤ 8).trans_lt hLongGrowth) hXPos
  have hCard := atMostTwoLong hBOne hComplete
  have hAppend : (longBlocks B (bs 0 ++ bs 1)).length =
      (longBlocks B (bs 0)).length + (longBlocks B (bs 1)).length := by
    simp only [longBlocks, List.filter_append, List.length_append]
  have hAtLeastOne (i : Fin 2) : 1 ≤ (longBlocks B (bs i)).length := by
    rcases (hEach i).1 with h | h <;> omega
  have hTotal : (longBlocks B (bs 0)).length + (longBlocks B (bs 1)).length ≤ 2 := by
    calc
      _ = (longBlocks B (bs 0 ++ bs 1)).length := hAppend.symm
      _ ≤ 2 := hCard
  have h0 := hAtLeastOne 0
  have h1 := hAtLeastOne 1
  have hLeft : (longBlocks B (bs 0)).length = 1 := by omega
  have hRight : (longBlocks B (bs 1)).length = 1 := by omega
  have hOne (i : Fin 2) : (longBlocks B (bs i)).length = 1 := by
    fin_cases i
    · exact hLeft
    · exact hRight
  exact ⟨hOne, by rw [hAppend, hOne 0, hOne 1], fun i => (hEach i).2⟩

end
end ImbalancedChen.P3BActualSmoothNoMediumGeometry
