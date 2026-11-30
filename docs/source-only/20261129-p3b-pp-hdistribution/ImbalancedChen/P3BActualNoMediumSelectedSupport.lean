import ImbalancedChen.P3BActualSmoothNoMediumReserves
import ImbalancedChen.P3BActualNoMediumShortSupport

/-!
# Fixed long indices and complementary support for an occupied block pair

One nonzero value of the block-pair weight licenses the fixed row geometry.
The chosen indices apply to every complementary coefficient of that pair.
-/

namespace ImbalancedChen.P3BActualNoMediumSelectedSupport

noncomputable section
open Filter
open scoped ArithmeticFunction
open Part3 P4B P3BActualSmoothBlockOrders P3BActualSmoothRoughCutoff
open P3BActualHBSelectedOccurrence P3BActualNoMediumShortSupport
open P3BActualSmoothNoMediumGeometry P3BActualSmoothNoMediumReserves
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicOccurrenceFamily P5Z.ActualHBDyadicProductWindow
open P5Z.ActualHBMediumBranchPartition

private theorem exists_long_index_of_length_one
    {B : ℝ} (row : List Block) (hOne : (longBlocks B row).length = 1) :
    ∃ i : Fin row.length, B < (lower (row[i.val]'i.isLt) : ℝ) := by
  have hPos : 0 < (longBlocks B row).length := by omega
  let b := (longBlocks B row)[0]'hPos
  have hMem : b ∈ longBlocks B row := List.getElem_mem hPos
  unfold longBlocks at hMem
  obtain ⟨hRow, hLong⟩ := List.mem_filter.mp hMem
  obtain ⟨i, hi, hIndex⟩ := List.getElem_of_mem hRow
  refine ⟨⟨i, hi⟩, ?_⟩
  change B < (lower (row[i]'hi) : ℝ)
  rw [hIndex]
  exact of_decide_eq_true hLong

/-- One occupancy witness selects two original long indices before either
complementary argument is chosen. All other positions are short, and any
two nonzero complementary coefficients have the stated joint support. -/
theorem eventually_occupied_noMedium_blockPair_selected_short_support
    (K : ℕ) {b kappa width alpha a zeta : ℝ} (hb : 0 < b) (hwidth : 0 < width)
    (hzeta : 0 < zeta) (hshort : 18 * zeta < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - alpha) :
    ∀ᶠ N : ℕ in atTop, ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
      (pair : List Block × List Block), pair ∈ blockPairBank N order →
      (∃ t : Fin 2 → Fin (N + 1), blockPairWeight K b kappa width N j order pair t ≠ 0) →
        let A := originalLower (completeChartScale j) zeta
        let B := originalUpper (completeChartScale j) zeta
        let z := chartRoughness K j
        let y (i : Fin 2) := (2 * (2 : ℝ) ^ j i) ^ (1 / 3 : ℝ)
        firstMedium A B (pair.1 ++ pair.2) = none →
        ∃ (i₀ : Fin pair.1.length) (i₁ : Fin pair.2.length),
          B < (lower (pair.1[i₀.val]'i₀.isLt) : ℝ) ∧
          B < (lower (pair.2[i₁.val]'i₁.isLt) : ℝ) ∧
          (∀ k (hk : k < pair.1.length), k ≠ i₀.val → (lower (pair.1[k]'hk) : ℝ) < A) ∧
          (∀ k (hk : k < pair.2.length), k ≠ i₁.val → (lower (pair.2[k]'hk) : ℝ) < A) ∧
          ∀ n₀ n₁ : ℕ,
            ((occurrenceFactors z (y 0) (roles (order 0).val) pair.1).eraseIdx i₀.val).prod n₀ ≠ 0 →
            ((occurrenceFactors z (y 1) (roles (order 1).val) pair.2).eraseIdx i₁.val).prod n₁ ≠ 0 →
              0 < n₀ ∧ 0 < n₁ ∧ ((n₀ * n₁ : ℕ) : ℝ) ≤ (2 * A) ^ (10 : ℕ) := by
  filter_upwards [eventually_active_noMedium_blockPair_has_two_long K
    hb hwidth hzeta hshort hgapExponent hgap] with N hGeometry
  intro j order pair hBank hOccupied A B z y hBranch
  obtain ⟨t, ht⟩ := hOccupied
  have hLongs := hGeometry j order pair t ht hBranch
  have hOne₀ : (longBlocks B pair.1).length = 1 := hLongs.1 0
  have hOne₁ : (longBlocks B pair.2).length = 1 := hLongs.1 1
  obtain ⟨i₀, hLong₀⟩ := exists_long_index_of_length_one pair.1 hOne₀
  obtain ⟨i₁, hLong₁⟩ := exists_long_index_of_length_one pair.2 hOne₁
  have hNone := firstMedium_none.mp hBranch
  have hBranch₀ : firstMedium A B pair.1 = none :=
    firstMedium_none.mpr fun c hc => hNone c (List.mem_append.mpr (Or.inl hc))
  have hBranch₁ : firstMedium A B pair.2 = none :=
    firstMedium_none.mpr fun c hc => hNone c (List.mem_append.mpr (Or.inr hc))
  have hShort₀ := remaining_indices_short_of_noMedium pair.1 i₀ hBranch₀ hOne₀ hLong₀
  have hShort₁ := remaining_indices_short_of_noMedium pair.2 i₁ hBranch₁ hOne₁ hLong₁
  refine ⟨i₀, i₁, hLong₀, hLong₁, hShort₀, hShort₁, ?_⟩
  unfold blockPairBank at hBank
  obtain ⟨hBank₀, hBank₁⟩ := Finset.mem_product.mp hBank
  have hLen₀ := (blockWords_spec N _ pair.1 hBank₀).1
  have hLen₁ := (blockWords_spec N _ pair.2 hBank₁).1
  have hROne (i : Fin 2) : (1 : ℝ) ≤ (2 : ℝ) ^ j i := one_le_pow₀ (by norm_num)
  have hX : 1 ≤ completeChartScale j := one_le_mul_of_one_le_of_one_le (hROne 0) (hROne 1)
  have hA : 1 ≤ A := Real.one_le_rpow hX (by positivity)
  intro n₀ n₁ hn₀ hn₁
  exact erasedOrderPair_positive_le_short_product z (y 0) (y 1) (order 0) (order 1)
    pair.1 pair.2 hLen₀ hLen₁ i₀ i₁ hA hShort₀ hShort₁ hn₀ hn₁

end
end ImbalancedChen.P3BActualNoMediumSelectedSupport
