import ImbalancedChen.P3BActualSmoothFourierInsertion

/-!
# A complete-product carrier for separated smooth block modes

Enlarging the physical product carrier preserves the original weighted
signed error. On an occupied block pair the unweighted modes themselves
have support in a common linear enlargement.
-/

namespace ImbalancedChen.P3BActualSmoothCarrierWidening

noncomputable section
open Filter
open scoped BigOperators
open Part3 P4B
open P3BActualSmoothChartPartition P3BActualSmoothRoughCutoff
open P3BActualSmoothBlockOrders P3BActualSmoothFourierInsertion
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicOccurrenceFamily
open P5Z.ActualHBDyadicProductWindow P5Z.LiteralHeathBrownOccurrenceWords

def physicalCarrier (width : ℝ) (N : ℕ) : Finset ℕ :=
  Finset.Icc 1 (Nat.ceil (Real.exp width * (N : ℝ)))

def widenedCarrier (width : ℝ) (N : ℕ) : Finset ℕ :=
  Finset.Icc 1 (Nat.ceil (4096 * (Real.exp width * (N : ℝ))))

theorem physicalCarrier_subset_widenedCarrier (width : ℝ) (N : ℕ) :
    physicalCarrier width N ⊆ widenedCarrier width N := by
  intro m hm
  unfold physicalCarrier at hm
  unfold widenedCarrier
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
  refine Finset.mem_Icc.mpr ⟨hl, hu.trans (Nat.ceil_mono ?_)⟩
  have h : 0 ≤ Real.exp width * (N : ℝ) := by positivity
  linarith only [h]

theorem finiteProductSignedError_eq_of_zero_outside {B B' : Finset ℕ}
    (hBB' : B ⊆ B') (Q : Finset ℕ) (a : ℕ) (rho c : ℕ → ℂ)
    (hZero : ∀ m, m ∉ B → c m = 0) :
    finiteProductSignedError B Q a rho c = finiteProductSignedError B' Q a rho c := by
  unfold finiteProductSignedError
  apply Finset.sum_congr rfl
  intro q _
  apply congrArg (fun x : ℂ => rho q * x)
  exact Finset.sum_subset hBB' (fun m _ hm => by rw [hZero m hm, zero_mul])

private theorem chartWeight_ne_zero_geometry {b kappa width : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hwidth : 0 < width) {j : Fin 2 → ℕ} {t : Fin 2 → Fin (N + 1)}
    (hChart : chartWeight b kappa width N j t ≠ 0) :
    primeTuplePoint N t ∈ positivePrimeOrthant ∧
      smoothPrimeVariableProfile b N (manuscriptHalfProductCutoff kappa N) width
        (primeTuplePoint N t) ≠ 0 ∧
      primeTuplePoint N t 0 * primeTuplePoint N t 1 < Real.exp width * (N : ℝ) := by
  unfold chartWeight at hChart
  have hParts := mul_ne_zero_iff.mp hChart
  have hProfile : smoothPrimeVariableProfile b N (manuscriptHalfProductCutoff kappa N) width
      (primeTuplePoint N t) ≠ 0 := by
    rw [← smoothPhysicalPairOuterRamp_eq_primeVariableProfile]
    exact hParts.1
  have hPos : primeTuplePoint N t ∈ positivePrimeOrthant := by
    intro i
    change (0 : ℝ) < ((t i).val : ℝ)
    have hprod := hParts.2
    unfold originalDyadicChartWeight at hprod
    have hwin := Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
    have hne : (t i).val ≠ 0 := by
      intro hz
      exact hwin (by simp [originalDyadicWindow, hz])
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  exact ⟨hPos, hProfile,
    smoothPrimeVariableProfile_nonzero_product_lt_exp_mul_N hNreal hwidth hPos hProfile⟩

private theorem weighted_nonzero_parts {K N : ℕ} {b kappa width : ℝ}
    {j : Fin 2 → ℕ} {order : Fin 2 → Fin 3} {pair : List Block × List Block}
    {t : Fin 2 → Fin (N + 1)} (h : blockPairWeight K b kappa width N j order pair t ≠ 0) :
    chartWeight b kappa width N j t ≠ 0 ∧
      blockPairArithmeticWeight K N j order pair t ≠ 0 := by
  let z := chartRoughness K j
  let y (i : Fin 2) : ℝ := (2 * (2 : ℝ) ^ j i) ^ (1 / 3 : ℝ)
  let C₀ := orderScalar (order 0) * blockCoefficient z (y 0) (order 0).val (t 0).val pair.1
  let C₁ := orderScalar (order 1) * blockCoefficient z (y 1) (order 1).val (t 1).val pair.2
  change (chartWeight b kappa width N j t : ℂ) *
    (C₀ / (Real.log (t 0).val : ℂ) * (C₁ / (Real.log (t 1).val : ℂ))) ≠ 0 at h
  obtain ⟨hChart, hC⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hC₀, hC₁⟩ := mul_ne_zero_iff.mp hC
  refine ⟨fun hz' => hChart (by rw [hz', Complex.ofReal_zero]), ?_⟩
  change C₀ * C₁ ≠ 0
  exact mul_ne_zero (fun hz' => hC₀ (by rw [hz', zero_div]))
    (fun hz' => hC₁ (by rw [hz', zero_div]))

theorem blockPairWeight_product_mem_physicalCarrier {K N : ℕ} {b kappa width : ℝ}
    (hN : 2 ≤ N) (hwidth : 0 < width) {j : Fin 2 → ℕ} {order : Fin 2 → Fin 3}
    {pair : List Block × List Block} {t : Fin 2 → Fin (N + 1)}
    (h : blockPairWeight K b kappa width N j order pair t ≠ 0) :
    labelledProduct t ∈ physicalCarrier width N := by
  obtain ⟨hPos, _, hCap⟩ := chartWeight_ne_zero_geometry hN hwidth (weighted_nonzero_parts h).1
  have hnat (i : Fin 2) : 0 < (t i).val := by
    have hi := hPos i
    change (0 : ℝ) < ((t i).val : ℝ) at hi
    exact_mod_cast hi
  have hCap' : (labelledProduct t : ℝ) < Real.exp width * (N : ℝ) := by
    simpa only [labelledProduct, Fin.prod_univ_two, Nat.cast_mul, primeTuplePoint] using hCap
  unfold physicalCarrier
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · rw [labelledProduct, Fin.prod_univ_two]
    exact Nat.succ_le_of_lt (Nat.mul_pos (hnat 0) (hnat 1))
  · exact_mod_cast hCap'.le.trans (Nat.le_ceil (Real.exp width * (N : ℝ)))

theorem blockPairMass_eq_zero_of_notMem_physicalCarrier
    (K : ℕ) (b kappa width : ℝ) (N : ℕ) (hN : 2 ≤ N) (hwidth : 0 < width)
    (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block)
    {m : ℕ} (hm : m ∉ physicalCarrier width N) :
    blockPairMass K b kappa width N j order pair m = 0 := by
  classical
  unfold blockPairMass finiteProductMass
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : labelledProduct t = m
  · rw [if_pos ht]
    by_contra hn
    apply hm
    rw [← ht]
    exact blockPairWeight_product_mem_physicalCarrier hN hwidth hn
  · exact if_neg ht

/-- On the larger carrier the same signed weights and primitive mean
give the original weighted block error. -/
theorem blockPairSignedError_eq_widened
    (K : ℕ) (b kappa width : ℝ) (N : ℕ) (hN : 2 ≤ N) (hwidth : 0 < width)
    (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block)
    (Q : Finset ℕ) (rho : ℕ → ℂ) :
    finiteProductSignedError (physicalCarrier width N) Q N rho
        (blockPairMass K b kappa width N j order pair) =
      finiteProductSignedError (widenedCarrier width N) Q N rho
        (blockPairMass K b kappa width N j order pair) :=
  finiteProductSignedError_eq_of_zero_outside (physicalCarrier_subset_widenedCarrier width N)
    Q N rho _ (fun _ hm => blockPairMass_eq_zero_of_notMem_physicalCarrier K b kappa width
      N hN hwidth j order pair hm)

private theorem arithmetic_nonzero_rows {K N : ℕ} {j : Fin 2 → ℕ} {order : Fin 2 → Fin 3}
    {pair : List Block × List Block} {t : Fin 2 → Fin (N + 1)}
    (h : blockPairArithmeticWeight K N j order pair t ≠ 0) :
    blockCoefficient (chartRoughness K j) ((2 * (2 : ℝ) ^ j 0) ^ (1 / 3 : ℝ))
        (order 0).val (t 0).val pair.1 ≠ 0 ∧
      blockCoefficient (chartRoughness K j) ((2 * (2 : ℝ) ^ j 1) ^ (1 / 3 : ℝ))
        (order 1).val (t 1).val pair.2 ≠ 0 := by
  unfold blockPairArithmeticWeight at h
  obtain ⟨h₀, h₁⟩ := mul_ne_zero_iff.mp h
  exact ⟨(mul_ne_zero_iff.mp h₀).2, (mul_ne_zero_iff.mp h₁).2⟩

private theorem chartRoughness_nonneg (K : ℕ) (j : Fin 2 → ℕ) : 0 ≤ chartRoughness K j := by
  unfold chartRoughness roughChartCutoff chartXplus
  positivity

private theorem owned_product_le_of_nonzero_row {z y : ℝ} (hz : 0 ≤ z)
    {r : Fin 3} {u : ℕ} {blocks : List Block} {values : List ℕ}
    (h : blockCoefficient z y r.val u blocks ≠ 0) (ho : List.Forall₂ Owns blocks values) :
    0 < values.prod ∧ values.prod ≤ 64 * u := by
  have hr : r.val ∈ Finset.range 3 := Finset.mem_range.mpr r.isLt
  obtain ⟨hlen, hmin, _⟩ := actual_block_six_slot_window hz hr h
  obtain ⟨hlo, hhi⟩ := owns_product_window ho
  have hRaw : 0 < (blocks.map lower).prod := by
    apply List.prod_pos
    intro p hp
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
    exact lower_pos b
  have hpow := Nat.pow_le_pow_right (by omega : 0 < (2 : ℕ)) hlen
  norm_num only [show (2 : ℕ) ^ 6 = 64 by decide] at hpow
  exact ⟨hRaw.trans_le hlo, hhi.trans ((Nat.mul_le_mul_right _ hpow).trans
    (Nat.mul_le_mul_left 64 hmin))⟩

/-- All original assignments to the two right-closed rows have their
group products within a factor of 64 of the occupied tuple's group products. -/
theorem owned_group_products_le_of_occupied {K N : ℕ} {b kappa width : ℝ}
    {j : Fin 2 → ℕ} {order : Fin 2 → Fin 3} {pair : List Block × List Block}
    {t : Fin 2 → Fin (N + 1)} (h : blockPairWeight K b kappa width N j order pair t ≠ 0)
    {p₀ p₁ : List ℕ} (ho₀ : List.Forall₂ Owns pair.1 p₀) (ho₁ : List.Forall₂ Owns pair.2 p₁) :
    (0 < p₀.prod ∧ p₀.prod ≤ 64 * (t 0).val) ∧
      (0 < p₁.prod ∧ p₁.prod ≤ 64 * (t 1).val) := by
  obtain ⟨h₀, h₁⟩ := arithmetic_nonzero_rows (weighted_nonzero_parts h).2
  have hz := chartRoughness_nonneg K j
  exact ⟨owned_product_le_of_nonzero_row hz (r := order 0) h₀ ho₀,
    owned_product_le_of_nonzero_row hz (r := order 1) h₁ ho₁⟩

theorem owned_complete_product_mem_widenedCarrier {K N : ℕ} {b kappa width : ℝ}
    (hN : 2 ≤ N) (hwidth : 0 < width)
    {j : Fin 2 → ℕ} {order : Fin 2 → Fin 3} {pair : List Block × List Block}
    {t : Fin 2 → Fin (N + 1)} (h : blockPairWeight K b kappa width N j order pair t ≠ 0)
    {p₀ p₁ : List ℕ} (ho₀ : List.Forall₂ Owns pair.1 p₀) (ho₁ : List.Forall₂ Owns pair.2 p₁) :
    p₀.prod * p₁.prod ∈ widenedCarrier width N := by
  obtain ⟨h₀, h₁⟩ := owned_group_products_le_of_occupied h ho₀ ho₁
  obtain ⟨_, _, hCap⟩ := chartWeight_ne_zero_geometry hN hwidth (weighted_nonzero_parts h).1
  unfold widenedCarrier
  refine Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.mul_pos h₀.1 h₁.1), ?_⟩
  have hBound : ((p₀.prod * p₁.prod : ℕ) : ℝ) ≤ 4096 * (Real.exp width * (N : ℝ)) := by
    calc
      _ ≤ (((64 * (t 0).val) * (64 * (t 1).val) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul h₀.2 h₁.2
      _ = 4096 * (primeTuplePoint N t 0 * primeTuplePoint N t 1) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat, primeTuplePoint]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCap.le (by norm_num)
  exact_mod_cast hBound.trans (Nat.le_ceil (4096 * (Real.exp width * (N : ℝ))))

/-- The two original coordinate caps are eventually automatic for every
assignment to an occupied block pair. -/
theorem eventually_owned_group_products_le_target (K : ℕ) {b kappa width a : ℝ}
    (hb : 0 < b) (hwidth : 0 < width) (ha : 0 < a)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a) :
    ∀ᶠ N : ℕ in atTop, ∀ (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
      (pair : List Block × List Block) (t : Fin 2 → Fin (N + 1)),
      blockPairWeight K b kappa width N j order pair t ≠ 0 →
      ∀ (p₀ p₁ : List ℕ), List.Forall₂ Owns pair.1 p₀ → List.Forall₂ Owns pair.2 p₁ →
      p₀.prod ≤ N ∧ p₁.prod ≤ N := by
  have hScale : ∀ᶠ N : ℕ in atTop, 64 * Real.exp width ≤ (N : ℝ) ^ a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hScale, eventually_ge_atTop (2 : ℕ)] with N hNscale hN
  intro j order pair t hOcc p₀ p₁ ho₀ ho₁
  obtain ⟨hPos, hProfile, hCap⟩ := chartWeight_ne_zero_geometry hN hwidth
    (weighted_nonzero_parts hOcc).1
  have hLower := smoothPrimeVariableProfile_nonzero_above_rpow hb ha hN hwidth hgap hPos hProfile
  have hCancel (x y : ℝ) (hx : 0 ≤ x) (hy : 64 * Real.exp width ≤ y)
      (hxy : x * y ≤ Real.exp width * (N : ℝ)) : 64 * x ≤ (N : ℝ) := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos width)).mp
    calc
      Real.exp width * (64 * x) = x * (64 * Real.exp width) := by ring
      _ ≤ x * y := mul_le_mul_of_nonneg_left hy hx
      _ ≤ Real.exp width * (N : ℝ) := hxy
  have hBound₀ := hCancel (primeTuplePoint N t 0) (primeTuplePoint N t 1)
    (hPos 0).le (hNscale.trans (hLower 1).le) hCap.le
  have hBound₁ := hCancel (primeTuplePoint N t 1) (primeTuplePoint N t 0)
    (hPos 1).le (hNscale.trans (hLower 0).le) (by simpa only [mul_comm] using hCap.le)
  have hNat₀ : 64 * (t 0).val ≤ N := by
    change (64 : ℝ) * ((t 0).val : ℝ) ≤ (N : ℝ) at hBound₀
    exact_mod_cast hBound₀
  have hNat₁ : 64 * (t 1).val ≤ N := by
    change (64 : ℝ) * ((t 1).val : ℝ) ≤ (N : ℝ) at hBound₁
    exact_mod_cast hBound₁
  obtain ⟨h₀, h₁⟩ := owned_group_products_le_of_occupied hOcc ho₀ ho₁
  exact ⟨h₀.2.trans hNat₀, h₁.2.trans hNat₁⟩

theorem arithmeticWeight_product_mem_widenedCarrier {K N : ℕ} {b kappa width : ℝ}
    (hN : 2 ≤ N) (hwidth : 0 < width)
    {j : Fin 2 → ℕ} {order : Fin 2 → Fin 3} {pair : List Block × List Block}
    {w t : Fin 2 → Fin (N + 1)} (hw : blockPairWeight K b kappa width N j order pair w ≠ 0)
    (ht : blockPairArithmeticWeight K N j order pair t ≠ 0) :
    labelledProduct t ∈ widenedCarrier width N := by
  obtain ⟨h₀, h₁⟩ := arithmetic_nonzero_rows ht
  have hz := chartRoughness_nonneg K j
  obtain ⟨p₀, hp₀, _, ho₀, _, _⟩ := active_coefficient_tuple hz h₀
  obtain ⟨p₁, hp₁, _, ho₁, _, _⟩ := active_coefficient_tuple hz h₁
  have he₀ := (factorTuples_spec _ _ _ hp₀).2.1
  have he₁ := (factorTuples_spec _ _ _ hp₁).2.1
  simpa only [he₀, he₁, labelledProduct, Fin.prod_univ_two] using
    owned_complete_product_mem_widenedCarrier hN hwidth hw ho₀ ho₁

theorem blockPairAbsoluteMass_eq_zero_of_notMem_widenedCarrier
    {K N : ℕ} {b kappa width : ℝ} (hN : 2 ≤ N) (hwidth : 0 < width)
    {j : Fin 2 → ℕ} {order : Fin 2 → Fin 3} {pair : List Block × List Block}
    {w : Fin 2 → Fin (N + 1)} (hw : blockPairWeight K b kappa width N j order pair w ≠ 0)
    {m : ℕ} (hm : m ∉ widenedCarrier width N) : blockPairAbsoluteMass K N j order pair m = 0 := by
  classical
  unfold blockPairAbsoluteMass
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : labelledProduct t = m
  · rw [if_pos ht]
    apply norm_eq_zero.mpr
    by_contra hn
    apply hm
    rw [← ht]
    exact arithmeticWeight_product_mem_widenedCarrier hN hwidth hw hn
  · exact if_neg ht

theorem modeBlockMass_eq_zero_of_notMem_widenedCarrier
    {K N : ℕ} {b kappa width : ℝ} (hN : 2 ≤ N) (hwidth : 0 < width)
    {j : Fin 2 → ℕ} {order : Fin 2 → Fin 3} {pair : List Block × List Block}
    {w : Fin 2 → Fin (N + 1)} (hw : blockPairWeight K b kappa width N j order pair w ≠ 0)
    (xi : EuclideanSpace ℝ (Fin 2)) {m : ℕ} (hm : m ∉ widenedCarrier width N) :
    modeBlockMass K N j order pair xi m = 0 := by
  classical
  unfold modeBlockMass finiteProductMass
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : labelledProduct t = m
  · have hZero : blockPairArithmeticWeight K N j order pair t = 0 := by
      by_contra hn
      apply hm
      rw [← ht]
      exact arithmeticWeight_product_mem_widenedCarrier hN hwidth hw hn
    rw [if_pos ht]
    change blockPairArithmeticWeight K N j order pair t * modePhase j t xi = 0
    rw [hZero, zero_mul]
  · exact if_neg ht

end
end ImbalancedChen.P3BActualSmoothCarrierWidening
