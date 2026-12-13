import ImbalancedChen.CurrentChenUpsilon1011JointOverlapFiniteMean
import ImbalancedChen.PowerErrorBudget

/-! F086 V4: retain the unit quotient on the literal joint selector.
This is a global unit-face budget, not a local marked-family defect. -/
namespace ImbalancedChen.P5U1011JointOverlap
open Classical Filter Topology
open scoped BigOperators
open ImbalancedChen.P5U10OriginalMean
noncomputable section

def actualUnitFibres (N : ℕ) (E : ℕ × ℕ → Prop) : Finset Label :=
  (jointSelector N E).filter fun t =>
    1 ∈ chenSiftedQuotientPrimeSource N (multiplier t) (t.1.2 : ℝ)

def unitRectangle (N : ℕ) : Finset Label :=
  let A := Finset.range (Nat.ceil ((N : ℝ) ^ (19 / 125 : ℝ)))
  let D := Finset.range (Nat.ceil ((N : ℝ) ^ (59 / 250 : ℝ)))
  (A ×ˢ A) ×ˢ (A ×ˢ D)

theorem actualUnitFibres_subset_rectangle (N : ℕ) (E : ℕ × ℕ → Prop) :
    actualUnitFibres N E ⊆ unitRectangle N := by
  intro t ht
  have hj := (Finset.mem_filter.mp ht).1
  obtain ⟨_, _, _, _, h12, h23, _⟩ := joint_carrier_order hj
  obtain ⟨_, h3, h4, _⟩ := joint_band_and_mask hj
  have h2 : (t.1.2 : ℝ) < (N : ℝ) ^ (19 / 125 : ℝ) :=
    (show (t.1.2 : ℝ) < (t.2.1 : ℝ) by exact_mod_cast h23).trans h3
  have h1 : (t.1.1 : ℝ) < (N : ℝ) ^ (19 / 125 : ℝ) :=
    (show (t.1.1 : ℝ) < (t.1.2 : ℝ) by exact_mod_cast h12).trans h2
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr h1),
     Finset.mem_range.mpr (Nat.lt_ceil.mpr h2)⟩,
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr h3),
     Finset.mem_range.mpr (Nat.lt_ceil.mpr h4)⟩⟩

theorem actualUnitFibres_card_le_power {N : ℕ} (hN : 1 ≤ N) (E : ℕ × ℕ → Prop) :
    ((actualUnitFibres N E).card : ℝ) ≤ 16 * (N : ℝ) ^ (173 / 250 : ℝ) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  let a : ℝ := (N : ℝ) ^ (19 / 125 : ℝ)
  let d : ℝ := (N : ℝ) ^ (59 / 250 : ℝ)
  have ha : 1 ≤ a := Real.one_le_rpow hn (by norm_num)
  have hd : 1 ≤ d := Real.one_le_rpow hn (by norm_num)
  have hca : (Nat.ceil a : ℝ) ≤ 2 * a := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ a by linarith)
    linarith
  have hcd : (Nat.ceil d : ℝ) ≤ 2 * d := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ d by linarith)
    linarith
  have hc := Finset.card_le_card (actualUnitFibres_subset_rectangle N E)
  have hcard : ((actualUnitFibres N E).card : ℝ) ≤
      ((Nat.ceil a : ℝ) * (Nat.ceil a : ℝ)) *
        ((Nat.ceil a : ℝ) * (Nat.ceil d : ℝ)) := by
    simp only [unitRectangle, Finset.card_product, Finset.card_range] at hc
    exact_mod_cast hc
  calc
    _ ≤ _ := hcard
    _ ≤ (2*a*(2*a)) * (2*a*(2*d)) := by
      gcongr
    _ = 16 * (N : ℝ) ^ (173 / 250 : ℝ) := by
      dsimp [a,d]
      rw [show (173 / 250 : ℝ) = ((19 / 125 + 19 / 125) + (19 / 125 + 59 / 250)) by norm_num]
      rw [Real.rpow_add hp, Real.rpow_add hp, Real.rpow_add hp]
      ring

theorem eventually_actualUnitFibres_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      ((actualUnitFibres N E).card : ℝ) ≤ ε * singularNormalization N := by
  have hpower := eventually_powerLog_le_singularNormalization
    16 (173 / 250) 0 (by norm_num) ε hε
  filter_upwards [hpower, eventually_ge_atTop (1 : ℕ)] with N hbudget hN E
  apply (actualUnitFibres_card_le_power hN E).trans
  simpa only [pow_zero, mul_one] using hbudget

end
end ImbalancedChen.P5U1011JointOverlap


namespace ImbalancedChen.P5U1011JointOverlap
open Classical Filter Topology
open scoped BigOperators
open ImbalancedChen.P5U10OriginalMean
noncomputable section

def actualNonunitCount (N : ℕ) (E : ℕ × ℕ → Prop) : ℝ :=
  ∑ t ∈ jointSelector N E,
    ((chenSiftedQuotientPrimeSource N (multiplier t) (t.1.2 : ℝ)).erase 1).card

theorem quotient_card_unit_split (s : Finset ℕ) :
    (s.card : ℝ) = ((s.erase 1).card : ℝ) + (if 1 ∈ s then 1 else 0) := by
  by_cases h : 1 ∈ s
  · rw [if_pos h]
    exact_mod_cast (Finset.card_erase_add_one h).symm
  · rw [if_neg h, add_zero]
    have he : s.erase 1 = s := by
      ext q
      simp only [Finset.mem_erase]
      constructor
      · exact fun hq => hq.2
      · intro hq
        exact ⟨fun he => h (he ▸ hq), hq⟩
    rw [he]

theorem joint_count_eq_nonunit_add_unit (N : ℕ) (E : ℕ × ℕ → Prop)
    (hN : 1 ≤ (N : ℝ)) :
    currentChenUpsilon10 N + currentChenUpsilon11 N E =
      actualNonunitCount N E + (actualUnitFibres N E).card := by
  rw [currentChenUpsilon10_add_11_eq_joint_source N E hN]
  change (∑ t ∈ jointSelector N E,
    ((chenSiftedQuotientPrimeSource N (multiplier t) (t.1.2 : ℝ)).card : ℝ)) = _
  calc
    _ = ∑ t ∈ jointSelector N E,
        ((((chenSiftedQuotientPrimeSource N (multiplier t) (t.1.2 : ℝ)).erase 1).card : ℝ) +
          (if 1 ∈ chenSiftedQuotientPrimeSource N (multiplier t) (t.1.2 : ℝ) then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro t _
      exact quotient_card_unit_split _
    _ = _ := by
      rw [Finset.sum_add_distrib]
      unfold actualNonunitCount actualUnitFibres
      congr 1
      rw [← Finset.sum_filter]
      simp

theorem eventually_joint_count_le_nonunit_add_budget (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      currentChenUpsilon10 N + currentChenUpsilon11 N E ≤
        actualNonunitCount N E + ε * singularNormalization N := by
  filter_upwards [eventually_actualUnitFibres_uniform ε hε,
    eventually_ge_atTop (1 : ℕ)] with N hb hN E
  rw [joint_count_eq_nonunit_add_unit N E (by exact_mod_cast hN)]
  linarith [hb E]

end
end ImbalancedChen.P5U1011JointOverlap

