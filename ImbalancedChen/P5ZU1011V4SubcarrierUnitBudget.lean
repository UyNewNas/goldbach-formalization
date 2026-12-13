import ImbalancedChen.P5ZU1011V4JointUnitBudget

/-! F086 V4: unit-face payment on any literal subcarrier of the original
joint source. No new mask, policy or analytic input.
SOURCE_ONLY: compile queue full at submission, not accepted. -/
namespace ImbalancedChen.P5U1011JointOverlap
open Classical Filter Topology
open scoped BigOperators
open ImbalancedChen.P5U10OriginalMean
noncomputable section

def subcarrierUnitFibres (N : ℕ) (S : Finset Label) : Finset Label :=
  S.filter fun t => 1 ∈ chenSiftedQuotientPrimeSource N (multiplier t) (t.1.2 : ℝ)

def subcarrierNonunitCount (N : ℕ) (S : Finset Label) : ℝ :=
  ∑ t ∈ S, ((chenSiftedQuotientPrimeSource N (multiplier t) (t.1.2 : ℝ)).erase 1).card

theorem subcarrierUnitFibres_subset {N : ℕ} {E : ℕ × ℕ → Prop} {S : Finset Label}
    (hS : S ⊆ jointSelector N E) :
    subcarrierUnitFibres N S ⊆ actualUnitFibres N E := by
  intro t ht
  obtain ⟨htS, htU⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨hS htS, htU⟩

theorem subcarrier_count_split (N : ℕ) (S : Finset Label) :
    (∑ t ∈ S, ((chenSiftedQuotientPrimeSource N (multiplier t) (t.1.2 : ℝ)).card : ℝ)) =
      subcarrierNonunitCount N S + (subcarrierUnitFibres N S).card := by
  calc
    _ = ∑ t ∈ S,
        ((((chenSiftedQuotientPrimeSource N (multiplier t) (t.1.2 : ℝ)).erase 1).card : ℝ) +
          (if 1 ∈ chenSiftedQuotientPrimeSource N (multiplier t) (t.1.2 : ℝ) then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro t _
      exact quotient_card_unit_split _
    _ = _ := by
      rw [Finset.sum_add_distrib]
      unfold subcarrierNonunitCount subcarrierUnitFibres
      congr 1
      rw [← Finset.sum_filter]
      simp

theorem eventually_subcarrier_count_le_nonunit (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop, ∀ S : Finset Label,
      S ⊆ jointSelector N E →
      (∑ t ∈ S, ((chenSiftedQuotientPrimeSource N (multiplier t) (t.1.2 : ℝ)).card : ℝ)) ≤
        subcarrierNonunitCount N S + ε * singularNormalization N := by
  filter_upwards [eventually_actualUnitFibres_uniform ε hε] with N hN E S hS
  have hc : ((subcarrierUnitFibres N S).card : ℝ) ≤ (actualUnitFibres N E).card := by
    exact_mod_cast Finset.card_le_card (subcarrierUnitFibres_subset hS)
  rw [subcarrier_count_split]
  linarith [hc.trans (hN E)]

/-- The literal four-prefix exponent box keeps the rough-count
argument in a uniform interval strictly above two. -/
theorem switched_argument_of_ordered_exponents {x y z w : ℝ}
    (hw : (417 / 5000 : ℝ) ≤ w) (hwz : w ≤ z) (hzy : z ≤ y)
    (hy : y < 19 / 125) (hx : x < 59 / 250) (hx0 : 0 < x) :
    (77 / 38 : ℝ) < (1 - (x+y+z+w))/z ∧
      (1 - (x+y+z+w))/z < 5000 / 417 := by
  have hz0 : 0 < z := by linarith
  have hzA : (417 / 5000 : ℝ) ≤ z := hw.trans hwz
  constructor
  · apply (lt_div_iff₀ hz0).mpr
    linarith
  · apply (div_lt_iff₀ hz0).mpr
    linarith

end
end ImbalancedChen.P5U1011JointOverlap
