import V4EarlyLocal

namespace ImbalancedChen.V4Early
open scoped BigOperators
open VariableEnvelope

noncomputable def realComplementGateSet {n : ℕ}
    (I : Finset (Fin n)) (t : Fin n → ℝ) : Finset ℝ := by
  classical
  exact insert 0 ((Finset.univ \ I).image (selectedSquareExpr I t))

noncomputable def realComplementGate {n : ℕ}
    (I : Finset (Fin n)) (t : Fin n → ℝ) : ℝ := by
  classical
  exact (realComplementGateSet I t).max' ⟨0, by simp [realComplementGateSet]⟩

theorem realComplementGate_full {n : ℕ} (t : Fin n → ℝ) :
    realComplementGate Finset.univ t = 0 := by
  classical
  simp [realComplementGate, realComplementGateSet]

theorem realComplementGate_lt_iff {n : ℕ} (I : Finset (Fin n))
    (t : Fin n → ℝ) {cap : ℝ} (hcap : 0 < cap) :
    realComplementGate I t < cap ↔ ∀ j ∉ I, selectedSquareExpr I t j < cap := by
  classical
  have hn : (realComplementGateSet I t).Nonempty :=
    ⟨0, by simp [realComplementGateSet]⟩
  change (realComplementGateSet I t).max' hn < cap ↔ _
  constructor
  · intro h j hj
    apply (Finset.max'_lt_iff _ _).1 h
    simp only [realComplementGateSet, Finset.mem_insert, Finset.mem_image]
    exact Or.inr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  · intro h
    apply (Finset.max'_lt_iff _ _).2
    intro a ha
    simp only [realComplementGateSet, Finset.mem_insert, Finset.mem_image] at ha
    rcases ha with rfl | ⟨j, hj, rfl⟩
    · exact hcap
    · exact h j (Finset.mem_sdiff.mp hj).2

/-- The literal real selected gate retains all full-prefix tests. -/
theorem realSelectedLicense_iff {n : ℕ} (I : Finset (Fin n))
    (t : Fin n → ℝ) (old nu : ℚ) :
    SelectedPrefixLicense I old nu t ↔
      (old : ℝ) < min (nu : ℝ) (v (∑ k ∈ I, t k)) ∧
      (1 / 2 : ℝ) < min (nu : ℝ) (v (∑ k ∈ I, t k)) ∧
      (∀ j, prefixSquareExpr t j < min (nu : ℝ) (v (∑ k ∈ I, t k))) ∧
      realComplementGate I t < min (nu : ℝ) (v (∑ k ∈ I, t k)) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1,
      (realComplementGate_lt_iff I t (by linarith [h.2.1])).2 h.2.2.2⟩
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1,
      (realComplementGate_lt_iff I t (by linarith [h.2.1])).1 h.2.2.2⟩

/-- Rounding of a signed membership coefficient on a single fine word.
The actual lift is required; an empty lift set cannot supply a coefficient. -/
noncomputable def roundedWord {α : Type*} (L : Finset α)
    (keep : α → Prop) (evenRank : Bool) : ℝ := by
  classical
  exact if evenRank then (if ∃ x ∈ L, keep x then 1 else 0)
    else (if L.Nonempty ∧ ∀ x ∈ L, keep x then -1 else 0)

noncomputable def rawWord {α : Type*} (keep : α → Prop)
    (evenRank : Bool) (x : α) : ℝ := by
  classical
  exact if keep x then (if evenRank then 1 else -1) else 0

theorem rawWord_le_roundedWord {α : Type*} (L : Finset α)
    (keep : α → Prop) (evenRank : Bool) (x : α) (hx : x ∈ L) :
    rawWord keep evenRank x ≤ roundedWord L keep evenRank := by
  classical
  cases evenRank
  · by_cases hk : keep x
    · simp only [rawWord, roundedWord, hk, if_true, Bool.false_eq_true, if_false]
      split <;> norm_num
    · have hn : ¬ (L.Nonempty ∧ ∀ y ∈ L, keep y) :=
        fun hh => hk (hh.2 x hx)
      simp only [rawWord, roundedWord, hk, hn, Bool.false_eq_true, if_false, le_refl]
  · by_cases hk : keep x
    · have he : ∃ y ∈ L, keep y := ⟨x, hx, hk⟩
      simp only [rawWord, roundedWord, hk, he, if_true, le_refl]
    · simp only [rawWord, roundedWord, hk, if_false, if_true]
      split <;> norm_num

theorem roundedWord_empty {α : Type*} (keep : α → Prop) (e : Bool) :
    roundedWord (∅ : Finset α) keep e = 0 := by
  classical
  cases e <;> simp [roundedWord]

noncomputable def intDivIndicator (d : ℕ) (n : ℤ) : ℝ := by
  classical
  exact if (d : ℤ) ∣ n then 1 else 0

theorem intDivIndicator_nonneg (d : ℕ) (n : ℤ) :
    0 ≤ intDivIndicator d n := by
  classical
  unfold intDivIndicator
  split <;> norm_num

theorem intDivIndicator_zero (d : ℕ) : intDivIndicator d 0 = 1 := by
  classical
  simp [intDivIndicator]

/-- Only the raw tree needs first exit. This step uses finite termwise
comparison, including n=0 and negative integers. -/
theorem roundedSum_majorant (D : Finset ℕ) (raw rounded : ℕ → ℝ)
    (h : ∀ d ∈ D, raw d ≤ rounded d) (n : ℤ) :
    (∑ d ∈ D, raw d * intDivIndicator d n) ≤
      ∑ d ∈ D, rounded d * intDivIndicator d n := by
  exact Finset.sum_le_sum fun d hd =>
    mul_le_mul_of_nonneg_right (h d hd) (intDivIndicator_nonneg d n)

theorem beta_attach_term (a lo I hi : ℝ) (hl : lo ≤ I) (hu : I ≤ hi) :
    a * I ≤ a * (if 0 ≤ a then hi else lo) := by
  split
  · exact mul_le_mul_of_nonneg_left hu ‹0 ≤ a›
  · exact mul_le_mul_of_nonpos_left hl (le_of_not_ge ‹¬ 0 ≤ a›)

theorem beta_attach_sum (D : Finset ℕ) (a : ℕ → ℝ) (lo I hi : ℝ)
    (hl : lo ≤ I) (hu : I ≤ hi) (n : ℤ) :
    I * (∑ d ∈ D, a d * intDivIndicator d n) ≤
      ∑ d ∈ D, (a d * (if 0 ≤ a d then hi else lo)) * intDivIndicator d n := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  rw [← mul_assoc, mul_comm I (a d)]
  exact mul_le_mul_of_nonneg_right (beta_attach_term (a d) lo I hi hl hu)
    (intDivIndicator_nonneg d n)

end ImbalancedChen.V4Early
