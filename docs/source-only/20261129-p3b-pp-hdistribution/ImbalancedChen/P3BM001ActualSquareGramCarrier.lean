import ImbalancedChen.P3BM001CauchyVariance
import ImbalancedChen.P3BM001GramRestoration

/-!
# Exact transport of the actual Gram carriers

The original primitive smooth q carrier is split into three disjoint
regions. Padding both dyadic coefficient labels by zero puts the
result on the closed carriers required by the quantitative Gram bounds.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section

open Classical Finset
open scoped BigOperators

/-- The closed-carrier scale for each of the three q regions. -/
def squareGramCoverScale (a : MediumAtom) (i : Fin 3) : ℝ :=
  if i = 0 then max 1 (a.Q1 / 2) else if i = 1 then a.Q1 else 2 * a.Q1

private def squareGramCoverRegion (a : MediumAtom) (i : Fin 3) (q : ℕ) : Prop :=
  if i = 0 then (q : ℝ) < a.Q1 else if i = 1 then
    a.Q1 ≤ (q : ℝ) ∧ (q : ℝ) < 2 * a.Q1
  else 2 * a.Q1 ≤ (q : ℝ)

/-- The original q weight on the selected primitive region, zero elsewhere. -/
def squareGramCoverWeight (a : MediumAtom) (ψ : ℕ → ℝ) (i : Fin 3) (q : ℕ) : ℝ :=
  if q ∈ primitiveSmoothMajorantCarrier a ∧ squareGramCoverRegion a i q then ψ q else 0

/-- The original coefficient on its half-open dyadic carrier. -/
def squareGramPaddedLambda (a : MediumAtom) (j k d r : ℕ) : ℂ :=
  if d ∈ dyadicCarrier j ∧ r ∈ dyadicCarrier k then actualDispersionLambda a d r else 0

theorem squareGramCoverScale_bounds (a : MediumAtom) (hQ : 1 ≤ a.Q1) (i : Fin 3) :
    1 ≤ squareGramCoverScale a i ∧ a.Q1 / 2 ≤ squareGramCoverScale a i ∧
      squareGramCoverScale a i ≤ 2 * a.Q1 := by
  fin_cases i
  · change 1 ≤ max 1 (a.Q1 / 2) ∧ a.Q1 / 2 ≤ max 1 (a.Q1 / 2) ∧
      max 1 (a.Q1 / 2) ≤ 2 * a.Q1
    exact ⟨le_max_left _ _, le_max_right _ _, max_le (by linarith) (by linarith)⟩
  · change 1 ≤ a.Q1 ∧ a.Q1 / 2 ≤ a.Q1 ∧ a.Q1 ≤ 2 * a.Q1
    exact ⟨hQ, by linarith, by linarith⟩
  · change 1 ≤ 2 * a.Q1 ∧ a.Q1 / 2 ≤ 2 * a.Q1 ∧ 2 * a.Q1 ≤ 2 * a.Q1
    exact ⟨by linarith, by linarith, le_rfl⟩

theorem squareGramCoverWeight_abs_le (a : MediumAtom) (ψ : ℕ → ℝ)
    (i : Fin 3) (q : ℕ) : |squareGramCoverWeight a ψ i q| ≤ |ψ q| := by
  unfold squareGramCoverWeight
  split_ifs <;> simp only [abs_zero, abs_nonneg, le_refl]

theorem squareGramPaddedLambda_norm_le (a : MediumAtom) (j k d r : ℕ) :
    ‖squareGramPaddedLambda a j k d r‖ ≤ ‖actualDispersionLambda a d r‖ := by
  unfold squareGramPaddedLambda
  split_ifs <;> simp only [norm_zero, norm_nonneg, le_refl]

theorem squareGramPaddedLambda_ne_zero {a : MediumAtom} {j k d r : ℕ}
    (h : squareGramPaddedLambda a j k d r ≠ 0) :
    d ∈ dyadicCarrier j ∧ r ∈ dyadicCarrier k ∧ actualDispersionLambda a d r ≠ 0 := by
  unfold squareGramPaddedLambda at h
  split_ifs at h with hmem
  · exact ⟨hmem.1, hmem.2, h⟩
  · exact (h rfl).elim

private theorem squareGramDyadic_subset_factor (j : ℕ) :
    dyadicCarrier j ⊆ factorCarrier ((2 : ℝ) ^ j) := by
  intro n hn
  obtain ⟨hlo, hhi⟩ := dyadicCarrier_real_bounds hn
  rw [pow_succ] at hhi
  exact mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, Nat.le_floor (by linarith)⟩

private theorem squareGramCoverRegion_mem_factor (a : MediumAtom) (hQ : 1 ≤ a.Q1)
    (i : Fin 3) {q : ℕ} (hq : q ∈ primitiveSmoothMajorantCarrier a)
    (hi : squareGramCoverRegion a i q) : q ∈ factorCarrier (squareGramCoverScale a i) := by
  have hq' := (mem_filter.mp hq).1
  have ⟨hlo, hhi⟩ := smoothMajorantCarrier_bounds hQ hq'
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast (smoothMajorantCarrier_pos hQ hq')
  refine mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩
  · fin_cases i
    · exact max_le hq1 hlo
    · change a.Q1 ≤ (q : ℝ) ∧ (q : ℝ) < 2 * a.Q1 at hi
      exact hi.1
    · exact hi
  · fin_cases i
    · change (q : ℝ) < a.Q1 at hi
      change (q : ℝ) ≤ 2 * max 1 (a.Q1 / 2)
      have hm : a.Q1 / 2 ≤ max 1 (a.Q1 / 2) := le_max_right _ _
      linarith
    · change a.Q1 ≤ (q : ℝ) ∧ (q : ℝ) < 2 * a.Q1 at hi
      exact hi.2.le
    · change (q : ℝ) ≤ 2 * (2 * a.Q1)
      linarith

/-- The actual Gram block is exactly the sum of its three padded closed
carrier blocks. The same mask is used on every block. -/
theorem actualSquareGram_block_eq_cover (a : MediumAtom) (j k : ℕ)
    (ψ : ℕ → ℝ) (keep : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (hQ : 1 ≤ a.Q1) :
    block a.alphaCarrier (primitiveSmoothMajorantCarrier a) (dyadicCarrier j)
        (dyadicCarrier k) a.alpha (actualDispersionLambda a) ψ keep =
      ∑ i : Fin 3,
        block a.alphaCarrier (factorCarrier (squareGramCoverScale a i))
          (factorCarrier ((2 : ℝ) ^ j)) (factorCarrier ((2 : ℝ) ^ k)) a.alpha
          (squareGramPaddedLambda a j k) (squareGramCoverWeight a ψ i) keep := by
  let Q := primitiveSmoothMajorantCarrier a
  let D := dyadicCarrier j
  let R := dyadicCarrier k
  let P (i : Fin 3) := Q.filter (squareGramCoverRegion a i)
  have hP (i : Fin 3) : P i ⊆ factorCarrier (squareGramCoverScale a i) :=
    fun q h => squareGramCoverRegion_mem_factor a hQ i
      (mem_filter.mp h).1 (mem_filter.mp h).2
  have hpad (i : Fin 3) :
      block a.alphaCarrier (factorCarrier (squareGramCoverScale a i))
          (factorCarrier ((2 : ℝ) ^ j)) (factorCarrier ((2 : ℝ) ^ k)) a.alpha
          (squareGramPaddedLambda a j k) (squareGramCoverWeight a ψ i) keep =
        block a.alphaCarrier (P i) D R a.alpha (actualDispersionLambda a) ψ keep := by
    unfold block
    refine (sum_subset (hP i) ?_).symm.trans ?_
    · intro q _ hq
      have hn : ¬ (q ∈ primitiveSmoothMajorantCarrier a ∧ squareGramCoverRegion a i q) :=
        fun h => hq (mem_filter.mpr h)
      simp only [squareGramCoverWeight, if_neg hn, Complex.ofReal_zero, zero_mul,
        Finset.sum_const_zero]
    · apply sum_congr rfl
      intro q hq
      have hqw : q ∈ primitiveSmoothMajorantCarrier a ∧ squareGramCoverRegion a i q :=
        mem_filter.mp hq
      simp only [squareGramCoverWeight, if_pos hqw]
      refine (sum_subset (squareGramDyadic_subset_factor j) ?_).symm.trans ?_
      · intro d _ hd
        simp [squareGramPaddedLambda, hd]
      · apply sum_congr rfl
        intro d hd
        refine (sum_subset (squareGramDyadic_subset_factor k) ?_).symm.trans ?_
        · intro r _ hr
          simp [squareGramPaddedLambda, hr]
        · apply sum_congr rfl
          intro r hr
          refine (sum_subset (squareGramDyadic_subset_factor k) ?_).symm.trans ?_
          · intro s _ hs
            simp [squareGramPaddedLambda, hs]
          · apply sum_congr rfl
            intro s hs
            simp only [squareGramPaddedLambda, if_pos (And.intro hd hr),
              if_pos (And.intro hd hs)]
  let f (q : ℕ) : ℂ := ∑ d ∈ D, ∑ r ∈ R, ∑ s ∈ R,
    (ψ q : ℂ) * actualDispersionLambda a d r * star (actualDispersionLambda a d s) *
      (gram (q * d) r s : ℂ) * pairMass a.alphaCarrier a.alpha (q * d) r s (keep (q * d) r s)
  calc
    _ = ∑ q ∈ Q, f q := rfl
    _ = ∑ i : Fin 3, ∑ q ∈ P i, f q := by
      simp only [P, sum_filter]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [Fin.sum_univ_three]
      by_cases h₀ : (q : ℝ) < a.Q1
      · have h₁ : (q : ℝ) < 2 * a.Q1 := by linarith
        simp [squareGramCoverRegion, h₀, not_le_of_gt h₀, not_le_of_gt h₁]
      · have hlo := le_of_not_gt h₀
        by_cases h₁ : (q : ℝ) < 2 * a.Q1
        · simp [squareGramCoverRegion, h₀, hlo, h₁, not_le_of_gt h₁]
        · simp [squareGramCoverRegion, h₀, hlo, h₁, le_of_not_gt h₁]
    _ = _ := sum_congr rfl (fun i _ => (hpad i).symm)

end

end ImbalancedChen.Part3.M001
