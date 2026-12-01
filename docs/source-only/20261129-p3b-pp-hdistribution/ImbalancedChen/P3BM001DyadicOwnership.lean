import ImbalancedChen.P3BM001ActualLambda

/-!
# Exact dyadic ownership of the original signed discrepancy

The two product variables use disjoint half-open dyadic carriers.  Every
positive physical pair has one owner, computed by `Nat.log2`, in a finite
bank with `Nat.log2 M + 1` entries per variable.  The same four actual
smooth/rough supports are fixed before all block and modulus sums.

The original signed error is the sum of an explicit smooth-tail complement
and all retained blocks.  Each block is then identified with the literal
Lambda formula.  No estimate for the tail or for dispersion remainders is
asserted here, and the individual supports are not further dyadically split.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

/-- Half-open dyadic carriers assign every shared endpoint to one block. -/
def dyadicCarrier (j : ℕ) : Finset ℕ := Ico (2 ^ j) (2 ^ (j + 1))

/-- A logarithmic finite bank, rather than one block for every integer. -/
def dyadicIndexCarrier (M : ℕ) : Finset ℕ := range (Nat.log2 M + 1)

def actualProductCap (a : MediumAtom) : ℕ :=
  Nat.floor (2 * a.Q2) * Nat.floor (2 * a.Q3)

/-- One fixed smooth support, with the actual manuscript truncation. -/
def actualSmoothSupport (z y Q : ℝ) : Finset ℕ :=
  (Icc 1 (Nat.floor (2 * Q))).filter (fun s => IsSmooth z s ∧ (s : ℝ) ≤ y)

/-- One fixed rough support for the corresponding original physical factor. -/
def actualRoughSupport (z Q : ℝ) : Finset ℕ :=
  (Icc 1 (Nat.floor (2 * Q))).filter (fun u => IsRough z u)

def actualDyadicOwner (z : ℝ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.log2 (smoothPart z p.1 * smoothPart z p.2),
    Nat.log2 (roughPart z p.1 * roughPart z p.2))

/-- Retention is a predicate on the original physical moduli. -/
def retainedModuli (a : MediumAtom) (z y : ℝ) : Finset (ℕ × ℕ) :=
  (factorCarrier a.Q2 ×ˢ factorCarrier a.Q3).filter (fun p =>
    (smoothPart z p.1 : ℝ) ≤ y ∧ (smoothPart z p.2 : ℝ) ≤ y)

private def actualPairWeight (a : MediumAtom) (q : ℕ) (p : ℕ × ℕ) : ℂ :=
  a.gamma2 p.1 * a.gamma3 p.2 * a.discrepancy (q * p.1 * p.2)

def retainedSignedError (a : MediumAtom) (z y : ℝ) : ℂ :=
  ∑ q ∈ factorCarrier a.Q1, a.gamma1 q *
    ∑ p ∈ retainedModuli a z y, actualPairWeight a q p

/-- The exact complement of retention, still with all original signed weights. -/
def smoothTailSignedError (a : MediumAtom) (z y : ℝ) : ℂ :=
  ∑ q ∈ factorCarrier a.Q1, a.gamma1 q *
    ∑ p ∈ (factorCarrier a.Q2 ×ˢ factorCarrier a.Q3).filter (fun p =>
      ¬ ((smoothPart z p.1 : ℝ) ≤ y ∧ (smoothPart z p.2 : ℝ) ≤ y)),
      actualPairWeight a q p

theorem mem_dyadicCarrier_iff_log2 {n j : ℕ} (hn : 0 < n) :
    n ∈ dyadicCarrier j ↔ Nat.log2 n = j := by
  rw [dyadicCarrier, mem_Ico]
  exact (Nat.log2_eq_iff hn.ne').symm

theorem dyadicCarrier_pos {n j : ℕ} (hn : n ∈ dyadicCarrier j) : 0 < n := by
  exact (pow_pos (by norm_num : 0 < (2 : ℕ)) j).trans_le (mem_Ico.mp hn).1

theorem dyadicCarrier_unique {n i j : ℕ}
    (hi : n ∈ dyadicCarrier i) (hj : n ∈ dyadicCarrier j) : i = j := by
  have hn := dyadicCarrier_pos hi
  exact ((mem_dyadicCarrier_iff_log2 hn).mp hi).symm.trans
    ((mem_dyadicCarrier_iff_log2 hn).mp hj)

theorem log2_mem_dyadicIndexCarrier {n M : ℕ} (hn : 0 < n) (hM : n ≤ M) :
    Nat.log2 n ∈ dyadicIndexCarrier M := by
  apply mem_range.mpr
  exact Nat.lt_succ_of_le ((Nat.le_log2 (hn.trans_le hM).ne').mpr
    ((Nat.log2_self_le hn.ne').trans hM))

theorem dyadicIndexCarrier_card (M : ℕ) :
    (dyadicIndexCarrier M).card = Nat.log2 M + 1 := by
  exact card_range _

theorem actualSmoothSupport_isSmooth (z y Q : ℝ) {n : ℕ}
    (hn : n ∈ actualSmoothSupport z y Q) : IsSmooth z n :=
  (mem_filter.mp hn).2.1

theorem actualRoughSupport_isRough (z Q : ℝ) {n : ℕ}
    (hn : n ∈ actualRoughSupport z Q) : IsRough z n :=
  (mem_filter.mp hn).2

private theorem dyadicOwnership_factorCarrier_pos {Q : ℝ} (hQ : 1 ≤ Q)
    {n : ℕ} (hn : n ∈ factorCarrier Q) : 0 < n := by
  have hQn : Q ≤ (n : ℝ) := (Nat.le_ceil Q).trans
    (by exact_mod_cast (mem_Icc.mp hn).1)
  exact_mod_cast (zero_lt_one.trans_le (hQ.trans hQn))

theorem smoothPart_mem_actualSmoothSupport_iff (z y : ℝ)
    {Q : ℝ} (hQ : 1 ≤ Q) {n : ℕ} (hn : n ∈ factorCarrier Q) :
    smoothPart z n ∈ actualSmoothSupport z y Q ↔ (smoothPart z n : ℝ) ≤ y := by
  constructor
  · intro hs
    exact (mem_filter.mp hs).2.2
  · intro hy
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨smoothPart_pos z n, ?_⟩,
      smoothPart_isSmooth z n, hy⟩
    exact (smoothPart_le z (dyadicOwnership_factorCarrier_pos hQ hn)).trans
      (mem_Icc.mp hn).2

theorem roughPart_mem_actualRoughSupport (z : ℝ)
    {Q : ℝ} (hQ : 1 ≤ Q) {n : ℕ} (hn : n ∈ factorCarrier Q) :
    roughPart z n ∈ actualRoughSupport z Q := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨roughPart_pos z n, ?_⟩,
    roughPart_isRough z n⟩
  exact (roughPart_le z (dyadicOwnership_factorCarrier_pos hQ hn)).trans
    (mem_Icc.mp hn).2

/-- Both product owners lie in the same explicitly finite logarithmic bank. -/
theorem actualDyadicOwner_mem_indices (a : MediumAtom) (z : ℝ)
    (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3) {p : ℕ × ℕ}
    (hp : p ∈ factorCarrier a.Q2 ×ˢ factorCarrier a.Q3) :
    actualDyadicOwner z p ∈
      dyadicIndexCarrier (actualProductCap a) ×ˢ
        dyadicIndexCarrier (actualProductCap a) := by
  obtain ⟨hp2, hp3⟩ := mem_product.mp hp
  have h2 := dyadicOwnership_factorCarrier_pos hQ2 hp2
  have h3 := dyadicOwnership_factorCarrier_pos hQ3 hp3
  have hcap : p.1 * p.2 ≤ actualProductCap a :=
    Nat.mul_le_mul (mem_Icc.mp hp2).2 (mem_Icc.mp hp3).2
  apply mem_product.mpr
  constructor
  · exact log2_mem_dyadicIndexCarrier
      (Nat.mul_pos (smoothPart_pos z p.1) (smoothPart_pos z p.2))
      ((Nat.mul_le_mul (smoothPart_le z h2) (smoothPart_le z h3)).trans hcap)
  · exact log2_mem_dyadicIndexCarrier
      (Nat.mul_pos (roughPart_pos z p.1) (roughPart_pos z p.2))
      ((Nat.mul_le_mul (roughPart_le z h2) (roughPart_le z h3)).trans hcap)

/-- The actual block is exactly one owner fibre of the retained original
moduli.  Uniqueness is proved by `Nat.log2`, not assumed by the caller. -/
theorem selectedModuli_eq_retained_owner_fibre (a : MediumAtom) (z y : ℝ)
    (j k : ℕ) (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3) :
    selectedModuli a z (dyadicCarrier j) (dyadicCarrier k)
        (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
        (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3) =
      (retainedModuli a z y).filter (fun p => actualDyadicOwner z p = (j, k)) := by
  ext p
  by_cases hp : p ∈ factorCarrier a.Q2 ×ˢ factorCarrier a.Q3
  · obtain ⟨hp2, hp3⟩ := mem_product.mp hp
    have hs2 := smoothPart_mem_actualSmoothSupport_iff z y hQ2 hp2
    have hs3 := smoothPart_mem_actualSmoothSupport_iff z y hQ3 hp3
    have hu2 := roughPart_mem_actualRoughSupport z hQ2 hp2
    have hu3 := roughPart_mem_actualRoughSupport z hQ3 hp3
    have hd := Nat.mul_pos (smoothPart_pos z p.1) (smoothPart_pos z p.2)
    have hr := Nat.mul_pos (roughPart_pos z p.1) (roughPart_pos z p.2)
    simp only [selectedModuli, retainedModuli, mem_filter, hp, true_and,
      hs2, hs3, hu2, hu3, mem_dyadicCarrier_iff_log2 hd,
      mem_dyadicCarrier_iff_log2 hr, actualDyadicOwner, Prod.mk.injEq, and_assoc]
  · simp only [selectedModuli, retainedModuli, mem_filter, hp, false_and]

/-- Exact partition for every signed complex weight on the original pair. -/
theorem sum_retainedModuli_eq_sum_selectedModuli
    (a : MediumAtom) (z y : ℝ) (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3)
    (f : (ℕ × ℕ) → ℂ) :
    (∑ p ∈ retainedModuli a z y, f p) =
      ∑ j ∈ dyadicIndexCarrier (actualProductCap a),
        ∑ k ∈ dyadicIndexCarrier (actualProductCap a),
          ∑ p ∈ selectedModuli a z (dyadicCarrier j) (dyadicCarrier k)
            (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
            (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3), f p := by
  have hmap : ∀ p ∈ retainedModuli a z y, actualDyadicOwner z p ∈
      dyadicIndexCarrier (actualProductCap a) ×ˢ
        dyadicIndexCarrier (actualProductCap a) := by
    intro p hp
    exact actualDyadicOwner_mem_indices a z hQ2 hQ3 (mem_filter.mp hp).1
  have hf := sum_fiberwise_of_maps_to
    (s := retainedModuli a z y)
    (t := dyadicIndexCarrier (actualProductCap a) ×ˢ
      dyadicIndexCarrier (actualProductCap a))
    (g := actualDyadicOwner z) hmap f
  rw [← hf, sum_product]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [← selectedModuli_eq_retained_owner_fibre a z y j k hQ2 hQ3]

/-- Retained original signed discrepancy equals the full finite block sum. -/
theorem retainedSignedError_eq_sum_actualLambdaBlock
    (a : MediumAtom) (z y : ℝ) (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3) :
    retainedSignedError a z y =
      ∑ j ∈ dyadicIndexCarrier (actualProductCap a),
        ∑ k ∈ dyadicIndexCarrier (actualProductCap a),
          actualLambdaBlockSignedError a z (dyadicCarrier j) (dyadicCarrier k)
            (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
            (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3) := by
  unfold retainedSignedError actualLambdaBlockSignedError
  simp_rw [sum_retainedModuli_eq_sum_selectedModuli a z y hQ2 hQ3]
  simp only [actualPairWeight, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

/-- The explicit retained part and its exact complement recover the source
signed error, with no bound imposed on either signed sum. -/
theorem signedError_eq_smoothTail_add_retained (a : MediumAtom) (z y : ℝ) :
    a.signedError = smoothTailSignedError a z y + retainedSignedError a z y := by
  have hsplit (q : ℕ) :
      (∑ p ∈ factorCarrier a.Q2 ×ˢ factorCarrier a.Q3, actualPairWeight a q p) =
        (∑ p ∈ (factorCarrier a.Q2 ×ˢ factorCarrier a.Q3).filter (fun p =>
          ¬ ((smoothPart z p.1 : ℝ) ≤ y ∧ (smoothPart z p.2 : ℝ) ≤ y)),
          actualPairWeight a q p) +
        ∑ p ∈ retainedModuli a z y, actualPairWeight a q p := by
    rw [add_comm]
    exact (sum_filter_add_sum_filter_not
      (factorCarrier a.Q2 ×ˢ factorCarrier a.Q3)
      (fun p => (smoothPart z p.1 : ℝ) ≤ y ∧ (smoothPart z p.2 : ℝ) ≤ y)
      (actualPairWeight a q)).symm
  calc
    _ = ∑ q ∈ factorCarrier a.Q1, a.gamma1 q *
        ∑ p ∈ factorCarrier a.Q2 ×ˢ factorCarrier a.Q3, actualPairWeight a q p := by
      simp only [MediumAtom.signedError, actualPairWeight, sum_product, mul_sum, mul_assoc]
    _ = _ := by
      simp_rw [hsplit]
      simp only [mul_add, sum_add_distrib, smoothTailSignedError, retainedSignedError]

theorem signedError_eq_smoothTail_add_actualLambdaBlocks
    (a : MediumAtom) (z y : ℝ) (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3) :
    a.signedError = smoothTailSignedError a z y +
      ∑ j ∈ dyadicIndexCarrier (actualProductCap a),
        ∑ k ∈ dyadicIndexCarrier (actualProductCap a),
          actualLambdaBlockSignedError a z (dyadicCarrier j) (dyadicCarrier k)
            (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
            (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3) := by
  rw [signedError_eq_smoothTail_add_retained,
    retainedSignedError_eq_sum_actualLambdaBlock a z y hQ2 hQ3]

/-- Complete finite source-to-Lambda identity.  Every physical pair appears
once in the tail or once in a uniquely owned dyadic block; all coefficients,
the same discrepancy, and every d in its block remain inside the sums. -/
theorem signedError_eq_smoothTail_add_literalLambdaBlocks
    (a : MediumAtom) (z y : ℝ) (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3) :
    a.signedError = smoothTailSignedError a z y +
      ∑ j ∈ dyadicIndexCarrier (actualProductCap a),
        ∑ k ∈ dyadicIndexCarrier (actualProductCap a),
          ∑ q ∈ factorCarrier a.Q1, a.gamma1 q *
            ∑ d ∈ dyadicCarrier j, ∑ r ∈ dyadicCarrier k,
              literalLambda a
                (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
                (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3) d r *
                  a.discrepancy (q * d * r) := by
  rw [signedError_eq_smoothTail_add_actualLambdaBlocks a z y hQ2 hQ3]
  congr 1
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  exact actualLambdaBlockSignedError_eq_literalLambda a z
    (dyadicCarrier j) (dyadicCarrier k)
    (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
    (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3) hQ2 hQ3
    (fun s hs => actualSmoothSupport_isSmooth z y a.Q2 hs)
    (fun t ht => actualSmoothSupport_isSmooth z y a.Q3 ht)
    (fun u hu => actualRoughSupport_isRough z a.Q2 hu)
    (fun v hv => actualRoughSupport_isRough z a.Q3 hv)

end
end ImbalancedChen.Part3.M001
