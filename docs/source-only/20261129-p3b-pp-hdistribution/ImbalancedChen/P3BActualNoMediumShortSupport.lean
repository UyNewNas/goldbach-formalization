import ImbalancedChen.P3BActualHBSelectedOccurrence
import ImbalancedChen.P5ActualHBMediumBranchPartition

/-!
# Support of the complementary original occurrence product

The selected position is erased from the actual zipped factor list. The
support bound counts the surviving occurrences, including repeated roles and
blocks, through the finite Dirichlet convolution.
-/

namespace ImbalancedChen.P3BActualNoMediumShortSupport

noncomputable section
open scoped BigOperators ArithmeticFunction
open P3BActualHBSelectedOccurrence
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicProductWindow P5Z.ActualHBMediumBranchPartition

private theorem dirichletProduct_positive_le_of_nonzero
    (L : List (ArithmeticFunction ℂ)) {A : ℝ} (hA : 0 ≤ A) :
    (∀ f ∈ L, ∀ n : ℕ, f n ≠ 0 → 0 < n ∧ (n : ℝ) ≤ A) →
      ∀ n : ℕ, L.prod n ≠ 0 → 0 < n ∧ (n : ℝ) ≤ A ^ L.length := by
  induction L with
  | nil =>
    intro _ n hProduct
    have hn : n = 1 := by
      by_contra hne
      apply hProduct
      simp [ArithmeticFunction.one_apply, hne]
    subst n
    exact ⟨by norm_num, by norm_num⟩
  | cons f fs ih =>
    intro hFactors n hProduct
    have hSummand : ∃ d ∈ n.divisorsAntidiagonal, f d.1 * fs.prod d.2 ≠ 0 := by
      by_contra hNone
      apply hProduct
      rw [List.prod_cons, ArithmeticFunction.mul_apply]
      apply Finset.sum_eq_zero
      intro d hd
      by_contra hNonzero
      exact hNone ⟨d, hd, hNonzero⟩
    obtain ⟨d, hd, hNonzero⟩ := hSummand
    have hTotal : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
    have hFirst := hFactors f (by simp) d.1 (mul_ne_zero_iff.mp hNonzero).1
    have hRest := ih (fun g hg => hFactors g (List.mem_cons_of_mem _ hg))
      d.2 (mul_ne_zero_iff.mp hNonzero).2
    constructor
    · rw [← hTotal]
      exact Nat.mul_pos hFirst.1 hRest.1
    · rw [← hTotal, Nat.cast_mul, List.length_cons, pow_succ]
      calc
        _ ≤ A * A ^ fs.length := mul_le_mul hFirst.2 hRest.2 (Nat.cast_nonneg _) hA
        _ = A ^ fs.length * A := mul_comm _ _

/-- A nonzero coefficient of the complementary product is positive in its
argument and supported below the product of the surviving short bounds. -/
theorem erasedOccurrenceProduct_positive_le_short
    (z y : ℝ) (rs : List Role) (row : List Block) (hlen : rs.length = row.length)
    (i : Fin row.length) {A : ℝ} (hA : 1 ≤ A)
    (hShort : ∀ k (hk : k < row.length), k ≠ i.val → (lower (row[k]'hk) : ℝ) < A)
    {n : ℕ} (hn : ((occurrenceFactors z y rs row).eraseIdx i.val).prod n ≠ 0) :
    0 < n ∧ (n : ℝ) ≤ (2 * A) ^ (row.length - 1) := by
  let fs := occurrenceFactors z y rs row
  have hLength : fs.length = row.length := by simp [fs, occurrenceFactors, hlen]
  have hi : i.val < fs.length := hLength.symm ▸ i.isLt
  have hFactors (f : ArithmeticFunction ℂ) (hf : f ∈ fs.eraseIdx i.val)
      (m : ℕ) (hm : f m ≠ 0) : 0 < m ∧ (m : ℝ) ≤ 2 * A := by
    obtain ⟨k, hk, hkNe, hkFactor⟩ := List.mem_eraseIdx_iff_getElem.mp hf
    have hkB : k < row.length := hLength ▸ hk
    have hkR : k < rs.length := hlen.symm ▸ hkB
    have hFactor : occurrenceFactor z y (rs[k]'hkR) (row[k]'hkB) = f := by
      simpa only [fs, occurrenceFactors, List.getElem_zipWith] using hkFactor
    have hOwn : Owns (row[k]'hkB) m := by
      by_contra hNo
      apply hm
      rw [← hFactor]
      change blockValue z y (rs[k]'hkR) (row[k]'hkB) m = 0
      exact if_neg hNo
    obtain ⟨hLo, hHi⟩ := owns_bounds hOwn
    have hHiReal : (m : ℝ) ≤ 2 * (lower (row[k]'hkB) : ℝ) := by exact_mod_cast hHi
    exact ⟨(lower_pos _).trans_le hLo,
      hHiReal.trans (mul_le_mul_of_nonneg_left (hShort k hkB hkNe).le (by norm_num))⟩
  have hTwoA : 0 ≤ 2 * A := mul_nonneg (by norm_num) (zero_le_one.trans hA)
  have hSupport := dirichletProduct_positive_le_of_nonzero (fs.eraseIdx i.val) hTwoA
    hFactors n hn
  simpa only [List.length_eraseIdx_of_lt hi, hLength] using hSupport

/-- The two original order words each have at most six positions. Erasing
one from each leaves at most ten factors in the joint short product. -/
theorem erasedOrderPair_positive_le_short_product
    (z y₀ y₁ : ℝ) (order₀ order₁ : Fin 3) (row₀ row₁ : List Block)
    (hlen₀ : row₀.length = 2 * (order₀.val + 1))
    (hlen₁ : row₁.length = 2 * (order₁.val + 1))
    (i₀ : Fin row₀.length) (i₁ : Fin row₁.length) {A : ℝ} (hA : 1 ≤ A)
    (hShort₀ : ∀ k (hk : k < row₀.length), k ≠ i₀.val → (lower (row₀[k]'hk) : ℝ) < A)
    (hShort₁ : ∀ k (hk : k < row₁.length), k ≠ i₁.val → (lower (row₁[k]'hk) : ℝ) < A)
    {n₀ n₁ : ℕ}
    (hn₀ : ((occurrenceFactors z y₀ (roles order₀.val) row₀).eraseIdx i₀.val).prod n₀ ≠ 0)
    (hn₁ : ((occurrenceFactors z y₁ (roles order₁.val) row₁).eraseIdx i₁.val).prod n₁ ≠ 0) :
    0 < n₀ ∧ 0 < n₁ ∧ ((n₀ * n₁ : ℕ) : ℝ) ≤ (2 * A) ^ (10 : ℕ) := by
  have h₀ := erasedOccurrenceProduct_positive_le_short z y₀ (roles order₀.val) row₀
    ((roles_length order₀.val).trans hlen₀.symm) i₀ hA hShort₀ hn₀
  have h₁ := erasedOccurrenceProduct_positive_le_short z y₁ (roles order₁.val) row₁
    ((roles_length order₁.val).trans hlen₁.symm) i₁ hA hShort₁ hn₁
  have hLength : (row₀.length - 1) + (row₁.length - 1) ≤ 10 := by
    have hOrder₀ := order₀.isLt
    have hOrder₁ := order₁.isLt
    omega
  have hBase : 1 ≤ 2 * A := by linarith only [hA]
  refine ⟨h₀.1, h₁.1, ?_⟩
  rw [Nat.cast_mul]
  calc
    _ ≤ (2 * A) ^ (row₀.length - 1) * (2 * A) ^ (row₁.length - 1) :=
      mul_le_mul h₀.2 h₁.2 (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hBase) _)
    _ = (2 * A) ^ ((row₀.length - 1) + (row₁.length - 1)) := (pow_add _ _ _).symm
    _ ≤ (2 * A) ^ (10 : ℕ) := pow_le_pow_right₀ hBase hLength

/-- The selected long index accounts for the single long occurrence.
Every surviving position is short in the no-medium branch. -/
theorem remaining_indices_short_of_noMedium
    {A B : ℝ} (row : List Block) (i : Fin row.length)
    (hBranch : firstMedium A B row = none) (hOne : (longBlocks B row).length = 1)
    (hLong : B < (lower (row[i.val]'i.isLt) : ℝ)) :
    ∀ k (hk : k < row.length), k ≠ i.val → (lower (row[k]'hk) : ℝ) < A := by
  let p (b : Block) : Bool := decide (B < (lower b : ℝ))
  have hHead : p (row[i.val]'i.isLt) := by simp [p, hLong]
  have hLen := ((List.getElem_cons_eraseIdx_perm i.isLt).filter p).length_eq
  rw [List.filter_cons_of_pos hHead, List.length_cons] at hLen
  change (row.filter p).length = 1 at hOne
  have hRest : (row.eraseIdx i.val).filter p = [] :=
    List.length_eq_zero_iff.mp (by omega)
  intro k hk hki
  have hkMem := List.getElem_mem hk
  rcases noMedium_short_or_long hBranch hkMem with hShort | hLong'
  · exact hShort
  · have hmem : row[k] ∈ row.eraseIdx i.val :=
      List.mem_eraseIdx_iff_getElem.mpr ⟨k, hk, hki, rfl⟩
    have hmem' : row[k] ∈ (row.eraseIdx i.val).filter p :=
      List.mem_filter.mpr ⟨hmem, by simp [p, hLong']⟩
    simp [hRest] at hmem'

end
end ImbalancedChen.P3BActualNoMediumShortSupport
