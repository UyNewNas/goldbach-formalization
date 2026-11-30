import ImbalancedChen.P3BActualHBSelectedOccurrence
import ImbalancedChen.P3BActualMediumAuxiliarySW

/-!
# Normalized coefficients for the original Heath–Brown occurrences

Each original role has a one-bounded coefficient on its right-closed
block. Only a dyadic logarithm contributes a nontrivial scalar.
-/

namespace ImbalancedChen.P3BActualNormalizedOccurrences

noncomputable section
open scoped BigOperators ArithmeticFunction
open Part3 P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P3BActualHBSelectedOccurrence P3BActualMediumRoleProfile P3BActualMediumAuxiliarySW
open P3BActualSmoothRoughCutoff

/-- The logarithmic normalization at the upper endpoint of the dyadic block. -/
def occurrenceScalar (r : Role) : Block → ℝ
  | .unit => 1
  | .dyadic k => roleScalar ((2 ^ k : ℕ) : ℝ) r

theorem occurrenceScalar_pos (r : Role) (b : Block) : 0 < occurrenceScalar r b := by
  cases b with
  | unit => exact zero_lt_one
  | dyadic k =>
    cases r with
    | mobius => exact zero_lt_one
    | one => exact zero_lt_one
    | logarithm =>
      have hU : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_pow k 2 (by decide : 0 < (2 : ℕ))
      exact Real.log_pos (by linarith only [hU])

def normalizedOccurrenceFactor (z y : ℝ) (r : Role) (b : Block) : ArithmeticFunction ℂ :=
  ⟨fun n => occurrenceFactor z y r b n / (occurrenceScalar r b : ℂ), by
    rw [ArithmeticFunction.map_zero, zero_div]⟩

theorem normalizedOccurrenceFactor_apply (z y : ℝ) (r : Role) (b : Block) (n : ℕ) :
    normalizedOccurrenceFactor z y r b n =
      occurrenceFactor z y r b n / (occurrenceScalar r b : ℂ) := rfl

theorem occurrenceFactor_apply_eq_scalar_mul (z y : ℝ) (r : Role) (b : Block) (n : ℕ) :
    occurrenceFactor z y r b n =
      (occurrenceScalar r b : ℂ) * normalizedOccurrenceFactor z y r b n := by
  have hne : (occurrenceScalar r b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (occurrenceScalar_pos r b).ne'
  rw [normalizedOccurrenceFactor_apply, mul_comm (occurrenceScalar r b : ℂ), div_mul_cancel₀ _ hne]

private theorem norm_blockValue_le_occurrenceScalar (z y : ℝ) (r : Role) (b : Block) (n : ℕ) :
    ‖blockValue z y r b n‖ ≤ occurrenceScalar r b := by
  by_cases hOwn : Owns b n
  · rw [blockValue, if_pos hOwn]
    cases r with
    | mobius =>
      cases b <;> exact roughMuTrunc_norm_le z y n
    | one =>
      cases b <;> exact roughOneSlot_norm_le z n
    | logarithm =>
      cases b with
      | unit =>
        have hn : n = 1 := hOwn
        subst n
        simp [actual, roughLog, occurrenceScalar]
      | dyadic k =>
        have hn : (2 ^ k : ℕ) < n ∧ n ≤ 2 ^ (k + 1) := hOwn
        have hUp : n ≤ (2 : ℕ) * 2 ^ k := by
          simpa only [pow_succ, mul_comm] using hn.2
        have hUpReal : (n : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hUp
        have hnNat : 0 < n := (Nat.zero_le _).trans_lt hn.1
        have hnPos : (0 : ℝ) < (n : ℝ) := by
          exact_mod_cast hnNat
        have hLog := Real.log_le_log hnPos hUpReal
        change ‖(Real.log (n : ℝ) : ℂ) * roughOneSlot z n‖ ≤ Real.log (2 * ((2 ^ k : ℕ) : ℝ))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg n)]
        calc
          _ ≤ Real.log (n : ℝ) * 1 := mul_le_mul_of_nonneg_left
            (roughOneSlot_norm_le z n) (Real.log_natCast_nonneg n)
          _ ≤ _ := by simpa only [mul_one] using hLog
  · rw [blockValue, if_neg hOwn, norm_zero]
    exact (occurrenceScalar_pos r b).le

theorem norm_normalizedOccurrenceFactor_le_one (z y : ℝ) (r : Role) (b : Block) (n : ℕ) :
    ‖normalizedOccurrenceFactor z y r b n‖ ≤ 1 := by
  rw [normalizedOccurrenceFactor_apply, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (occurrenceScalar_pos r b)]
  exact (div_le_iff₀ (occurrenceScalar_pos r b)).mpr (by
    rw [one_mul]
    exact norm_blockValue_le_occurrenceScalar z y r b n)

theorem blockValue_ne_zero_of_normalizedOccurrenceFactor_ne_zero
    {z y : ℝ} {r : Role} {b : Block} {n : ℕ}
    (hn : normalizedOccurrenceFactor z y r b n ≠ 0) : blockValue z y r b n ≠ 0 := by
  intro hz
  apply hn
  change blockValue z y r b n / (occurrenceScalar r b : ℂ) = 0
  rw [hz, zero_div]

theorem owns_of_normalizedOccurrenceFactor_ne_zero
    {z y : ℝ} {r : Role} {b : Block} {n : ℕ}
    (hn : normalizedOccurrenceFactor z y r b n ≠ 0) : Owns b n := by
  by_contra hOwn
  exact blockValue_ne_zero_of_normalizedOccurrenceFactor_ne_zero hn (if_neg hOwn)

theorem mobius_cutoff_of_normalizedOccurrenceFactor_ne_zero
    {z y : ℝ} {b : Block} {n : ℕ}
    (hn : normalizedOccurrenceFactor z y .mobius b n ≠ 0) : (n : ℝ) ≤ y :=
  (mobius_interval_cutoff (blockValue_ne_zero_of_normalizedOccurrenceFactor_ne_zero hn)).2

def normalizedOccurrenceFactors (z y : ℝ) (rs : List Role) (bs : List Block) :
    List (ArithmeticFunction ℂ) :=
  List.zipWith (normalizedOccurrenceFactor z y) rs bs

theorem normalizedOccurrenceFactors_eraseIdx (z y : ℝ) (rs : List Role) (bs : List Block)
    (i : ℕ) : (normalizedOccurrenceFactors z y rs bs).eraseIdx i =
      normalizedOccurrenceFactors z y (rs.eraseIdx i) (bs.eraseIdx i) := by
  induction rs generalizing bs i with
  | nil => simp [normalizedOccurrenceFactors]
  | cons r rs ih =>
    cases bs with
    | nil => simp [normalizedOccurrenceFactors]
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ i =>
        change normalizedOccurrenceFactor z y r b ::
            (normalizedOccurrenceFactors z y rs bs).eraseIdx i =
          normalizedOccurrenceFactor z y r b ::
            normalizedOccurrenceFactors z y (rs.eraseIdx i) (bs.eraseIdx i)
        rw [ih bs i]

theorem norm_le_one_of_mem_normalizedOccurrenceFactors (z y : ℝ) (rs : List Role)
    (bs : List Block) {f : ArithmeticFunction ℂ} (hf : f ∈ normalizedOccurrenceFactors z y rs bs)
    (n : ℕ) : ‖f n‖ ≤ 1 := by
  induction rs generalizing bs with
  | nil => simp [normalizedOccurrenceFactors] at hf
  | cons r rs ih =>
    cases bs with
    | nil => simp [normalizedOccurrenceFactors] at hf
    | cons b bs =>
      change f ∈ normalizedOccurrenceFactor z y r b :: normalizedOccurrenceFactors z y rs bs at hf
      rcases List.mem_cons.mp hf with rfl | hRest
      · exact norm_normalizedOccurrenceFactor_le_one z y r b n
      · exact ih bs hRest

def occurrenceScalarProduct (rs : List Role) (bs : List Block) : ℝ :=
  (List.zipWith occurrenceScalar rs bs).prod

theorem occurrenceScalarProduct_pos (rs : List Role) (bs : List Block) :
    0 < occurrenceScalarProduct rs bs := by
  induction rs generalizing bs with
  | nil => simp [occurrenceScalarProduct]
  | cons r rs ih =>
    cases bs with
    | nil => simp [occurrenceScalarProduct]
    | cons b bs => exact mul_pos (occurrenceScalar_pos r b) (ih bs)

/-- Scalar extraction from the original list of ordered occurrences. -/
theorem occurrenceFactors_prod_apply_eq_scalar_mul (z y : ℝ) (rs : List Role) (bs : List Block)
    (n : ℕ) :
    (occurrenceFactors z y rs bs).prod n =
      (occurrenceScalarProduct rs bs : ℂ) * (normalizedOccurrenceFactors z y rs bs).prod n := by
  induction rs generalizing bs n with
  | nil => simp [occurrenceFactors, occurrenceScalarProduct, normalizedOccurrenceFactors]
  | cons r rs ih =>
    cases bs with
    | nil => simp [occurrenceFactors, occurrenceScalarProduct, normalizedOccurrenceFactors]
    | cons b bs =>
      change (occurrenceFactor z y r b * (occurrenceFactors z y rs bs).prod) n =
        ((occurrenceScalar r b * occurrenceScalarProduct rs bs : ℝ) : ℂ) *
          (normalizedOccurrenceFactor z y r b * (normalizedOccurrenceFactors z y rs bs).prod) n
      simp only [ArithmeticFunction.mul_apply, Complex.ofReal_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [occurrenceFactor_apply_eq_scalar_mul z y r b d.1, ih bs d.2]
      ring

/-- Every nonzero normalized convolution coefficient has an assignment to
the original right-closed blocks with the same complete product. -/
theorem normalizedOccurrenceFactors_nonzero_owned_word (z y : ℝ) (rs : List Role)
    (bs : List Block) (hlen : rs.length = bs.length) (n : ℕ)
    (hn : (normalizedOccurrenceFactors z y rs bs).prod n ≠ 0) :
    ∃ ps : List ℕ, List.Forall₂ Owns bs ps ∧ ps.prod = n := by
  induction rs generalizing bs n with
  | nil =>
    have hb : bs = [] := List.length_eq_zero_iff.mp hlen.symm
    subst bs
    have hOne : n = 1 := by
      by_contra hne
      exact hn (by simp [normalizedOccurrenceFactors, ArithmeticFunction.one_apply, hne])
    exact ⟨[], List.Forall₂.nil, hOne.symm⟩
  | cons r rs ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hRest : rs.length = bs.length := by simpa only [List.length_cons, Nat.succ.injEq] using hlen
      change (normalizedOccurrenceFactor z y r b * (normalizedOccurrenceFactors z y rs bs).prod) n ≠ 0 at hn
      rw [ArithmeticFunction.mul_apply] at hn
      have hSome : ∃ d ∈ n.divisorsAntidiagonal,
          normalizedOccurrenceFactor z y r b d.1 * (normalizedOccurrenceFactors z y rs bs).prod d.2 ≠ 0 := by
        by_contra hNone
        apply hn
        apply Finset.sum_eq_zero
        intro d hd
        by_contra hTerm
        exact hNone ⟨d, hd, hTerm⟩
      obtain ⟨d, hd, hTerm⟩ := hSome
      obtain ⟨hHead, hTail⟩ := mul_ne_zero_iff.mp hTerm
      obtain ⟨ps, hOwn, hProd⟩ := ih bs hRest d.2 hTail
      refine ⟨d.1 :: ps, List.Forall₂.cons (owns_of_normalizedOccurrenceFactor_ne_zero hHead) hOwn, ?_⟩
      rw [List.prod_cons, hProd]
      exact (Nat.mem_divisorsAntidiagonal.mp hd).1

theorem normalizedOccurrenceFactor_dyadic_apply (z y : ℝ) (r : Role) (k n : ℕ)
    (hU : (1 : ℝ) < ((2 ^ k : ℕ) : ℝ)) :
    normalizedOccurrenceFactor z y r (.dyadic k) n =
      if n ∈ roleCarrier k y r then roleCoefficient z ((2 ^ k : ℕ) : ℝ) r n else 0 := by
  classical
  change blockValue z y r (.dyadic k) n / (roleScalar ((2 ^ k : ℕ) : ℝ) r : ℂ) = _
  rw [blockValue_eq_roleCarrier_mul_coefficient z y r k n hU]
  split_ifs
  · exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (roleScalar_pos hU r).ne')
  · exact zero_div _

/-- The selected nontrivial dyadic role is the literal atom alpha on its
carrier and vanishes, after normalization, off that carrier. -/
theorem normalizedOccurrenceFactor_mul_mellin_eq_attachRole_alpha
    (d : MediumAtom) (K k n : ℕ) (j : Fin 2 → ℕ) (y t : ℝ) (r : Role)
    (hU : (1 : ℝ) < ((2 ^ k : ℕ) : ℝ)) :
    normalizedOccurrenceFactor (chartRoughness K j) y r (.dyadic k) n *
        (n : ℂ) ^ (Complex.I * (t : ℂ)) =
      if n ∈ (attachRole d K k j y t r).alphaCarrier then (attachRole d K k j y t r).alpha n else 0 := by
  classical
  rw [attachRole_alphaCarrier, normalizedOccurrenceFactor_dyadic_apply _ _ _ _ _ hU]
  split_ifs
  · rfl
  · exact zero_mul _

end
end ImbalancedChen.P3BActualNormalizedOccurrences
