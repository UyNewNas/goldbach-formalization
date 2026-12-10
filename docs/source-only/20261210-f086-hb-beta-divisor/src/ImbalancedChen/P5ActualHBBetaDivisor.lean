import ImbalancedChen.P5ActualHBNormalizedConvolution

namespace ImbalancedChen.P5Z.ActualHBBetaDivisor
noncomputable section
open Classical
open scoped BigOperators
open LiteralHeathBrownOccurrenceWords ActualRoughHeathBrownWords
open HBRightClosedDyadicRoles ActualHBDyadicOccurrenceFamily
open ActualHBMediumBranchPartition SmoothChartHBDyadicPartition
open ImbalancedChen.Part3

/-- Count the literal list carrier directly, without importing a second
Fin-function tuple bank or identifying repeated occurrences. -/
theorem factorTuples_card_le_divisor_pow (r n : ℕ) :
    (factorTuples r n).card ≤ n.divisors.card ^ r := by
  induction r generalizing n with
  | zero =>
    by_cases hn : n = 1 <;> simp [factorTuples,hn]
  | succ r ih =>
    calc
      _ ≤ ∑ d ∈ n.divisorsAntidiagonal, (factorTuples r d.2).card := by
        rw [factorTuples]
        exact Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
      _ = ∑ d ∈ n.divisors, (factorTuples r d).card :=
        Nat.sum_divisorsAntidiagonal' (fun _ d => (factorTuples r d).card)
      _ ≤ ∑ d ∈ n.divisors, n.divisors.card ^ r := by
        apply Finset.sum_le_sum
        intro d hd
        exact (ih d).trans (Nat.pow_le_pow_left
          (Finset.card_le_card (Nat.divisors_subset_of_dvd
            (Nat.mem_divisors.mp hd).2 (Nat.mem_divisors.mp hd).1)) r)
      _ = n.divisors.card ^ (r+1) := by
        simp [pow_succ,mul_comm]

private theorem block_norm_le (z y : ℝ) (role : Role) (b : Block)
    {p T : ℕ} (hp : 0 < p) (hT : p ≤ T) :
    ‖blockValue z y role b p‖ ≤ max 1 (Real.log (T : ℝ)) := by
  by_cases ho : Owns b p
  · rw [blockValue, if_pos ho]
    cases role with
    | mobius => exact (roughMuTrunc_norm_le z y p).trans (le_max_left _ _)
    | one => exact (roughOneSlot_norm_le z p).trans (le_max_left _ _)
    | logarithm =>
      change ‖(Real.log (p : ℝ) : ℂ) * roughOneSlot z p‖ ≤ _
      have hl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
      have hlog := Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hT : (p : ℝ) ≤ T)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
      exact (mul_le_mul_of_nonneg_left (roughOneSlot_norm_le z p) hl).trans
        (by rw [mul_one]; exact hlog.trans (le_max_right _ _))
  · rw [blockValue, if_neg ho, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)

private theorem assigned_norm_le (z y : ℝ) (T : ℕ) :
    ∀ (ps : List ℕ) (rs : List Role) (bs : List Block),
      (∀ p ∈ ps, 0 < p ∧ p ≤ T) →
      ‖assignedWeight z y rs bs ps‖ ≤ (max 1 (Real.log (T : ℝ))) ^ ps.length := by
  intro ps
  induction ps with
  | nil =>
    intro rs bs _
    cases rs <;> cases bs <;> simp [assignedWeight]
  | cons p ps ih =>
    intro rs bs hp
    have hC : 0 ≤ max 1 (Real.log (T : ℝ)) := zero_le_one.trans (le_max_left _ _)
    cases rs with
    | nil => simp [assignedWeight,pow_nonneg hC]
    | cons role rs =>
      cases bs with
      | nil => simp [assignedWeight,pow_nonneg hC]
      | cons b bs =>
        have hhead := hp p (by simp)
        have ht := ih rs bs (fun q hq => hp q (List.mem_cons_of_mem p hq))
        rw [assignedWeight,norm_mul,List.length_cons,pow_succ']
        exact mul_le_mul (block_norm_le z y role b hhead.1 hhead.2) ht
          (norm_nonneg _) hC

/-- The exact complementary coefficient from selected_normalized_convolution,
normalized by ONE fixed positive scalar for the entire range m<=T.
No log factor is treated as divisor bounded without normalization. -/
theorem complement_beta_divisor_bound
    (z y : ℝ) (j i T : ℕ) (bs : List Block) (hj : j < 3) :
    let r := 2*(j+1)-1
    let L : ℝ := (max 1 (Real.log (T : ℝ))) ^ r
    let betaRaw : ℕ → ℂ := fun m =>
      ∑ qs ∈ factorTuples r m,
        assignedWeight z y ((roles j).eraseIdx i) (bs.eraseIdx i) qs
    let beta : ℕ → ℂ := fun m => betaRaw m / (L : ℂ)
    0 < L ∧ (∀ m, betaRaw m = (L : ℂ) * beta m) ∧
      ∀ m : ℕ, m ≤ T → ‖beta m‖ ≤ (m.divisors.card : ℝ)^5 := by
  dsimp only
  let r := 2*(j+1)-1
  let C : ℝ := max 1 (Real.log (T : ℝ))
  have hC : 1 ≤ C := le_max_left _ _
  have hL : 0 < C^r := pow_pos (zero_lt_one.trans_le hC) _
  have hne : ((C^r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  refine ⟨hL,?_,?_⟩
  · intro m
    exact (mul_div_cancel₀ _ hne).symm
  · intro m hm
    change ‖(∑ qs ∈ factorTuples r m, assignedWeight z y ((roles j).eraseIdx i)
        (bs.eraseIdx i) qs) / ((C^r : ℝ) : ℂ)‖ ≤ _
    have hraw : ‖∑ qs ∈ factorTuples r m, assignedWeight z y ((roles j).eraseIdx i)
        (bs.eraseIdx i) qs‖ ≤ (m.divisors.card : ℝ)^r * C^r := by
      calc
        _ ≤ ∑ qs ∈ factorTuples r m, ‖assignedWeight z y ((roles j).eraseIdx i) (bs.eraseIdx i) qs‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _qs ∈ factorTuples r m, C^r := by
          apply Finset.sum_le_sum
          intro qs hqs
          have hs := factorTuples_spec r m qs hqs
          have h := assigned_norm_le z y T qs ((roles j).eraseIdx i) (bs.eraseIdx i)
            (fun p hp => ⟨hs.2.2 p hp,(HBRightClosedDyadicRoles.actual_factor_bound hqs hp).2.trans hm⟩)
          simpa only [C, hs.1] using h
        _ = ((factorTuples r m).card : ℝ) * C^r := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast factorTuples_card_le_divisor_pow r m) hL.le
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
    have hbound := (div_le_iff₀ hL).2 hraw
    by_cases hz : m = 0
    · subst m
      have hr : 0 < r := by dsimp [r]; omega
      simpa [Nat.divisors_zero,zero_pow hr.ne'] using hbound
    · have hcard : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hz⟩⟩
      have hr : r ≤ 5 := by dsimp [r]; omega
      exact hbound.trans (pow_le_pow_right₀ (by exact_mod_cast hcard) hr)

end
end ImbalancedChen.P5Z.ActualHBBetaDivisor
