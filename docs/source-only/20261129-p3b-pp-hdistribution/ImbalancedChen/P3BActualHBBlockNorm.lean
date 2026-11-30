import ImbalancedChen.P5ActualHBDyadicOccurrenceFamily

/-! The original ordered block word pays one logarithm. -/

namespace ImbalancedChen.P3BActualHBBlockNorm

noncomputable section
open scoped BigOperators
open Part3
open P5Z.LiteralHeathBrownOccurrenceWords P5Z.ActualRoughHeathBrownWords
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicOccurrenceFamily

private theorem norm_blockValue_le (z y L : ℝ) (hL : 1 ≤ L)
    (r : Role) (b : Block) (p : ℕ) (hp : Real.log (p : ℝ) ≤ L) :
    ‖blockValue z y r b p‖ ≤ if r = .logarithm then L else 1 := by
  by_cases hOwn : Owns b p
  · rw [blockValue, if_pos hOwn]
    cases r with
    | mobius => simpa [actual] using roughMuTrunc_norm_le z y p
    | one => simpa [actual] using roughOneSlot_norm_le z p
    | logarithm =>
      simp only [actual, roughLog, if_true, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg p)]
      calc
        _ ≤ Real.log (p : ℝ) * 1 := mul_le_mul_of_nonneg_left
          (roughOneSlot_norm_le z p) (Real.log_natCast_nonneg _)
        _ ≤ _ := by simpa only [mul_one] using hp
  · rw [blockValue, if_neg hOwn, norm_zero]
    split_ifs
    · exact zero_le_one.trans hL
    · exact zero_le_one

private theorem norm_assignedWeight_le (z y L : ℝ) (hL : 1 ≤ L) (rs : List Role) :
    ∀ (bs : List Block) (ps : List ℕ), (∀ p ∈ ps, Real.log (p : ℝ) ≤ L) →
      ‖assignedWeight z y rs bs ps‖ ≤ L^(rs.count .logarithm) := by
  induction rs with
  | nil =>
    intro bs ps _
    cases bs <;> cases ps <;> simp [assignedWeight]
  | cons r rs ih =>
    intro bs ps hps
    have hL' : 0 ≤ L := zero_le_one.trans hL
    cases bs with
    | nil => simpa only [assignedWeight, norm_zero] using pow_nonneg hL' ((r :: rs).count .logarithm)
    | cons b bs =>
      cases ps with
      | nil =>
        simpa only [assignedWeight, norm_zero] using pow_nonneg hL' ((r :: rs).count .logarithm)
      | cons p ps =>
        have htail := ih bs ps (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        have hhead := norm_blockValue_le z y L hL r b p (hps p (by simp))
        simp only [assignedWeight, norm_mul]
        by_cases hr : r = .logarithm
        · subst r
          rw [List.count_cons_self, pow_succ]
          simp only [if_true] at hhead
          exact (mul_le_mul hhead htail (norm_nonneg _) hL').trans_eq (mul_comm _ _)
        · rw [List.count_cons_of_ne hr]
          rw [if_neg hr] at hhead
          simpa only [one_mul] using mul_le_mul hhead htail (norm_nonneg _) zero_le_one

theorem norm_blockCoefficient_le_log_mul_card
    (z y : ℝ) (order n : ℕ) (bs : List Block) :
    ‖blockCoefficient z y order n bs‖ ≤
      (1 + Real.log (n : ℝ)) * (factorTuples (2 * (order + 1)) n).card := by
  let L := 1 + Real.log (n : ℝ)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have hCount : (roles order).count .logarithm = 1 := by
    simp [roles, List.count_replicate]
  unfold blockCoefficient
  calc
    _ ≤ ∑ ps ∈ factorTuples (2 * (order + 1)) n,
        ‖assignedWeight z y (roles order) bs ps‖ := norm_sum_le _ _
    _ ≤ ∑ _ps ∈ factorTuples (2 * (order + 1)) n, L := by
      apply Finset.sum_le_sum
      intro ps hps
      have hlog (p : ℕ) (hp : p ∈ ps) : Real.log (p : ℝ) ≤ L := by
        obtain ⟨hPos, hBound⟩ := actual_factor_bound hps hp
        exact (Real.log_le_log (by exact_mod_cast hPos) (by exact_mod_cast hBound)).trans
          (le_add_of_nonneg_left zero_le_one)
      simpa only [hCount, pow_one] using norm_assignedWeight_le z y L hL (roles order) bs ps hlog
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_comm _ _

end
end ImbalancedChen.P3BActualHBBlockNorm
