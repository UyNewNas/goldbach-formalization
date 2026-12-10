import ImbalancedChen.P5SmoothChartHBDyadicPartition

namespace ImbalancedChen.P5Z.ActualHBSelectedMediumRole
noncomputable section
open Classical
open ActualRoughHeathBrownWords HBRightClosedDyadicRoles
open ActualHBDyadicOccurrenceFamily ActualHBDyadicProductWindow
open ActualHBMediumBranchPartition SmoothChartHBDyadicPartition
open ImbalancedChen.Part3

/-- The actual selected occurrence of a retained chart has its original
ordered role and right-closed interval. The real Mobius cutoff is
intersected with that interval; the logarithm is not silently normalized. -/
theorem selected_medium_role_interval
    {S : Finset ℕ} {N j i : ℕ} {psi : ℝ → ℂ} {R z y A B : ℝ}
    {w : ℕ → ℂ} {bs : List Block}
    (hret : bs ∈ retained S N psi R z y w j)
    (hA : 1 < A) (hsel : firstMedium A B bs = some i) :
    ∃ (hi : i < bs.length) (hr : i < (roles j).length) (k : ℕ),
      bs[i] = .dyadic k ∧ Medium A B bs[i] ∧
      ∀ p : ℕ, blockValue z y (roles j)[i] bs[i] p =
        match (roles j)[i] with
        | .mobius =>
            if (2^k : ℕ) < p ∧
              (p : ℝ) ≤ min ((2^(k+1) : ℕ) : ℝ) y
            then roughMoebiusSlot z p else 0
        | .one =>
            if (2^k : ℕ) < p ∧ p ≤ 2^(k+1)
            then roughOneSlot z p else 0
        | .logarithm =>
            if (2^k : ℕ) < p ∧ p ≤ 2^(k+1)
            then roughLog z p else 0 := by
  obtain ⟨hi, hmed, _⟩ := firstMedium_some hsel
  have hbank : bs ∈ blockWords N (2*(j+1)) :=
    (Finset.mem_filter.mp hret).1
  have hlen := (blockWords_spec N (2*(j+1)) bs hbank).1
  have hr : i < (roles j).length := by
    rw [roles_length, ← hlen]
    exact hi
  have hb : ∃ k, bs[i] = .dyadic k := by
    cases h : bs[i] with
    | unit =>
      have hh := hmed.1
      rw [h] at hh
      have hunit : A ≤ (1 : ℝ) := by simpa [lower] using hh
      exact False.elim ((not_le_of_gt hA) hunit)
    | dyadic k => exact ⟨k, rfl⟩
  obtain ⟨k, hk⟩ := hb
  refine ⟨hi, hr, k, hk, hmed, ?_⟩
  intro p
  rw [hk]
  cases hrole : (roles j)[i] with
  | mobius =>
    by_cases hI : (2^k : ℕ) < p ∧ p ≤ 2^(k+1)
    · have ho : Owns (.dyadic k) p := hI
      by_cases hcut : (p : ℝ) ≤ y
      · have hR : (2^k : ℕ) < p ∧
            (p : ℝ) ≤ min ((2^(k+1) : ℕ) : ℝ) y :=
          ⟨hI.1, le_min (Nat.cast_le.mpr hI.2) hcut⟩
        simp only [blockValue, if_pos ho, actual, roughMuTrunc, if_pos hcut, if_pos hR]
      · have hR : ¬((2^k : ℕ) < p ∧
            (p : ℝ) ≤ min ((2^(k+1) : ℕ) : ℝ) y) :=
          fun h => hcut ((le_min_iff.mp h.2).2)
        simp only [blockValue, if_pos ho, actual, roughMuTrunc, if_neg hcut, if_neg hR]
    · have ho : ¬Owns (.dyadic k) p := hI
      have hR : ¬((2^k : ℕ) < p ∧
          (p : ℝ) ≤ min ((2^(k+1) : ℕ) : ℝ) y) :=
        fun h => hI ⟨h.1, Nat.cast_le.mp ((le_min_iff.mp h.2).1)⟩
      simp only [blockValue, if_neg ho, if_neg hR]
  | one =>
    by_cases hI : (2^k : ℕ) < p ∧ p ≤ 2^(k+1)
    · have ho : Owns (.dyadic k) p := hI
      simp only [blockValue, if_pos ho, actual, if_pos hI]
    · have ho : ¬Owns (.dyadic k) p := hI
      simp only [blockValue, if_neg ho, if_neg hI]
  | logarithm =>
    by_cases hI : (2^k : ℕ) < p ∧ p ≤ 2^(k+1)
    · have ho : Owns (.dyadic k) p := hI
      simp only [blockValue, if_pos ho, actual, if_pos hI]
    · have ho : ¬Owns (.dyadic k) p := hI
      simp only [blockValue, if_neg ho, if_neg hI]

end
end ImbalancedChen.P5Z.ActualHBSelectedMediumRole
