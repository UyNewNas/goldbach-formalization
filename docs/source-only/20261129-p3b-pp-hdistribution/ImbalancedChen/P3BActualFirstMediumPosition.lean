import ImbalancedChen.P5ActualHBMediumBranchPartition

/-! The first medium index of the combined bank is a typed position in
one of the two original groups. Its right-closed dyadic block is literal. -/

namespace ImbalancedChen.P3BActualFirstMediumPosition

open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicProductWindow
open P5Z.ActualHBMediumBranchPartition

private theorem medium_is_nontrivial_dyadic {A B : ℝ} (hA : 1 < A) {b : Block}
    (hb : Medium A B b) : ∃ k : ℕ, b = .dyadic k ∧ (1 : ℝ) < ((2^k : ℕ) : ℝ) := by
  cases b with
  | unit =>
    have h := hb.1
    norm_num [lower] at h
    exact (not_le_of_gt hA h).elim
  | dyadic k => exact ⟨k, rfl, hA.trans_le hb.1⟩

theorem firstMedium_append_original_position {A B : ℝ} (hA : 1 < A)
    {left right : List Block} {n : ℕ} (hFirst : firstMedium A B (left ++ right) = some n) :
    (∃ (i : Fin left.length) (k : ℕ), n = i.val ∧ left[i.val] = .dyadic k ∧
      Medium A B left[i.val] ∧ (1 : ℝ) < ((2^k : ℕ) : ℝ)) ∨
    (∃ (i : Fin right.length) (k : ℕ), n = left.length + i.val ∧ right[i.val] = .dyadic k ∧
      Medium A B right[i.val] ∧ (1 : ℝ) < ((2^k : ℕ) : ℝ) ∧
      ∀ s (hs : s < left.length), ¬ Medium A B left[s]) := by
  obtain ⟨hn, hMed, hBefore⟩ := firstMedium_some hFirst
  by_cases hLeft : n < left.length
  · have hMedL : Medium A B left[n] := by
      simpa only [List.getElem_append_left hLeft] using hMed
    obtain ⟨k, hk, hnk⟩ := medium_is_nontrivial_dyadic hA hMedL
    exact Or.inl ⟨⟨n, hLeft⟩, k, rfl, hk, hMedL, hnk⟩
  · have hnLo : left.length ≤ n := Nat.le_of_not_gt hLeft
    have hnHi : n < left.length + right.length := by simpa only [List.length_append] using hn
    have hi : n - left.length < right.length := by omega
    have hMedR : Medium A B right[n - left.length] := by
      simpa only [List.getElem_append_right hnLo] using hMed
    obtain ⟨k, hk, hnk⟩ := medium_is_nontrivial_dyadic hA hMedR
    refine Or.inr ⟨⟨n - left.length, hi⟩, k, by dsimp; omega, hk, hMedR, hnk, ?_⟩
    intro s hs
    simpa only [List.getElem_append_left hs] using hBefore s (hs.trans_le hnLo)

end ImbalancedChen.P3BActualFirstMediumPosition
