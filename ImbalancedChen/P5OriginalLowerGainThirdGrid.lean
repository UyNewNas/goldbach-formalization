import ImbalancedChen.P5OriginalLowerGainThirdEvaluation

/-! Distinct original history grid rectangles separate the actual rows.
Only rows of the same grid rectangle need explicit comparisons. -/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open Set OriginalU2CoupledRecurrenceSourceOnly
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff)
open scoped BigOperators

namespace LowerGainThreeRow

/-- A row refined from one of the original history grid rectangles. -/
def InHistoryCell (d : LowerGainThreeRow) (mesh : ℕ) (bin : ℕ × ℕ) : Prop :=
  (bin.1 : ℚ) / mesh ≤ d.xl ∧ d.xr ≤ ((bin.1 : ℚ) + 1) / mesh ∧
  (bin.2 : ℚ) / mesh ≤ d.yl ∧ d.yr ≤ ((bin.2 : ℚ) + 1) / mesh

theorem separate_of_distinct_history_cells {d e : LowerGainThreeRow} {mesh : ℕ}
    {bin bin' : ℕ × ℕ} (hm : 0 < mesh) (hd : d.InHistoryCell mesh bin)
    (he : e.InHistoryCell mesh bin') (hneq : bin ≠ bin') : d.Separate e := by
  have endpoint_le {i j : ℕ} (h : i < j) : ((i : ℚ) + 1) / mesh ≤ (j : ℚ) / mesh :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) (by positivity)
  obtain ⟨dxl, dxr, dyl, dyr⟩ := hd
  obtain ⟨exl, exr, eyl, eyr⟩ := he
  by_cases hx : bin.1 = bin'.1
  · have hy : bin.2 ≠ bin'.2 := fun h => hneq (Prod.ext hx h)
    rcases lt_or_gt_of_ne hy with hy | hy
    · exact Or.inr (Or.inr (Or.inl (dyr.trans ((endpoint_le hy).trans eyl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (eyr.trans ((endpoint_le hy).trans dyl)))))
  · rcases lt_or_gt_of_ne hx with hx | hx
    · exact Or.inl (dxr.trans ((endpoint_le hx).trans exl))
    · exact Or.inr (Or.inl (exr.trans ((endpoint_le hx).trans dxl)))

/-- The integer sum needs explicit separation checks only within each
original history grid rectangle, including refined diagonal rectangles. -/
theorem sum_checked_credit_le_on_history_grid (S : CompactStart) {ι : Type*}
    (cells : Finset ι) (row : ι → LowerGainThreeRow) (credit : ι → ℤ)
    (read : ℕ → OriginalNode) (mesh : ℕ) (hm : 0 < mesh) (bin : ι → ℕ × ℕ)
    (hbin : ∀ i ∈ cells, (row i).InHistoryCell mesh (bin i))
    (hg : ∀ i ∈ cells, (row i).geometryCheck (startCutoff S.start) = true)
    (hr : ∀ i ∈ cells, ∀ j ≤ (row i).readThrough, read j = originalFinalNodes j)
    (hc : ∀ i ∈ cells, (row i).creditCheck read (credit i) = true)
    (hs : (↑cells : Set ι).Pairwise (fun i j => bin i = bin j → (row i).Separate (row j))) :
    (∑ i ∈ cells, (credit i : ℝ) / 2 ^ 160) ≤ lowerGainFullThreeIntegral S := by
  apply sum_checked_credit_le S cells row credit read hg hr hc
  intro i hi j hj hij
  by_cases h : bin i = bin j
  · exact hs hi hj hij h
  · exact separate_of_distinct_history_cells hm (hbin i hi) (hbin j hj) h

end LowerGainThreeRow
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
