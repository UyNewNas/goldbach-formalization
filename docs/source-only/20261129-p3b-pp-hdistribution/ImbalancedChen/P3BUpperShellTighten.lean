import ImbalancedChen.P3BUpperShellSource
import Mathlib.Tactic

/-!
# Tighten the physical upper shell to an N-based source difference

The finite geometry first lands in S_b(Y) \ S_b(N-1).  The only
possible element of S_b(N) missing from S_b(N-1) is the complete product
N itself.  Hence the physical shell is bounded by S_b(Y) \ S_b(N), plus
one boundary integer.  This avoids a separate asymptotic scale theorem
for N-1.
-/

namespace ImbalancedChen.P3BUpperShell

noncomputable section

/-- The source shell with inner endpoint N-1 injects into the shell with
inner endpoint N after adjoining the one possible product N. -/
theorem source_shell_pred_card_le_source_shell_add_one
    {b : ℝ} {N Y : ℕ} :
    (realHalfProductSource b Y 0 \
      realHalfProductSource b (N - 1) 0).card ≤
      (realHalfProductSource b Y 0 \
        realHalfProductSource b N 0).card + 1 := by
  classical
  let A := realHalfProductSource b Y 0
  let B := realHalfProductSource b N 0
  let C := realHalfProductSource b (N - 1) 0
  have hmaps : Set.MapsTo id (↑(A \ C) : Set ℕ)
      (↑(insert N (A \ B)) : Set ℕ) := by
    intro m hm
    have hm' : m ∈ A \ C := hm
    rcases Finset.mem_sdiff.mp hm' with ⟨hmA, hmC⟩
    by_cases hmN : m = N
    · subst m
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert.mpr
      right
      apply Finset.mem_sdiff.mpr
      refine ⟨hmA, ?_⟩
      intro hmB
      rcases mem_realHalfProductSource.mp hmB with
        ⟨hmLe, hmLower, hmReceiver⟩
      apply hmC
      apply mem_realHalfProductSource.mpr
      refine ⟨?_, hmLower, hmReceiver⟩
      change m ≤ N - 1
      omega
  have hinj : Set.InjOn id (↑(A \ C) : Set ℕ) := by
    intro x hx y hy hxy
    exact hxy
  have hcard : (A \ C).card ≤ (insert N (A \ B)).card :=
    Finset.card_le_card_of_injOn id hmaps hinj
  have hinsert : (insert N (A \ B)).card ≤ (A \ B).card + 1 := by
    by_cases hN : N ∈ A \ B <;> simp [hN]
  exact hcard.trans hinsert

/-- Final finite wall-3 contract with natural inner endpoint N.  All
source multiplicities and the closed physical product boundary are
retained; the only loss is the explicit single value N. -/
theorem local_upper_shell_card_le_source_shell_at_N_add_one
    {b T width : ℝ} {N Y : ℕ}
    (hN : 2 ≤ N) (hwidth : 0 < width)
    (hY : Real.exp width * (N : ℝ) ≤ (Y : ℝ)) :
    (localizedUpperShellCore b N T width).card ≤
      (realHalfProductSource b Y 0 \
        realHalfProductSource b N 0).card + 1 := by
  exact (local_upper_shell_card_le_source_shell hN hwidth hY).trans
    source_shell_pred_card_le_source_shell_add_one

end
end ImbalancedChen.P3BUpperShell

#print axioms ImbalancedChen.P3BUpperShell.source_shell_pred_card_le_source_shell_add_one
#print axioms ImbalancedChen.P3BUpperShell.local_upper_shell_card_le_source_shell_at_N_add_one
