import ImbalancedChen.P5OriginalStartsFullVonMangoldtTail
import ImbalancedChen.P2OriginalLowerRoundedCellOwnership

/-!
The retained-cell decomposition of the actual lower starts singleton
error, both on its full physical carrier and with the original
complete-modulus cutoff left inside the local kernel.
-/

namespace ImbalancedChen.P5OriginalStartsSmoothTail

noncomputable section
open scoped Classical BigOperators
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open P2LowerFiniteCellRounding (cell)
open P2LowerFiniteCellBetaCompiler (rho support)
open P2OriginalLowerRoundedCellOwnership
open P5OriginalStartsCommonBetaCount P5OriginalStartsClassicalTail

/-- The full normalized von Mangoldt error in the genuine owner-cell
partition. Its modulus and complete-product discrepancy remain literal. -/
theorem compiledSmoothFullVonMangoldtPP_eq_sum_retained_cells
    (kappa epsilon : ℝ) (N : ℕ) (z tau : ℝ) (policy : List ℕ → Bool) :
    let cap := commonCap N
    let w := commonPresieve epsilon N
    let L := commonBetaLevel epsilon N
    compiledSmoothFullVonMangoldtPP kappa epsilon N z tau policy =
      ∑ word ∈ retainedLabels policy N cap w z tau,
        ∑ s ∈ actualSmallRosserSupport N cap w,
          ∑ d ∈ cell N cap w z tau (retainedCellOwner policy N cap w z tau word),
            rho policy N cap w z tau L (s * d) *
              finitePrimitiveDiscrepancy (Finset.range (2 * N + 1))
                (singletonSmoothMangoldtWeight kappa N) N (s * d) :=
  rounded_root_sum_by_retained_cells policy N (commonCap N) (commonPresieve epsilon N) z tau
    (commonBetaLevel epsilon N) (fun q => finitePrimitiveDiscrepancy (Finset.range (2 * N + 1))
      (singletonSmoothMangoldtWeight kappa N) N q)


private theorem compiledSmoothVonMangoldtTailPP_eq_sum_filtered_support
    (B kappa epsilon : ℝ) (N : ℕ) (z tau : ℝ) (policy : List ℕ → Bool) :
    let cap := commonCap N
    let w := commonPresieve epsilon N
    let L := commonBetaLevel epsilon N
    compiledSmoothVonMangoldtTailPP B kappa epsilon N z tau policy =
      ∑ q ∈ (support N cap w z).filter (fun q => panModulusCutoff N B < q),
        rho policy N cap w z tau L q *
          finitePrimitiveDiscrepancy (Finset.range (2 * N + 1))
            (singletonSmoothMangoldtWeight kappa N) N q := by
  dsimp only
  unfold compiledSmoothVonMangoldtTailPP
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q hq hnot
  have hz : rho policy N (commonCap N) (commonPresieve epsilon N) z tau
      (commonBetaLevel epsilon N) q = 0 := by
    by_contra hn
    exact hnot (Finset.mem_filter.mpr ⟨hq, hn⟩)
  rw [hz, zero_mul]

/-- The full error is the exact short-modulus sum plus the original tail.
The normalized tail-to-full estimate therefore pays the literal signed
short-modulus discrepancy with the same singleton weight. -/
theorem compiledSmoothFullVonMangoldtPP_eq_short_add_tail
    (B kappa epsilon : ℝ) (N : ℕ) (z tau : ℝ) (policy : List ℕ → Bool) :
    let cap := commonCap N
    let w := commonPresieve epsilon N
    let L := commonBetaLevel epsilon N
    compiledSmoothFullVonMangoldtPP kappa epsilon N z tau policy =
      (∑ q ∈ (support N cap w z).filter (fun q => q ≤ panModulusCutoff N B),
        rho policy N cap w z tau L q *
          finitePrimitiveDiscrepancy (Finset.range (2 * N + 1))
            (singletonSmoothMangoldtWeight kappa N) N q) +
        compiledSmoothVonMangoldtTailPP B kappa epsilon N z tau policy := by
  dsimp only
  rw [compiledSmoothVonMangoldtTailPP_eq_sum_filtered_support,
    compiledSmoothFullVonMangoldtPP]
  simpa only [not_le] using
    (Finset.sum_filter_add_sum_filter_not
      (s := support N (commonCap N) (commonPresieve epsilon N) z)
      (p := fun q => q ≤ panModulusCutoff N B)
      (f := fun q => rho policy N (commonCap N) (commonPresieve epsilon N) z tau
        (commonBetaLevel epsilon N) q *
        finitePrimitiveDiscrepancy (Finset.range (2 * N + 1))
          (singletonSmoothMangoldtWeight kappa N) N q)).symm

/-- Exact same-rho cell decomposition of the original tail. The cutoff
is on the full modulus s*d, and is evaluated before any analytical
estimate of the local discrepancy. -/
theorem compiledSmoothVonMangoldtTailPP_eq_sum_retained_cells
    (B kappa epsilon : ℝ) (N : ℕ) (z tau : ℝ) (policy : List ℕ → Bool) :
    let cap := commonCap N
    let w := commonPresieve epsilon N
    let L := commonBetaLevel epsilon N
    compiledSmoothVonMangoldtTailPP B kappa epsilon N z tau policy =
      ∑ word ∈ retainedLabels policy N cap w z tau,
        ∑ s ∈ actualSmallRosserSupport N cap w,
          ∑ d ∈ cell N cap w z tau (retainedCellOwner policy N cap w z tau word),
            rho policy N cap w z tau L (s * d) *
              (if panModulusCutoff N B < s * d then
                finitePrimitiveDiscrepancy (Finset.range (2 * N + 1))
                  (singletonSmoothMangoldtWeight kappa N) N (s * d)
               else 0) := by
  let cap := commonCap N
  let w := commonPresieve epsilon N
  let L := commonBetaLevel epsilon N
  let coe := rho policy N cap w z tau L
  let T := support N cap w z
  let U := T.filter (fun q => panModulusCutoff N B < q)
  let Q := compiledTailModuli B epsilon N z tau policy
  let F := fun q => finitePrimitiveDiscrepancy (Finset.range (2 * N + 1))
    (singletonSmoothMangoldtWeight kappa N) N q
  have hdrop : (∑ q ∈ Q, coe q * F q) = ∑ q ∈ U, coe q * F q :=
    compiledSmoothVonMangoldtTailPP_eq_sum_filtered_support B kappa epsilon N z tau policy
  have hroot : (∑ q ∈ U, coe q * F q) =
      ∑ q ∈ T, coe q * (if panModulusCutoff N B < q then F q else 0) := by
    dsimp only [U]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hb : panModulusCutoff N B < q <;> simp [hb]
  exact hdrop.trans (hroot.trans
    (rounded_root_sum_by_retained_cells policy N cap w z tau L
      (fun q => if panModulusCutoff N B < q then F q else 0)))

end
end ImbalancedChen.P5OriginalStartsSmoothTail
