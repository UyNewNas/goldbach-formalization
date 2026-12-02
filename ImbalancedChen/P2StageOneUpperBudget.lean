import ImbalancedChen.P2OriginalCertificateBudgetAssembly

/-!
# Stage I upper budget: the original first sixteen savings and both reserves

Source: the frozen 2026-11-06 numerical appendix, upper-density table and
directed base endpoints. This is the separate F036-S1 scalar statement for
K1 = 6.761766. The original twenty-two-entry budget and its constant are
unchanged. The full compact integral, actual retained gains, historical
policy identity, and physical density are not established by scalar arithmetic.

The actual finite coefficient consumer still needs its two distinct reserve
estimates. In particular, this file does not discard any policy action or
identify positive rational lower endpoints with actual nonnegative gains.
-/

namespace ImbalancedChen.P2StageOneUpperBudget

open scoped BigOperators

/-- The first sixteen slots of the unchanged original twenty-two-entry table. -/
def retainedIndex (j : Fin 16) : Fin 22 := ⟨j.val, by omega⟩

/-- The readable lower endpoints from rows G1 through G16, in source order. -/
def readableSaving : Fin 16 → ℚ := fun j =>
  (![3507783546602, 1005163763573, 136378695993, 96281257455,
    4209783419, 3908979560, 1525398138, 187855687, 387157212,
    236377744, 846201484, 500857555, 50721206, 11743733,
    94105689, 1543640141] : Fin 16 → ℚ) j / 10^14

/-- The sum of the four readable upper endpoints; the complete tail occurs once. -/
def readableBase : ℚ :=
  (668896321070235 + 76020940667 + 11960259849166 + 12313775) / 10^14

def readableRawUpper : ℚ := readableBase - ∑ j, readableSaving j

/-- The same subset, read directly from the original exact endpoint table. -/
def retainedRawUpper : ℚ :=
  (∑ i, P2OriginalCertificateBudget.baseUpper i) -
    ∑ j, P2OriginalCertificateBudget.savingLower (retainedIndex j)

noncomputable def upperCap : ℝ := 3380883 / 500000

/-- Each readable endpoint is directed below its corresponding original slot. -/
theorem readable_saving_le_original (j : Fin 16) :
    readableSaving j ≤ P2OriginalCertificateBudget.savingLower (retainedIndex j) := by
  fin_cases j <;>
    norm_num [readableSaving, retainedIndex, P2OriginalCertificateBudget.savingLower]

theorem readableRawUpper_eq :
    readableRawUpper = (676173504088652 / 10^14 : ℚ) := by
  norm_num [readableRawUpper, readableBase, readableSaving, Fin.sum_univ_succ]

/-- Reuse the original four-cost certificate arithmetic and all sixteen
directed slot comparisons; no new endpoint is silently substituted. -/
theorem retainedRawUpper_le_readableRawUpper :
    retainedRawUpper ≤ readableRawUpper := by
  have hb : (∑ i, P2OriginalCertificateBudget.baseUpper i) ≤ readableBase := by
    have h := P2OriginalCertificateBudget.baseUpper_readable_bound_F031.le
    norm_num [readableBase] at ⊢
    exact h
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => readable_saving_le_original j)
  exact sub_le_sub hb hs

/-- F036-S1: the readable budget pays both original independent reserves
and leaves a strict margin greater than 6.39e-6. F103-S1 uses this same fact. -/
theorem upper_slack_F036_S1 :
    (639 : ℝ) / 10^8 <
      upperCap - (readableRawUpper : ℝ) -
        2 * (P2OriginalCertificateBudget.upperReserve : ℝ) ∧
      (0 : ℝ) < 639 / 10^8 := by
  rw [readableRawUpper_eq]
  norm_num [upperCap, P2OriginalCertificateBudget.upperReserve]

/-- The original exact first-sixteen endpoint budget satisfies the same cap. -/
theorem original_retained_with_both_reserves_lt_upperCap :
    (retainedRawUpper : ℝ) +
      (P2OriginalCertificateBudget.upperReserve : ℝ) +
      (P2OriginalCertificateBudget.upperReserve : ℝ) < upperCap := by
  have hret : (retainedRawUpper : ℝ) ≤ (readableRawUpper : ℝ) := by
    exact_mod_cast retainedRawUpper_le_readableRawUpper
  linarith only [hret, upper_slack_F036_S1.1, upper_slack_F036_S1.2]

/-- The selected cap is strictly below the existing action-table certification
limit K*. This comparison does not itself establish any action-table theorem. -/
theorem upperCap_lt_action_certification_limit :
    upperCap < (6761767 / 1000000 : ℝ) := by
  norm_num [upperCap]

end ImbalancedChen.P2StageOneUpperBudget

#print axioms ImbalancedChen.P2StageOneUpperBudget.readable_saving_le_original
#print axioms ImbalancedChen.P2StageOneUpperBudget.readableRawUpper_eq
#print axioms ImbalancedChen.P2StageOneUpperBudget.retainedRawUpper_le_readableRawUpper
#print axioms ImbalancedChen.P2StageOneUpperBudget.upper_slack_F036_S1
#print axioms ImbalancedChen.P2StageOneUpperBudget.original_retained_with_both_reserves_lt_upperCap
#print axioms ImbalancedChen.P2StageOneUpperBudget.upperCap_lt_action_certification_limit
