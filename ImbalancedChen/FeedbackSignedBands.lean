import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Lean.Elab.Tactic.Omega

namespace ImbalancedChen.FeedbackSignedBands

-- Twice the exact signed weight Gamma1-Gamma2-Gamma3-Gamma4+sum Gamma5..21
-- from the frozen Appendix E band-counts table. The binomial term is doubled.
def doubledWeight (A B C D : ℤ) : ℤ :=
  2 * (4 + (if A = 0 then 1 else 0)
    - (A+B+C+D) - (A+B) - (A+B+C)
    + A*C + max (A-1) 0 + (if 1 ≤ A then B else 0)
    + (if A = 0 then max (B+C-2) 0 else 0)
    + (if A = 0 ∧ 2 ≤ B then C+D else 0)
    + (if A = 0 ∧ B = 1 then max (C-1) 0 else 0)
    + (if 2 ≤ A then D else 0)
    + (if A = 1 ∧ 1 ≤ B then C+D else 0)
    + (if A = 1 ∧ B = 0 then max (C+D-1) 0 else 0)
    + (if A = 0 ∧ B = 1 ∧ 1 ≤ C then D else 0)
    + (if A = 0 ∧ B = 0 then max (C-3) 0 else 0)
    + (if A = 0 ∧ B = 0 ∧ 3 ≤ C then D else 0)
    + (if A = 0 ∧ B = 0 ∧ C = 2 then max (D-1) 0 else 0)
    + (if A = 0 ∧ B = 1 ∧ C = 0 then max (D-2) 0 else 0)
    + (if A = 0 ∧ B = 0 ∧ C = 1 then max (D-3) 0 else 0)
    + (if A = 0 ∧ B = 0 ∧ C = 0 then max (D-5) 0 else 0))
    + (A+B)*(A+B-1)

def caseWeight (A B C D : ℤ) : ℤ :=
  if 2 ≤ A then (A+B-2)*(A+B-3)+2*(A-2)*C
  else if A=1 then
    if 1≤B then (B-1)*(B-2) else 2*max (1-C-D) 0
  else if 2≤B then (B-2)*(B-3)
  else if B=1 then
    if 1≤C then 0 else 2*max (2-D) 0
  else if 3≤C then 0
  else if C=2 then 2*max (1-D) 0
  else if C=1 then 2*max (3-D) 0
  else 2*max (5-D) 0

theorem case_identity (A B C D : ℤ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    doubledWeight A B C D = caseWeight A B C D := by
  by_cases h2 : 2 ≤ A
  · have h0 : A ≠ 0 := by omega
    have h1 : A ≠ 1 := by omega
    have hge : 1 ≤ A := by omega
    have hm : 0 ≤ A-1 := by omega
    simp [doubledWeight, caseWeight, h2, h0, h1, hge, max_eq_left hm]
    <;> ring
  · have hsmall : A ≤ 1 := by omega
    interval_cases A
    · by_cases hB2 : 2 ≤ B
      · have hB0 : B ≠ 0 := by omega
        have hB1 : B ≠ 1 := by omega
        have hm : 0 ≤ B+C-2 := by omega
        simp [doubledWeight, caseWeight, hB2, hB0, hB1, max_eq_left hm]
        <;> ring
      · have hBsmall : B ≤ 1 := by omega
        interval_cases B
        · by_cases hC3 : 3 ≤ C
          · have hC0 : C ≠ 0 := by omega
            have hC1 : C ≠ 1 := by omega
            have hC2 : C ≠ 2 := by omega
            have hm1 : 0 ≤ C-2 := by omega
            have hm2 : 0 ≤ C-3 := by omega
            simp [doubledWeight, caseWeight, hC3, hC0, hC1, hC2,
              max_eq_left hm1, max_eq_left hm2]
            <;> omega
          · have hCsmall : C ≤ 2 := by omega
            interval_cases C <;> norm_num [doubledWeight, caseWeight] <;> omega
        · by_cases hC1 : 1 ≤ C
          · have hC0 : C ≠ 0 := by omega
            have hm1 : 0 ≤ 1+C-2 := by omega
            have hm2 : 0 ≤ C-1 := by omega
            simp [doubledWeight, caseWeight, hC1, hC0, max_eq_left hm1, max_eq_left hm2]
            <;> omega
          · have hC0 : C=0 := by omega
            subst C
            norm_num [doubledWeight, caseWeight] <;> omega
    · by_cases hB1 : 1 ≤ B
      · have hB0 : B ≠ 0 := by omega
        simp [doubledWeight, caseWeight, hB1, hB0]
        <;> ring
      · have hB0 : B=0 := by omega
        subst B
        norm_num [doubledWeight, caseWeight] <;> omega

private theorem consecutive_nonneg (x : ℤ) (hx : 0 ≤ x) : 0 ≤ x * (x-1) := by
  by_cases h : x=0
  · simp [h]
  · exact mul_nonneg hx (by omega)

theorem pointwise (A B C D : ℤ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    10 * (if A=0 ∧ B=0 ∧ C=0 ∧ D=0 then 1 else 0) ≤ doubledWeight A B C D := by
  rw [case_identity A B C D ha hb hc hd]
  by_cases hz : A=0 ∧ B=0 ∧ C=0 ∧ D=0
  · rcases hz with ⟨rfl,rfl,rfl,rfl⟩
    norm_num [caseWeight]
  · simp only [if_neg hz, mul_zero]
    unfold caseWeight
    split_ifs with hA2 hA1 hB1 hB2 hB_eq1 hC1 hC3 hC2 hC_eq1
    all_goals first
      | exact le_refl _
      | exact mul_nonneg (by omega) (le_max_right _ _)
      | nlinarith only [consecutive_nonneg (A+B-2) (by omega),
                        mul_nonneg (show 0 ≤ A-2 by omega) hc]
      | nlinarith only [consecutive_nonneg (B-1) (by omega)]
      | nlinarith only [consecutive_nonneg (B-2) (by omega)]

#print axioms case_identity
#print axioms pointwise
end ImbalancedChen.FeedbackSignedBands
