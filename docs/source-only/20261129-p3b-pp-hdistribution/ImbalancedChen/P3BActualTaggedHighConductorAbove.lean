import ImbalancedChen.P3BActualTaggedConductorSplit
import Batteries.Tactic.OpenPrivate

/-! The same unpaid high-conductor owner sum above a physical modulus cutoff.
The removed part is charged to the original finite physical-modulus pool. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder

noncomputable section
open Classical Finset Part3
open scoped BigOperators
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler («universe» label)
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale
open private ownerError_le_active_pool from ImbalancedChen.P3BActualTaggedLowConductor

/-- Restrict the existing high-conductor cell to complete physical moduli
`a*q > D`, retaining both original cuts and the original signed weight. -/
def highCellErrorAbove (R D N cap : ℕ) (w z tau L ζ : ℝ)
    (tag : ℕ → List Bool) (key : Key) (d : MediumAtom) : ℂ :=
  ∑ a ∈ actualSmallRosserSupport N cap w,
    ∑ q ∈ «universe» N cap w z with label tag N tau q = key,
      signedSmall N cap w L (word key).length a *
        (if (N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧ ∀ j, ¬unitSlotLegal N ζ d j (a*q)
          then (if D < a*q then highDiscrepancy R N d (a*q) else 0) else 0)

/-- The original owner bank and cell complement, with only the physical
modulus cutoff added inside each cell. -/
def modeHighRemainderAbove {K : ℕ} {b trim width ζ : ℝ} (R D : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) : ℂ :=
  s.modeScalar * ∑ owner ∈ s.ownerBank,
    let d := s.ownerAtom owner
    ∑ key ∈ highCells keep tag s.N cap w z tau \
        physicalEligibleCells s.N cap w z tau L ζ d keep tag,
      highCellErrorAbove R D s.N cap w z tau L ζ tag key d

private theorem highCellError_sub_above (R D N cap : ℕ) (w z tau L ζ : ℝ)
    (tag : ℕ → List Bool) (key : Key) (d : MediumAtom) :
    highCellError R N cap w z tau L ζ tag key d -
        highCellErrorAbove R D N cap w z tau L ζ tag key d =
      ∑ a ∈ actualSmallRosserSupport N cap w,
        ∑ q ∈ «universe» N cap w z with label tag N tau q = key,
          signedSmall N cap w L (word key).length a *
            (if (N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
                ∀ j, ¬unitSlotLegal N ζ d j (a*q)
              then (if a*q ≤ D then highDiscrepancy R N d (a*q) else 0) else 0) := by
  unfold highCellError highCellErrorAbove
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  by_cases hcut :
      (N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧ ∀ j, ¬unitSlotLegal N ζ d j (a*q)
  · simp only [if_pos hcut]
    by_cases hD : D < a*q
    · simp only [if_pos hD, if_neg (not_le.mpr hD), sub_self, mul_zero]
    · simp only [if_neg hD, if_pos (Nat.le_of_not_gt hD), mul_zero, sub_zero]
  · simp only [if_neg hcut, mul_zero, sub_self]

private theorem highOwner_sub_above_le_pool (R D N cap : ℕ) (w z tau L ζ : ℝ)
    (d : MediumAtom) (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    ‖(∑ key ∈ highCells keep tag N cap w z tau \
          physicalEligibleCells N cap w z tau L ζ d keep tag,
        highCellError R N cap w z tau L ζ tag key d) -
      (∑ key ∈ highCells keep tag N cap w z tau \
          physicalEligibleCells N cap w z tau L ζ d keep tag,
        highCellErrorAbove R D N cap w z tau L ζ tag key d)‖ ≤
      ∑ q ∈ Icc 1 D, ‖highDiscrepancy R N d q‖ := by
  let Q := P4AUpperTaggedBetaAttachment.support N cap w z
  let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
  let S := Q.filter (fun q => ρ q ≠ 0)
  have hS : S.filter (fun q => q ≤ D) ⊆ Icc 1 D := by
    intro q hq
    obtain ⟨hqS,hqD⟩ := mem_filter.mp hq
    have hqQ : q ∈ Q := (mem_filter.mp hqS).1
    have hq0 : 0 < q := Nat.pos_of_ne_zero
      (P4AUpperTaggedBetaAttachment.support_squarefree N cap w z hqQ).ne_zero
    exact mem_Icc.mpr ⟨hq0,hqD⟩
  calc
    _ = ‖∑ key ∈ highCells keep tag N cap w z tau \
          physicalEligibleCells N cap w z tau L ζ d keep tag,
        ∑ a ∈ actualSmallRosserSupport N cap w,
          ∑ q ∈ «universe» N cap w z with label tag N tau q = key,
            signedSmall N cap w L (word key).length a *
              (if (N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
                  ∀ j, ¬unitSlotLegal N ζ d j (a*q)
                then (if a*q ≤ D then highDiscrepancy R N d (a*q) else 0) else 0)‖ := by
      rw [← sum_sub_distrib]
      simp_rw [highCellError_sub_above]
    _ ≤ ∑ q ∈ S, ‖if q ≤ D then highDiscrepancy R N d q else 0‖ :=
      ownerError_le_active_pool N cap w z tau L ζ d keep tag
        (fun q => if q ≤ D then highDiscrepancy R N d q else 0)
    _ = ∑ q ∈ S.filter (fun q => q ≤ D), ‖highDiscrepancy R N d q‖ := by
      symm
      rw [sum_filter]
      apply sum_congr rfl
      intro q _
      by_cases hD : q ≤ D
      · simp only [if_pos hD]
      · simp only [if_neg hD, norm_zero]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => norm_nonneg _)

/-- Removing physical moduli at most D from the actual high-conductor
remainder costs only their finite high-discrepancy pool for the same owners.
Positivity of every active physical modulus comes from the original support. -/
theorem modeHighRemainder_sub_above_le_pool
    {K : ℕ} {b trim width ζ : ℝ} (R D : ℕ) (s : Row K b trim width ζ)
    (cap : ℕ) (w z tau L : ℝ) (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    ‖modeHighRemainder R s cap w z tau L keep tag -
        modeHighRemainderAbove R D s cap w z tau L keep tag‖ ≤
      ‖s.modeScalar‖ * ∑ owner ∈ s.ownerBank,
        ∑ q ∈ Icc 1 D, ‖highDiscrepancy R s.N (s.ownerAtom owner) q‖ := by
  unfold modeHighRemainder modeHighRemainderAbove
  rw [← mul_sub, ← sum_sub_distrib, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum fun owner _ =>
    highOwner_sub_above_le_pool R D s.N cap w z tau L ζ (s.ownerAtom owner) keep tag)

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
