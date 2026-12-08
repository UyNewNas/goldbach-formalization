import ImbalancedChen.P3BActualTaggedConductorBand
import ImbalancedChen.P3BActualTaggedHighConductorAbove
import ImbalancedChen.P3BActualTaggedLowConductorUniform
import Batteries.Tactic.OpenPrivate

/-! Pay the intermediate-conductor difference on the same physical Above
remainder. The owner bank, signed coefficients, both original cell cuts,
and the physical cutoff are unchanged. -/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder

noncomputable section
open Classical Finset Filter Part3
open scoped BigOperators Topology
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler («universe» label)
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale
open private ownerError_le_active_pool from ImbalancedChen.P3BActualTaggedLowConductor
open private low_mode_budget_cancel from ImbalancedChen.P3BActualTaggedLowConductorUniform

private theorem modeHighRemainderAbove_sub_conductor_le_pool
    {K : ℕ} {b trim width ζ : ℝ} (R S D Q : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool)
    (hCap : ∀ q ∈ P4AUpperTaggedBetaAttachment.support s.N cap w z,
      P4AUpperTaggedBetaAttachment.rho keep tag s.N cap w z tau L q ≠ 0 → q ≤ Q) :
    ‖modeHighRemainderAbove R D s cap w z tau L keep tag -
        modeHighRemainderAbove S D s cap w z tau L keep tag‖ ≤
      ‖s.modeScalar‖ * ∑ owner ∈ s.ownerBank,
        ∑ q ∈ Icc 1 Q,
          ‖highDiscrepancy R s.N (s.ownerAtom owner) q -
            highDiscrepancy S s.N (s.ownerAtom owner) q‖ := by
  let A := (P4AUpperTaggedBetaAttachment.support s.N cap w z).filter
    (fun q => P4AUpperTaggedBetaAttachment.rho keep tag s.N cap w z tau L q ≠ 0)
  have hA : A ⊆ Icc 1 Q := by
    intro q hq
    obtain ⟨hqS,hqρ⟩ := mem_filter.mp hq
    have hq0 : 0 < q := Nat.pos_of_ne_zero
      (P4AUpperTaggedBetaAttachment.support_squarefree s.N cap w z hqS).ne_zero
    exact mem_Icc.mpr ⟨hq0,hCap q hqS hqρ⟩
  have hOwner (d : MediumAtom) :
      ‖(∑ key ∈ highCells keep tag s.N cap w z tau \
            physicalEligibleCells s.N cap w z tau L ζ d keep tag,
          highCellErrorAbove R D s.N cap w z tau L ζ tag key d) -
        (∑ key ∈ highCells keep tag s.N cap w z tau \
            physicalEligibleCells s.N cap w z tau L ζ d keep tag,
          highCellErrorAbove S D s.N cap w z tau L ζ tag key d)‖ ≤
        ∑ q ∈ Icc 1 Q, ‖highDiscrepancy R s.N d q - highDiscrepancy S s.N d q‖ := by
    let F (q : ℕ) : ℂ :=
      if D < q then highDiscrepancy R s.N d q - highDiscrepancy S s.N d q else 0
    have hCell (key : Key) :
        highCellErrorAbove R D s.N cap w z tau L ζ tag key d -
          highCellErrorAbove S D s.N cap w z tau L ζ tag key d =
        ∑ a ∈ actualSmallRosserSupport s.N cap w,
          ∑ q ∈ «universe» s.N cap w z with label tag s.N tau q = key,
            signedSmall s.N cap w L (word key).length a *
              (if (s.N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
                  ∀ j, ¬unitSlotLegal s.N ζ d j (a*q)
                then F (a*q) else 0) := by
      unfold highCellErrorAbove
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro a ha
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro q hq
      dsimp only [F]
      by_cases hcut : (s.N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
          ∀ j, ¬unitSlotLegal s.N ζ d j (a*q)
      · simp only [if_pos hcut]
        by_cases hD : D < a*q
        · simp only [if_pos hD]
          ring
        · simp only [if_neg hD,mul_zero,sub_self]
      · simp only [if_neg hcut,mul_zero,sub_self]
    calc
      _ = ‖∑ key ∈ highCells keep tag s.N cap w z tau \
              physicalEligibleCells s.N cap w z tau L ζ d keep tag,
            ∑ a ∈ actualSmallRosserSupport s.N cap w,
              ∑ q ∈ «universe» s.N cap w z with label tag s.N tau q = key,
                signedSmall s.N cap w L (word key).length a *
                  (if (s.N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
                      ∀ j, ¬unitSlotLegal s.N ζ d j (a*q)
                    then F (a*q) else 0)‖ := by
        rw [← sum_sub_distrib]
        simp_rw [hCell]
      _ ≤ ∑ q ∈ A, ‖F q‖ :=
        ownerError_le_active_pool s.N cap w z tau L ζ d keep tag F
      _ ≤ ∑ q ∈ A, ‖highDiscrepancy R s.N d q - highDiscrepancy S s.N d q‖ := by
        apply sum_le_sum
        intro q hq
        dsimp only [F]
        split_ifs
        · exact le_rfl
        · simpa only [norm_zero] using
            (norm_nonneg (highDiscrepancy R s.N d q - highDiscrepancy S s.N d q))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => norm_nonneg _)
  unfold modeHighRemainderAbove
  rw [← mul_sub,← sum_sub_distrib,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum fun owner _ => hOwner (s.ownerAtom owner))

/-- Pay the conductor band between the original logarithmic cutoff and
N^(191/384), on the unchanged physical Above remainder. The original
active-modulus cap is the only modulus-support premise. Requesting the
owner estimate at P+2 pays the original mode scalar and owner bank. -/
theorem eventually_modeHighRemainderAbove_conductorBand_logAccuracy
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hgap : 1/(1+κ) < 1-trim-width) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ (cap : ℕ) (w z tau L : ℝ) (keep : List ℕ → Bool) (tag : ℕ → List Bool),
        (∀ q ∈ P4AUpperTaggedBetaAttachment.support N cap w z,
          P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L q ≠ 0 →
            (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ)) →
        ‖modeHighRemainderAbove
            ⌊Real.log (N:ℝ)^(subhalfConductorExponent (P+2))⌋₊
            ⌊(N:ℝ)^(191/384:ℝ)⌋₊ s cap w z tau L keep tag -
          modeHighRemainderAbove ⌊(N:ℝ)^(191/384:ℝ)⌋₊
            ⌊(N:ℝ)^(191/384:ℝ)⌋₊ s cap w z tau L keep tag‖ ≤
          C*(N:ℝ)/Real.log (N:ℝ)^P := by
  obtain ⟨C,hC,hOwner⟩ := eventually_owner_conductorBand_logAccuracy
    (P+2) K hK (b := b) hwidth hζ hζmax hκ hgap
  refine ⟨36*13*C,by positivity,?_⟩
  filter_upwards [hOwner,eventually_ge_atTop (2:ℕ),eventually_one_le_nat_log]
    with N hOwner hN hl1
  intro s hs cap w z tau L keep tag hCap
  let l := Real.log (N:ℝ)
  let R := ⌊l^(subhalfConductorExponent (P+2))⌋₊
  let D := ⌊(N:ℝ)^(191/384:ℝ)⌋₊
  let Q := ⌊(N:ℝ)^(3/5:ℝ)⌋₊
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hCap' : ∀ q ∈ P4AUpperTaggedBetaAttachment.support s.N cap w z,
      P4AUpperTaggedBetaAttachment.rho keep tag s.N cap w z tau L q ≠ 0 → q ≤ Q := by
    intro q hq hqρ
    rw [hs] at hq hqρ
    exact Nat.le_floor (hCap q hq hqρ)
  have hsum :
      (∑ owner ∈ s.ownerBank,
        ∑ q ∈ Icc 1 Q,
          ‖highDiscrepancy R N (s.ownerAtom owner) q -
            highDiscrepancy D N (s.ownerAtom owner) q‖) ≤
          13*(C*N/l^(P+2)) := by
    calc
      _ ≤ ∑ owner ∈ s.ownerBank, C*N/l^(P+2) :=
        sum_le_sum fun owner ho => hOwner s hs owner ho
      _ = (s.ownerBank.card:ℝ)*(C*N/l^(P+2)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast s.ownerBank_card) (by positivity)
  have hsc := modeScalar_norm_le_log_sq s (hs.symm ▸ hN) (hs.symm ▸ hl1)
  rw [hs] at hsc
  have hPool := modeHighRemainderAbove_sub_conductor_le_pool
    R D D Q s cap w z tau L keep tag hCap'
  rw [hs] at hPool
  calc
    _ ≤ ‖s.modeScalar‖ * ∑ owner ∈ s.ownerBank,
        ∑ q ∈ Icc 1 Q,
          ‖highDiscrepancy R N (s.ownerAtom owner) q -
            highDiscrepancy D N (s.ownerAtom owner) q‖ := hPool
    _ ≤ ‖s.modeScalar‖ * (13*(C*N/l^(P+2))) :=
      mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ ≤ (36*l^2)*(13*(C*N/l^(P+2))) :=
      mul_le_mul_of_nonneg_right hsc (by positivity)
    _ = _ := low_mode_budget_cancel C (N:ℝ) l P hl.ne'

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
