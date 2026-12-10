import ImbalancedChen.P3BActualFullLowProjection
import ImbalancedChen.P3BActualFullProjectionCutoff

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Filter Part3 Part3.M001
open scoped BigOperators Topology
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale
open P3BSubhalfHighGlobal
open private modeHighRemainderAbove_sub_conductor_le_pool
  from ImbalancedChen.P3BActualTaggedConductorBandRemainder
open private low_mode_budget_cancel from ImbalancedChen.P3BActualTaggedLowConductorUniform

/-- The original full projection differs from the log-half remainder by a
paid low-conductor contribution, on exactly the same signed owner bank. -/
theorem eventually_modeFullProjectionAbove_sub_logHalf_logAccuracy
    (P K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hgap : 1/(1+κ) < 1-trim-width) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ (cap : ℕ) (w z tau L : ℝ) (keep : List ℕ → Bool) (tag : ℕ → List Bool),
        (∀ q ∈ P4AUpperTaggedBetaAttachment.support N cap w z,
          P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L q ≠ 0 →
            (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ)) →
        ‖modeHighRemainderAbove 0
            (max ⌊(N:ℝ)^(191/384:ℝ)⌋₊
              ⌊Real.sqrt (N:ℝ)/Real.log (N:ℝ)^(P+2097160)⌋₊)
            s cap w z tau L keep tag -
          modeHighRemainderAbove
            ⌊Real.sqrt (N:ℝ)/Real.log (N:ℝ)^(P+2097160)⌋₊
            ⌊(N:ℝ)^(191/384:ℝ)⌋₊ s cap w z tau L keep tag‖ ≤
          C*(N:ℝ)/Real.log (N:ℝ)^P := by
  obtain ⟨C,hC,hOwner⟩ := eventually_owner_full_lowProjection_logAccuracy
    P K hK (b := b) hwidth hζ hζmax hκ hgap
  refine ⟨36*13*C,by positivity,?_⟩
  filter_upwards [hOwner,eventually_ge_atTop (2:ℕ),eventually_one_le_nat_log]
    with N hOwner hN hl1
  intro s hs cap w z tau L keep tag hCap
  let l := Real.log (N:ℝ)
  let D := ⌊(N:ℝ)^(191/384:ℝ)⌋₊
  let R := ⌊Real.sqrt (N:ℝ)/l^(P+2097160)⌋₊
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
          ‖highDiscrepancy 0 N (s.ownerAtom owner) q -
            highDiscrepancy R N (s.ownerAtom owner) q‖) ≤ 13*(C*N/l^(P+2)) := by
    calc
      _ = ∑ owner ∈ s.ownerBank, ∑ q ∈ Icc 1 Q,
            ‖lowDiscrepancy R N (s.ownerAtom owner) q‖ := by
        apply sum_congr rfl
        intro owner _
        apply sum_congr rfl
        intro q hq
        rw [highDiscrepancy_zero_sub_eq_low R N (s.ownerAtom owner) q
          (mem_Icc.mp hq).1]
      _ ≤ ∑ owner ∈ s.ownerBank, C*N/l^(P+2) := by
        apply sum_le_sum
        intro owner ho
        simpa only [Nat.add_assoc] using hOwner s hs owner ho
      _ = (s.ownerBank.card:ℝ)*(C*N/l^(P+2)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast s.ownerBank_card) (by positivity)
  have hsc := modeScalar_norm_le_log_sq s (hs.symm ▸ hN) (hs.symm ▸ hl1)
  rw [hs] at hsc
  have hPool := modeHighRemainderAbove_sub_conductor_le_pool
    0 R (max D R) Q s cap w z tau L keep tag hCap'
  rw [hs] at hPool
  change ‖modeHighRemainderAbove 0 (max D R) s cap w z tau L keep tag -
    modeHighRemainderAbove R D s cap w z tau L keep tag‖ ≤ _
  rw [modeHighRemainderAbove_eq_max_cutoff R D s cap w z tau L keep tag]
  calc
    _ ≤ ‖s.modeScalar‖ * ∑ owner ∈ s.ownerBank,
        ∑ q ∈ Icc 1 Q,
          ‖highDiscrepancy 0 N (s.ownerAtom owner) q -
            highDiscrepancy R N (s.ownerAtom owner) q‖ := hPool
    _ ≤ ‖s.modeScalar‖ * (13*(C*N/l^(P+2))) :=
      mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ ≤ (36*l^2)*(13*(C*N/l^(P+2))) :=
      mul_le_mul_of_nonneg_right hsc (by positivity)
    _ = _ := low_mode_budget_cancel C (N:ℝ) l P hl.ne'

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder

#print axioms ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_modeFullProjectionAbove_sub_logHalf_logAccuracy
