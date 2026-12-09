import ImbalancedChen.P3BActualFarLowBetaMiddleOwner

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Filter Part3 Part3.M001
open scoped BigOperators Topology
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler («universe» label)
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale
open private betaMass_le ownerError_le_active_pool from ImbalancedChen.P3BActualTaggedLowConductor
open private low_sw_rescale low_mode_budget_cancel from ImbalancedChen.P3BActualTaggedLowConductorUniform
open private conductor_log_power_le conductor_log_payment from ImbalancedChen.P3BActualTaggedConductorBudget

def modeHighFarMiddleDivisorAbove {K : ℕ} {b trim width ζ : ℝ} (κ : ℝ) (R D P B : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) : ℂ :=
  s.modeScalar * ∑ owner ∈ s.ownerBank,
    let d := s.ownerAtom owner
    ∑ key ∈ highCells keep tag s.N cap w z tau \
        physicalEligibleCells s.N cap w z tau L ζ d keep tag,
      ∑ a ∈ actualSmallRosserSupport s.N cap w,
        ∑ q ∈ «universe» s.N cap w z with label tag s.N tau q = key,
          signedSmall s.N cap w L (word key).length a *
            (if (s.N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
              ∀ j, ¬unitSlotLegal s.N ζ d j (a*q)
              then (if D < a*q then lowBetaFarMiddleDivisor R ⌊Real.log (s.N:ℝ)^B⌋₊ (middleDivisorCutoff s.N ζ κ) s.N (a*q)
                (nearWidth s.N) d (farBetaThreshold P s.N) else 0) else 0)

/-- Actual middle-divisor mode with the original physical cap and owner bank. -/
theorem eventually_modeHighFarMiddleDivisor_logAccuracy
    (P B K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hgap : 1/(1+κ) < 1-trim-width) :
    ∃ Cmode : ℝ, 0 < Cmode ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ (R D cap : ℕ) (w z tau L : ℝ) (keep : List ℕ → Bool) (tag : ℕ → List Bool),
        let Q := P4AUpperTaggedBetaAttachment.support N cap w z
        let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
        (∀ q ∈ Q, ρ q ≠ 0 → (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ)) →
        ‖modeHighFarMiddleDivisorAbove κ R D P B s cap w z tau L keep tag‖ ≤
          Cmode*(N:ℝ)/Real.log (N:ℝ)^P := by
  obtain ⟨C,hC,hOwner⟩ := eventually_owner_middle_pool_logAccuracy P (P+2) K hK
    (b:=b) hwidth hζ hζmax hκ hgap
  refine ⟨36*13*C,by positivity,?_⟩
  filter_upwards [hOwner,eventually_ge_atTop (2:ℕ),eventually_one_le_nat_log] with N hOwnerN hN hl1
  intro s hs R D cap w z tau L keep tag Q ρ hCap
  let l := Real.log (N:ℝ)
  let J := ⌊l^B⌋₊
  let H := middleDivisorCutoff N ζ κ
  let S := Q.filter (fun q => ρ q ≠ 0)
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hS : S ⊆ Icc 1 N := by
    intro q hq
    obtain ⟨hqQ,hqn⟩ := mem_filter.mp hq
    refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero
      (P4AUpperTaggedBetaAttachment.support_squarefree _ _ _ _ hqQ).ne_zero,?_⟩
    have h := (hCap q hqQ hqn).trans (Real.rpow_le_self_of_one_le hN1 (by norm_num))
    exact_mod_cast h
  have howner (owner : P5Z.HBRightClosedDyadicRoles.Block) (ho : owner ∈ s.ownerBank) :
      (∑ q ∈ S, ‖if D < q then lowBetaFarMiddleDivisor R J H N q (nearWidth N)
        (s.ownerAtom owner) (farBetaThreshold P N) else 0‖) ≤ C*(N:ℝ)/l^(P+2) := by
    calc
      _ ≤ ∑ q ∈ S, ‖lowBetaFarMiddleDivisor R J H N q (nearWidth N)
          (s.ownerAtom owner) (farBetaThreshold P N)‖ := by
        apply sum_le_sum
        intro q _
        by_cases hd : D < q
        · rw [if_pos hd]
        · rw [if_neg hd,norm_zero]
          exact norm_nonneg _
      _ ≤ ∑ q ∈ Icc 1 N, ‖lowBetaFarMiddleDivisor R J H N q (nearWidth N)
          (s.ownerAtom owner) (farBetaThreshold P N)‖ :=
        sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => norm_nonneg _)
      _ ≤ _ := hOwnerN s hs owner ho R J
  have hsum : ‖modeHighFarMiddleDivisorAbove κ R D P B s cap w z tau L keep tag‖ ≤
      ‖s.modeScalar‖*(13*(C*N/l^(P+2))) := by
    unfold modeHighFarMiddleDivisorAbove
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ owner ∈ s.ownerBank, C*N/l^(P+2) := by
        apply sum_le_sum
        intro owner ho
        rw [hs]
        exact (ownerError_le_active_pool N cap w z tau L ζ (s.ownerAtom owner)
          keep tag (fun q => if D < q then lowBetaFarMiddleDivisor R J H N q (nearWidth N)
          (s.ownerAtom owner) (farBetaThreshold P N) else 0)).trans (howner owner ho)
      _ = (s.ownerBank.card:ℝ)*(C*N/l^(P+2)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast s.ownerBank_card) (by positivity)
  have hsc := modeScalar_norm_le_log_sq s (hs.symm ▸ hN) (hs.symm ▸ hl1)
  rw [hs] at hsc
  exact (hsum.trans (mul_le_mul_of_nonneg_right hsc (by positivity))).trans_eq
    (low_mode_budget_cancel C (N:ℝ) l P hl.ne')

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
