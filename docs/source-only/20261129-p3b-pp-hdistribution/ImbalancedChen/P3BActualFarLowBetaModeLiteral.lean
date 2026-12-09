import ImbalancedChen.P3BActualFarLowBetaLiteral

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler («universe» label)
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale

set_option maxHeartbeats 1500000 in
/-- The literal signed low-beta sum on the original far product region. -/
theorem modeHighFarLowBetaAbove_eq_literal
    {K : ℕ} {b trim width ζ : ℝ} (R D P : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    modeHighFarLowBetaAbove R D P s cap w z tau L keep tag =
      s.modeScalar * ∑ owner ∈ s.ownerBank,
        let d := s.ownerAtom owner
        ∑ key ∈ highCells keep tag s.N cap w z tau \
            physicalEligibleCells s.N cap w z tau L ζ d keep tag,
          ∑ a ∈ actualSmallRosserSupport s.N cap w,
            ∑ q ∈ «universe» s.N cap w z with label tag s.N tau q = key,
              signedSmall s.N cap w L (word key).length a *
                (if (s.N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
                  ∀ j, ¬unitSlotLegal s.N ζ d j (a*q)
                  then (if D < a*q then
                    ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with nearWidth s.N < Nat.dist (n*m) s.N,
                      d.alpha n * lowBeta d (farBetaThreshold P s.N) m *
                        highProductKernel R s.N (a*q) (n*m)
                    else 0) else 0) := by
  unfold modeHighFarLowBetaAbove modeHighFarProductAbove modeHighOffProductAbove
    modeHighRemainderAbove modeHighExactAbove modeHighNearAbove
    modeHighFarHighBetaAbove highCellErrorAbove
  simp_rw [← mul_sub, ← sum_sub_distrib]
  apply congrArg (fun v : ℂ => s.modeScalar * v)
  apply sum_congr rfl
  intro owner _
  apply sum_congr rfl
  intro key _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro q _
  split_ifs
  · simpa only [mul_sub] using congrArg (fun v : ℂ => signedSmall s.N cap w L (word key).length a * v)
      (highDiscrepancy_sub_paid_eq_low R s.N (a*q) (nearWidth s.N)
        (s.ownerAtom owner) (farBetaThreshold P s.N))
  all_goals simp

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
