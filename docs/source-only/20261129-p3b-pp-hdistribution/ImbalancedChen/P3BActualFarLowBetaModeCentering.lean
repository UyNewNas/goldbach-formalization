import ImbalancedChen.P3BActualFarLowBetaCentering

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler («universe» label)
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale

set_option maxHeartbeats 1500000 in
/-- Center the original signed mode without changing any support or weights. -/
theorem modeHighFarLowBetaAbove_eq_centered
    {K : ℕ} {b trim width ζ : ℝ} (R D P : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) (hR : 1 ≤ R) :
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
                    if s.N.Coprime (a*q) then
                      (∑ f ∈ (a*q).divisors with R < f,
                        ∑ e ∈ f.divisors, (ArithmeticFunction.moebius (f/e) : ℂ) *
                          (e.totient : ℂ) * lowBetaFarCentered s.N (a*q) e (nearWidth s.N) d
                            (farBetaThreshold P s.N)) / ((a*q).totient : ℂ)
                    else 0 else 0) else 0) := by
  rw [modeHighFarLowBetaAbove_eq_literal]
  apply congrArg (fun v : ℂ => s.modeScalar * v)
  apply sum_congr rfl
  intro owner _
  apply sum_congr rfl
  intro key _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro q _
  by_cases h : (s.N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
      ∀ j, ¬unitSlotLegal s.N ζ (s.ownerAtom owner) j (a*q)
  · rw [if_pos h, if_pos h]
    by_cases hd : D < a*q
    · rw [if_pos hd, if_pos hd, lowBetaFar_sum_eq_centered R s.N (a*q) (nearWidth s.N)
        (s.ownerAtom owner) (farBetaThreshold P s.N) hR (by omega)]
    · rw [if_neg hd, if_neg hd]
  · rw [if_neg h, if_neg h]

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
