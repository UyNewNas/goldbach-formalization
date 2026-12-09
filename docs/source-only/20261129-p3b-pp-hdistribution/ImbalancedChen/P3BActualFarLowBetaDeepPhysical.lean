import ImbalancedChen.P3BActualFarLowBetaDeepMobius

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler («universe» label)
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale

open private large_eq_middle_add_deep from ImbalancedChen.P3BActualFarLowBetaDeepMode

/-- Exact original depth range below the primitive conductor cutoff. -/
theorem lowBetaFarLargeDivisor_eq_middle_conductor_add_physical
    (R S N q W : ℕ) (d : MediumAtom) (T : ℝ) :
    lowBetaFarLargeDivisor R S N q W d T =
      lowBetaFarMiddleDivisor R S R N q W d T +
        (if N.Coprime q ∧ max S R < q then lowBetaFarCentered N q q W d T else 0) := by
  rw [large_eq_middle_add_deep R S R N q W d T,
    lowBetaFarLargeDivisor_above_conductor_eq R (max S R) N q W d T (le_max_right _ _)]

def modeHighFarDeepBelowConductorAbove {K : ℕ} {b trim width ζ : ℝ} (κ : ℝ) (R D P B : ℕ)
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
              then (if D < a*q then lowBetaFarMiddleDivisor R (max ⌊Real.log (s.N:ℝ)^B⌋₊ (middleDivisorCutoff s.N ζ κ)) R s.N (a*q)
                (nearWidth s.N) d (farBetaThreshold P s.N) else 0) else 0)

def modeHighFarDeepPhysicalAbove {K : ℕ} {b trim width ζ : ℝ} (κ : ℝ) (R D P B : ℕ)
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
              then (if D < a*q then (if s.N.Coprime (a*q) ∧ max (max ⌊Real.log (s.N:ℝ)^B⌋₊ (middleDivisorCutoff s.N ζ κ)) R < a*q then
                lowBetaFarCentered s.N (a*q) (a*q) (nearWidth s.N) d (farBetaThreshold P s.N) else 0) else 0) else 0)

theorem modeHighFarDeepDivisorAbove_eq_below_add_physical
    {K : ℕ} {b trim width ζ : ℝ} (κ : ℝ) (R D P B : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    modeHighFarDeepDivisorAbove κ R D P B s cap w z tau L keep tag =
      modeHighFarDeepBelowConductorAbove κ R D P B s cap w z tau L keep tag +
        modeHighFarDeepPhysicalAbove κ R D P B s cap w z tau L keep tag := by
  unfold modeHighFarDeepDivisorAbove modeHighFarDeepBelowConductorAbove modeHighFarDeepPhysicalAbove
  rw [←mul_add,←sum_add_distrib]
  apply congrArg (fun v : ℂ => s.modeScalar * v)
  apply sum_congr rfl
  intro owner _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro key _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rw [←mul_add]
  apply congrArg (fun v : ℂ => signedSmall s.N cap w L (word key).length a * v)
  by_cases h : (s.N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
      ∀ j, ¬unitSlotLegal s.N ζ (s.ownerAtom owner) j (a*q)
  · rw [if_pos h,if_pos h,if_pos h]
    by_cases hd : D < a*q
    · rw [if_pos hd,if_pos hd,if_pos hd]
      exact lowBetaFarLargeDivisor_eq_middle_conductor_add_physical R (max ⌊Real.log (s.N:ℝ)^B⌋₊ (middleDivisorCutoff s.N ζ κ)) s.N (a*q)
        (nearWidth s.N) (s.ownerAtom owner) (farBetaThreshold P s.N)
    · simp only [if_neg hd,add_zero]
  · simp only [if_neg h,add_zero]

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
