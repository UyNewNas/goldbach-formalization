import ImbalancedChen.P3BActualFarLowBetaDeepPhysical
import DeepDivisorApplicationCheck
namespace ImbalancedChen.P3BWallPaidTerminal

noncomputable section
open Classical Finset Filter MeasureTheory Part3 P4B P4BOuterRampRoughness
open P3BUpperWallTerminal P3BSmoothOuter P3BSmoothOuterMass
open P3BUpperShellPaid P3BThreeStripReduction
open P3BActualMediumFamily P3BActualMediumSlot P3BActualSmoothBlockOrders
open P3BActualBrunEligibleRetainedModes P3BActualOneBrunRetainedModes
open P3BActualAttachedCoarseCap Part3.M001.F041Drappeau20261203
open P4AUpperTaggedParityCompiler P3BActualTaggedRankTwo
open P3BActualTaggedSmoothRemainder
open scoped BigOperators Topology


open P3BActualWideOneBrunRetainedModes




open private checked_wide_brun_upper_from_deepDivisor_tail from DeepDivisorApplicationCheck
open private conductor_log_power_le from ImbalancedChen.P3BActualTaggedConductorBudget
private theorem checked_wide_brun_upper_from_signed_deep_physical_tail
    (K : ℕ) (hK : 2 ≤ K) {densityConstant b trim ζ κ : ℝ}
    (hDensityConstant : 0 < densityConstant) (hb : 0 < b) (hb1 : b < 1)
    (htrim : 0 < trim) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (htrimReserve : trim < κ / (4*(1+κ)))
    (hbelow : (19/96 : ℝ) < baseline b trim)
    (ω ell tau e : ℝ → ℝ) (m : ℝ → ℕ)
    (hω : ∀ delta : ℝ, 0 < delta → 0 < ω delta)
    (hωmax : ∀ delta : ℝ, 0 < delta → ω delta ≤ 19/96)
    (hEll : ∀ delta : ℝ, 0 < delta → 0 ≤ ell delta)
    (hell : ∀ delta : ℝ, 0 < delta → ell delta ≤ 1/1000)
    (ht : ∀ delta : ℝ, 0 < delta → 0 < tau delta)
    (he : ∀ delta : ℝ, 0 < delta → 0 ≤ e delta)
    (keep : ℝ → ℕ → List ℕ → Bool) (tag : ℝ → ℕ → ℕ → List Bool)
    (htag : ∀ delta : ℝ, 0 < delta → ∀ N : ℕ, 2 ≤ N →
      preservesFirst N N ((N:ℝ)^(ω delta)) ((N:ℝ)^thirdPrefixRho)
        (keep delta N) (tag delta N))
    (hfirst : ∀ delta : ℝ, 0 < delta → ∀ N : ℕ, 2 ≤ N →
      ∀ p ∈ roughPrimeUniverse N N ((N:ℝ)^(ω delta)) ((N:ℝ)^thirdPrefixRho),
        keep delta N [p] = true ↔ historicalFirstTests (e delta) (m delta) N p)
    (J : ℕ) (hJ : 2 ≤ J)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (inputs : ClassicalInputs M H E t khol RM RH lambda RE J
      (min (1/4 : ℝ) ((((ζ/2000)/280)/8)/(44*(κ+120)))))
    (hMajor : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      let w := (N:ℝ)^(ω delta)
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^(ell delta)
      let Q := P4AUpperTaggedBetaAttachment.support N N w z
      let rho := P4AUpperTaggedBetaAttachment.rho
        (keep delta N) (tag delta N) N N w z (tau delta) L
      ∀ n : ℕ,
        (if Nat.Coprime n (sieveProduct N (Nat.ceil z)) then (1:ℝ) else 0) ≤
          physicalDivisorSum Q rho n)
    (hDensity : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      let w := (N:ℝ)^(ω delta)
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^(ell delta)
      let Q := P4AUpperTaggedBetaAttachment.support N N w z
      let rho := P4AUpperTaggedBetaAttachment.rho
        (keep delta N) (tag delta N) N N w z (tau delta) L
      physicalDensitySum Q rho ≤
        (densityConstant + delta) * (singularSeries N / Real.log (N:ℝ)))
    (hCap : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      let w := (N:ℝ)^(ω delta)
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^(ell delta)
      let Q := P4AUpperTaggedBetaAttachment.support N N w z
      let rho := P4AUpperTaggedBetaAttachment.rho
        (keep delta N) (tag delta N) N N w z (tau delta) L
      ∀ q ∈ Q, rho q ≠ 0 → (q:ℝ) ≤ (N:ℝ)^(3/5:ℝ))
    (Bexp : ℕ)
    (hTail : ∀ delta widthMax : ℝ, 0 < delta → 0 < widthMax →
      ∃ width : ℝ, 0 < width ∧ width ≤ widthMax ∧
        ∃ CA : ℝ, 0 ≤ CA ∧ ∀ᶠ N : ℕ in atTop, Even N →
          ∀ s : Row K b trim width ζ, s.N = N →
            ¬ (wideBrunEligible N s.order s.pair ∨ wideOneBrunEligible N s.order s.pair) →
            ‖modeHighFarDeepBelowConductorAbove κ
              ⌊Real.sqrt (N:ℝ)/Real.log (N:ℝ)^(2097177:ℕ)⌋₊
              ⌊(N:ℝ)^(191/384:ℝ)⌋₊ 17 Bexp s N
              ((N:ℝ)^(ω delta)) ((N:ℝ)^(19/96:ℝ)) (tau delta)
              ((N:ℝ)^(ell delta)) (keep delta N) (tag delta N) +
              modeHighFarDeepPhysicalAbove κ
              ⌊Real.sqrt (N:ℝ)/Real.log (N:ℝ)^(2097177:ℕ)⌋₊
              ⌊(N:ℝ)^(191/384:ℝ)⌋₊ 17 Bexp s N
              ((N:ℝ)^(ω delta)) ((N:ℝ)^(19/96:ℝ)) (tau delta)
              ((N:ℝ)^(ell delta)) (keep delta N) (tag delta N)‖ ≤
                CA * (N:ℝ) / Real.log (N:ℝ)^(17:ℕ)) :
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤
        (densityConstant * Real.log (1 / b) + tolerance) * singularNormalization N := by
  apply checked_wide_brun_upper_from_deepDivisor_tail
    K hK hDensityConstant hb hb1 htrim hζ hζmax hκ hκmax htrimReserve hbelow
    ω ell tau e m hω hωmax hEll hell ht he keep tag htag hfirst
    J hJ t khol RM RH lambda RE inputs hMajor hDensity hCap Bexp
  simpa only [modeHighFarDeepDivisorAbove_eq_below_add_physical] using hTail

set_option pp.fullNames true in
#print axioms checked_wide_brun_upper_from_signed_deep_physical_tail

end
end ImbalancedChen.P3BWallPaidTerminal
