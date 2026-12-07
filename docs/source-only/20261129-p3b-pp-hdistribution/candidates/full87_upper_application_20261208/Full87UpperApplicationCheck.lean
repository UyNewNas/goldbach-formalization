import ImbalancedChen.P3BTaggedHighConductorUpperTerminal
import ImbalancedChen.P3BOriginalFull87TagPreservesFirst
import ImbalancedChen.RealPhysicalUpperWeightBridge

/-!
UNCOMPILED joint-interface check; no new public theorem or acceptance credit.

B pin: 11dc833d50abdf7b967ba0cadfcc86f7a823d093.
A source pin: f81c00e9b5d2ae48b67c81802724eae1afbd554b.

This anonymous check instantiates the existing upper consumer with the
literal original Full87 family. Its rough-majorant and strict-support
premises are precisely the corresponding projections of the original A
selector's result, with its named rho expanded by definition. It does not
perform the selector's delta-dependent witness choice. Those witnesses
must be fixed before N, as required by the original A quantifiers.

The existing numerical density and actual Above hypotheses remain explicit.
No new analytic estimate, external-input contract, or public wrapper is added.
The roughness and attachment exponents are the original nu*beta^2 and
nu*beta, with exactly the positive-beta and smallness facts already supplied.
-/

namespace ImbalancedChen.P3BOriginalFull87JointCheck

noncomputable section
open Classical Finset Filter MeasureTheory Part3 P4B P4BOuterRampRoughness
open P3BUpperWallTerminal P3BSmoothOuter P3BSmoothOuterMass
open P3BUpperShellPaid P3BThreeStripReduction P3BWallPaidTerminal
open P3BActualMediumFamily P3BActualMediumSlot P3BActualSmoothBlockOrders
open P3BActualBrunEligibleRetainedModes P3BActualOneBrunRetainedModes
open P3BActualAttachedCoarseCap Part3.M001.F041Drappeau20261203
open P4AUpperTaggedParityCompiler P3BActualTaggedRankTwo
open P3BActualTaggedSmoothRemainder
open scoped BigOperators Topology

example
    (K : ℕ) (hK : 2 ≤ K) {densityConstant b trim ζ κ : ℝ}
    (hDensityConstant : 0 < densityConstant) (hb : 0 < b) (hb1 : b < 1)
    (htrim : 0 < trim) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hκmax : κ ≤ (ζ/2000)/200)
    (htrimReserve : trim < κ / (4*(1+κ)))
    (hbelow : (19/96 : ℝ) < baseline b trim)
    (nu : ℝ) (hnu : 0 < nu) (beta tau : ℝ → ℝ)
    (r n fallback : ℝ → ℕ)
    (d : ℝ → P5OriginalCommonRefinedConstructor.OriginalData)
    (hBeta : ∀ delta : ℝ, 0 < delta → 0 < beta delta)
    (hBeta8 : ∀ delta : ℝ, 0 < delta → beta delta < 1/8)
    (hNuBeta : ∀ delta : ℝ, 0 < delta → nu * beta delta < 1/1000)
    (ht : ∀ delta : ℝ, 0 < delta → 0 < tau delta)
    (he : ∀ delta : ℝ, 0 < delta → 0 ≤ ((d delta).e : ℝ))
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
    (hRoughMajor : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      let w := (N:ℝ)^(nu * (beta delta)^2)
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^(nu * beta delta)
      let Q := P4AUpperTaggedBetaAttachment.support N N w z
      let rho := P4AUpperTaggedBetaAttachment.rho
        (P1Full87ActualCompilerReads.keep
          (P4AOriginalFull87HistoryCore.width (r delta)) (n delta)
          (d delta) (fallback delta) N) (P1Full87ActualCompilerReads.tag
          (P4AOriginalFull87HistoryCore.width (r delta)) (n delta)
          (d delta) (fallback delta) N) N N w z (tau delta) L
      ∀ k : ℤ, actualSmallRoughIndicator N z k ≤
          physicalDivisorSum Q rho k.natAbs)
    (hDensity : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      let w := (N:ℝ)^(nu * (beta delta)^2)
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^(nu * beta delta)
      let Q := P4AUpperTaggedBetaAttachment.support N N w z
      let rho := P4AUpperTaggedBetaAttachment.rho
        (P1Full87ActualCompilerReads.keep
          (P4AOriginalFull87HistoryCore.width (r delta)) (n delta)
          (d delta) (fallback delta) N) (P1Full87ActualCompilerReads.tag
          (P4AOriginalFull87HistoryCore.width (r delta)) (n delta)
          (d delta) (fallback delta) N) N N w z (tau delta) L
      physicalDensitySum Q rho ≤
        (densityConstant + delta) * (singularSeries N / Real.log (N:ℝ)))
    (hStrictSupport : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      let w := (N:ℝ)^(nu * (beta delta)^2)
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^(nu * beta delta)
      let rho := P4AUpperTaggedBetaAttachment.rho
        (P1Full87ActualCompilerReads.keep
          (P4AOriginalFull87HistoryCore.width (r delta)) (n delta)
          (d delta) (fallback delta) N) (P1Full87ActualCompilerReads.tag
          (P4AOriginalFull87HistoryCore.width (r delta)) (n delta)
          (d delta) (fallback delta) N) N N w z (tau delta) L
      ∀ q : ℕ, rho q ≠ 0 →
        Squarefree q ∧ q.Coprime N ∧ (q:ℝ) < (N:ℝ)^(599/1000:ℝ))
    (hAbove : ∀ delta widthMax : ℝ, 0 < delta → 0 < widthMax →
      ∃ width : ℝ, 0 < width ∧ width ≤ widthMax ∧
        ∃ CA : ℝ, 0 ≤ CA ∧ ∀ᶠ N : ℕ in atTop, Even N →
          ∀ s : Row K b trim width ζ, s.N = N →
            ¬ (wideBrunEligible N s.order s.pair ∨ oneBrunEligible N s.order s.pair) →
            ‖modeHighRemainderAbove
              ⌊Real.log (N:ℝ)^(subhalfConductorExponent (3+16))⌋₊
              ⌊(N:ℝ)^(191/384:ℝ)⌋₊ s N
              ((N:ℝ)^(nu * (beta delta)^2)) ((N:ℝ)^(19/96:ℝ)) (tau delta)
              ((N:ℝ)^(nu * beta delta)) (P1Full87ActualCompilerReads.keep
          (P4AOriginalFull87HistoryCore.width (r delta)) (n delta)
          (d delta) (fallback delta) N) (P1Full87ActualCompilerReads.tag
          (P4AOriginalFull87HistoryCore.width (r delta)) (n delta)
          (d delta) (fallback delta) N)‖ ≤
                CA * (N:ℝ) / Real.log (N:ℝ)^(17:ℕ)) :
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤
        (densityConstant * Real.log (1 / b) + tolerance) * singularNormalization N := by
  classical
  let actualKeep (delta : ℝ) (N : ℕ) :=
    P1Full87ActualCompilerReads.keep (P4AOriginalFull87HistoryCore.width (r delta))
      (n delta) (d delta) (fallback delta) N
  let actualTag (delta : ℝ) (N : ℕ) :=
    P1Full87ActualCompilerReads.tag (P4AOriginalFull87HistoryCore.width (r delta))
      (n delta) (d delta) (fallback delta) N
  refine eventually_RealB_le_densityConstant_log_of_tagged_high_conductor_above
    K hK hDensityConstant hb hb1 htrim hζ hζmax hκ hκmax htrimReserve hbelow
    (fun delta => nu * (beta delta)^2) (fun delta => nu * beta delta) tau
    (fun delta => ((d delta).e : ℝ)) (fun delta => (d delta).m)
    (fun delta hdelta => mul_pos hnu (sq_pos_of_pos (hBeta delta hdelta)))
    (fun delta hdelta => by
      have hb := hBeta delta hdelta
      have hb8 := hBeta8 delta hdelta
      have hb1 : beta delta < 1 := hb8.trans (by norm_num)
      have hsquare : (beta delta)^2 < beta delta := by nlinarith
      have hmul := mul_lt_mul_of_pos_left hsquare hnu
      have hsmall := hNuBeta delta hdelta
      linarith only [hmul, hsmall])
    (fun delta hdelta => (mul_pos hnu (hBeta delta hdelta)).le)
    (fun delta hdelta => (hNuBeta delta hdelta).le)
    ht he actualKeep actualTag ?_ ?_
    J hJ t khol RM RH lambda RE inputs ?_ hDensity ?_ hAbove
  · intro delta _hdelta N _hN
    simpa only [actualKeep, actualTag, P3BActualTaggedRankTwo.preservesFirst] using
      P3BOriginalFull87FirstPrefix.tag_preservesFirst
        (r delta) (n delta) (d delta) (fallback delta) N N
        ((N:ℝ)^(nu * (beta delta)^2)) ((N:ℝ)^thirdPrefixRho)
  · intro delta _hdelta N _hN p _hp
    simpa only [actualKeep, P3BActualTaggedRankTwo.historicalFirstTests] using
      P3BOriginalFull87FirstPrefix.keep_singleton_iff_historicalFirstTests
        (r delta) (n delta) (d delta) (fallback delta) N p
  · intro delta hdelta
    filter_upwards [hRoughMajor delta hdelta] with N hMajorN
    intro hEven
    dsimp only [actualKeep, actualTag]
    intro k
    have hk := hMajorN hEven (k : ℤ)
    rw [actualSmallRoughIndicator_eq_sieveProduct_natAbs] at hk
    simpa only [actualKeep, actualTag, Int.natAbs_natCast] using hk
  · intro delta hdelta
    filter_upwards [hStrictSupport delta hdelta, eventually_ge_atTop (2:ℕ)]
      with N hSupportN hN
    intro hEven
    dsimp only [actualKeep, actualTag]
    intro q _hq hq
    have hstrict : (q:ℝ) < (N:ℝ)^(599/1000:ℝ) :=
      (hSupportN hEven q hq).2.2
    exact hstrict.le.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num))

end
end ImbalancedChen.P3BOriginalFull87JointCheck
