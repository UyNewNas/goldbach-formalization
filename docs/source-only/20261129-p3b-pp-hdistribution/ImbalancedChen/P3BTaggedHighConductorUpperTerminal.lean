import ImbalancedChen.P3BSameRhoSmoothUpperTerminal
import ImbalancedChen.P3BTaggedSmoothOuterCoprime
import ImbalancedChen.P3BActualTaggedHighConductorSubhalfRemainder

/-!
The original same-rho upper terminal with its already-paid low-conductor
and below-half physical-modulus contributions. The remaining signed
distribution input is the same actual non-Brun high-conductor owner sum
above N^(191/384), at logarithmic accuracy 17. One chosen smooth width
serves that input, the exact tagged coprime correction and all four walls.
The original majorant, density, physical cap and historical policy remain
explicit premises; the original full-b upper conclusion is unchanged.
-/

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
open private conductor_log_budget from ImbalancedChen.P3BActualTaggedHighConductorRemainder

/-- Feed the original tagged coefficient directly to the original full-b
upper consumer. For each precision the policy is fixed before N grows;
the same width is chosen after the requested wall ceiling. No complete
mode-remainder or complete signed-PP estimate is assumed. -/
theorem eventually_RealB_le_densityConstant_log_of_tagged_high_conductor_above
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
    (hAbove : ∀ delta widthMax : ℝ, 0 < delta → 0 < widthMax →
      ∃ width : ℝ, 0 < width ∧ width ≤ widthMax ∧
        ∃ CA : ℝ, 0 ≤ CA ∧ ∀ᶠ N : ℕ in atTop, Even N →
          ∀ s : Row K b trim width ζ, s.N = N →
            ¬ (wideBrunEligible N s.order s.pair ∨ oneBrunEligible N s.order s.pair) →
            ‖modeHighRemainderAbove
              ⌊Real.log (N:ℝ)^(subhalfConductorExponent (3+16))⌋₊
              ⌊(N:ℝ)^(191/384:ℝ)⌋₊ s N
              ((N:ℝ)^(ω delta)) ((N:ℝ)^(19/96:ℝ)) (tau delta)
              ((N:ℝ)^(ell delta)) (keep delta N) (tag delta N)‖ ≤
                CA * (N:ℝ) / Real.log (N:ℝ)^(17:ℕ)) :
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤
        (densityConstant * Real.log (1 / b) + tolerance) * singularNormalization N := by
  classical
  let Q (delta : ℝ) (N : ℕ) := P4AUpperTaggedBetaAttachment.support
    N N ((N:ℝ)^(ω delta)) ((N:ℝ)^(19/96:ℝ))
  let rho (delta : ℝ) (N : ℕ) := P4AUpperTaggedBetaAttachment.rho
    (keep delta N) (tag delta N) N N ((N:ℝ)^(ω delta))
      ((N:ℝ)^(19/96:ℝ)) (tau delta) ((N:ℝ)^(ell delta))
  apply eventually_RealB_le_densityConstant_log_of_same_rho_smooth_logCube
    (sieveExponent := (19/96:ℝ)) hDensityConstant hb hb1 htrim
    (by norm_num) (by norm_num) hbelow Q rho hMajor hDensity
  intro delta widthMax hdelta hWidthMax
  let reserveGap := κ / (4*(1+κ)) - trim
  let geometryGap := baseline b trim - 19/96
  let ceiling := min widthMax (min (reserveGap/2) (geometryGap/2))
  have hReserveGap : 0 < reserveGap := sub_pos.mpr htrimReserve
  have hGeometryGap : 0 < geometryGap := sub_pos.mpr hbelow
  have hCeiling : 0 < ceiling :=
    lt_min hWidthMax (lt_min (div_pos hReserveGap (by norm_num))
      (div_pos hGeometryGap (by norm_num)))
  obtain ⟨width,hwidth,hWidthCeiling,CA,hCA,hAboveN⟩ :=
    hAbove delta ceiling hdelta hCeiling
  have hWidthMax' : width ≤ widthMax :=
    hWidthCeiling.trans (min_le_left _ _)
  have hWidthReserve : width ≤ reserveGap/2 :=
    hWidthCeiling.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hWidthGeometry : width ≤ geometryGap/2 :=
    hWidthCeiling.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hreserve : trim + width < κ / (4*(1+κ)) := by
    dsimp only [reserveGap] at hWidthReserve hReserveGap
    linarith only [hWidthReserve,hReserveGap]
  have hgap : 2*width ≤ baseline b trim - 19/96 := by
    dsimp only [geometryGap] at hWidthGeometry
    linarith only [hWidthGeometry]
  have hshort : 18*ζ < (19/192:ℝ) := by linarith only [hζmax]
  obtain ⟨D,C,hD,hC,hPP⟩ :=
    eventually_tagged_smooth_error_le_high_conductor_above_remainder
      3 K hK (alpha := (19/96:ℝ)) (a := (19/192:ℝ))
      hb hwidth hζ hζmax hκ hκmax hreserve hshort (by norm_num) hgap
      (hω delta hdelta) (hEll delta hdelta) (hell delta hdelta)
      (fun N => N) (ht delta hdelta) (keep delta) (tag delta)
      (htag delta hdelta) (he delta hdelta) (hfirst delta hdelta)
      J hJ t khol RM RH lambda RE inputs
  refine ⟨width,hwidth,hWidthMax',D+C*CA,
    lt_of_lt_of_le hD (le_add_of_nonneg_right (mul_nonneg hC hCA)),?_⟩
  filter_upwards [hPP,hAboveN,hCap delta hdelta,
    eventually_singularNormalization_pos,eventually_ge_atTop (2:ℕ),
    eventually_one_le_nat_log] with N hPPN hAboveN hCapN hSing hN hl1
  intro hEven
  have hl : 0 < Real.log (N:ℝ) := zero_lt_one.trans_le hl1
  have hR : 0 ≤ CA*(N:ℝ)/Real.log (N:ℝ)^(17:ℕ) :=
    div_nonneg (mul_nonneg hCA (Nat.cast_nonneg _)) (pow_nonneg hl.le _)
  have hPPBound := hPPN (hCapN hEven)
    (CA*(N:ℝ)/Real.log (N:ℝ)^(17:ℕ)) hR (hAboveN hEven)
  let V := smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width
  have hwz : (N:ℝ)^(ω delta) ≤ (N:ℝ)^(19/96:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N by omega)) (hωmax delta hdelta)
  have hZero : (∑ q ∈ Q delta N, rho delta N q *
      ((∑ t ∈ labelledPrimeTuples 2 N,
          if Nat.Coprime (labelledProduct t) q then V t else 0) -
        (∑ t ∈ labelledPrimeTuples 2 N, V t)) / (Nat.totient q:ℝ)) = 0 := by
    simpa only [Q,rho,V,mul_div_assoc] using
      (tagged_smooth_outer_coprime_sum_eq_zero
        (tau := tau delta) (L := (N:ℝ)^(ell delta))
        hb hN hwidth hwz hgap (keep delta N) (tag delta N))
  constructor
  · rw [hZero,abs_zero]
    exact mul_nonneg hdelta.le hSing.le
  · calc
      _ ≤ D*(N:ℝ)/Real.log (N:ℝ)^(3:ℕ) +
          C*Real.log (N:ℝ)^14*(CA*(N:ℝ)/Real.log (N:ℝ)^(17:ℕ)) := hPPBound
      _ = _ := by
        simpa only [add_zero,mul_zero] using
          (conductor_log_budget D C CA (N:ℝ) 0 (Real.log (N:ℝ)) 3 hl.ne')

end
end ImbalancedChen.P3BWallPaidTerminal
