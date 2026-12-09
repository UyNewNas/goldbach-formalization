import ImbalancedChen.P3BActualFarLowBetaDeepPhysical
import Batteries.Tactic.OpenPrivate

/-!
F043 physical restoration, SOURCE_ONLY candidate, 2026-12-10.
Baseline 2e92a9935a528447fff439e103769d654b762f65.
Exact required adapter from PHYSICAL_OWNER_ONELONG_BAND_20261210.md section 1.
Reuse existing accepted signed Möbius cancellation at R=S=1.
No new estimates, assumptions, axiom, or change to original arithmetic.
Compiler unavailable: P1 session terminated; P2/P3/P4/Slava SSE 429.
Do not import into accepted root until targeted normal/kernel checks pass.
-/
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators
open P3BActualMediumFamily P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open P3BActualTaggedRegularMedium P3BActualTaggedRegularSum P3BActualTaggedUnitSlots
open P4AUpperTaggedParityCompiler («universe» label)
open P5Z.ActualCompactWeightedSlots P5Z.ActualComputedWLocalScale
open private centered_divisor_partition from ImbalancedChen.P3BActualFarLowBetaLargeMode

/-- At cutoff one, the already proved signed divisor cancellation returns
the centered physical progression, with the original far and beta masks. -/
private theorem lowBetaFar_sum_one_eq_physical (N q W : ℕ)
    (d : MediumAtom) (T : ℝ) (hq : 1 < q) :
    (∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with W < Nat.dist (n*m) N,
      d.alpha n * lowBeta d T m * highProductKernel 1 N q (n*m)) =
      if N.Coprime q then lowBetaFarCentered N q q W d T else 0 := by
  have hzero : lowBetaFarCentered N q 1 W d T = 0 := by
    unfold lowBetaFarCentered lowBetaFarCongruence lowBetaFarUnitMass
    simp [Nat.ModEq, Nat.mod_one]
  have hs : lowBetaFarSmallDivisor 1 1 N q W d T = 0 := by
    unfold lowBetaFarSmallDivisor
    split_ifs
    · have hz : (∑ f ∈ q.divisors with 1 < f,
          ∑ e ∈ f.divisors with e ≤ 1, (ArithmeticFunction.moebius (f/e) : ℂ) *
            (e.totient : ℂ) * lowBetaFarCentered N q e W d T) = 0 := by
        apply sum_eq_zero
        intro f _
        apply sum_eq_zero
        intro e he
        have hep : 0 < e := Nat.pos_of_mem_divisors (mem_filter.mp he).1
        have he1 : e = 1 := by have := (mem_filter.mp he).2; omega
        rw [he1, hzero, mul_zero]
      rw [hz, zero_div]
    · rfl
  rw [lowBetaFar_sum_eq_centered 1 N q W d T (by omega) (by omega),
    centered_divisor_partition 1 1 N q W d T, hs, zero_add,
    lowBetaFarLargeDivisor_above_conductor_eq 1 1 N q W d T (by omega)]
  simp only [hq, and_true]

/-- The actual physical mode is exactly the existing full nonprincipal
far-low mode at the combined physical cutoff. Same original owner, cell,
short coefficient, unit-slot exclusions, residue and beta amplitude. -/
theorem modeHighFarDeepPhysicalAbove_eq_farLowOne
    {K : ℕ} {b trim width ζ : ℝ} (κ : ℝ) (R D P B : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) (hR : 1 ≤ R) :
    modeHighFarDeepPhysicalAbove κ R D P B s cap w z tau L keep tag =
      modeHighFarLowBetaAbove 1
        (max D (max (max ⌊Real.log (s.N:ℝ)^B⌋₊
          (middleDivisorCutoff s.N ζ κ)) R)) P s cap w z tau L keep tag := by
  rw [modeHighFarLowBetaAbove_eq_literal]
  unfold modeHighFarDeepPhysicalAbove
  apply congrArg (fun v : ℂ => s.modeScalar * v)
  apply sum_congr rfl
  intro owner _
  apply sum_congr rfl
  intro key _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro q _
  apply congrArg (fun v : ℂ => signedSmall s.N cap w L (word key).length a * v)
  by_cases h : (s.N : ℝ)^(21/100:ℝ) < (↑(a*q):ℝ) ∧
      ∀ j, ¬unitSlotLegal s.N ζ (s.ownerAtom owner) j (a*q)
  · rw [if_pos h, if_pos h]
    by_cases hc : max D (max (max ⌊Real.log (s.N:ℝ)^B⌋₊
        (middleDivisorCutoff s.N ζ κ)) R) < a*q
    · have hd : D < a*q := lt_of_le_of_lt (le_max_left _ _) hc
      have hj : max (max ⌊Real.log (s.N:ℝ)^B⌋₊
          (middleDivisorCutoff s.N ζ κ)) R < a*q :=
        lt_of_le_of_lt (le_max_right _ _) hc
      have hq : 1 < a*q := hR.trans_lt ((le_max_right _ _).trans_lt hj)
      rw [if_pos hd, if_pos hc,
        lowBetaFar_sum_one_eq_physical s.N (a*q) (nearWidth s.N)
          (s.ownerAtom owner) (farBetaThreshold P s.N) hq]
      simp only [hj, and_true]
    · rw [if_neg hc]
      by_cases hd : D < a*q
      · have hj : ¬ max (max ⌊Real.log (s.N:ℝ)^B⌋₊
            (middleDivisorCutoff s.N ζ κ)) R < a*q := by
          intro hh
          exact hc (max_lt hd hh)
        rw [if_pos hd, if_neg (fun hh => hj hh.2)]
      · rw [if_neg hd]
  · rw [if_neg h, if_neg h]

/-- Direct terminal-facing identity using the three already paid modes.
No new convolution definition or independent error hypothesis. -/
theorem modeHighFarDeepPhysicalAbove_eq_full_sub_paid
    {K : ℕ} {b trim width ζ : ℝ} (κ : ℝ) (R D P B : ℕ)
    (s : Row K b trim width ζ) (cap : ℕ) (w z tau L : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) (hR : 1 ≤ R) :
    let C := max D (max (max ⌊Real.log (s.N:ℝ)^B⌋₊
      (middleDivisorCutoff s.N ζ κ)) R)
    modeHighFarDeepPhysicalAbove κ R D P B s cap w z tau L keep tag =
      modeHighRemainderAbove 1 C s cap w z tau L keep tag -
        modeHighExactAbove 1 C s cap w z tau L keep tag -
        modeHighNearAbove 1 C s cap w z tau L keep tag -
        modeHighFarHighBetaAbove 1 C P s cap w z tau L keep tag := by
  intro C
  rw [modeHighFarDeepPhysicalAbove_eq_farLowOne κ R D P B s cap w z tau L keep tag hR]
  rfl

#print axioms modeHighFarDeepPhysicalAbove_eq_full_sub_paid
end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
