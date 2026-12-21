import ImbalancedChen.CurrentMainTheorem
import ImbalancedChen.P5S1UnpairedEventualAssembly

/-!
# S1 exact conditional terminal application

The original group and same-rho bad-tail estimates are explicit
manuscript-specific input propositions with separately audited source
proofs. The finite budget, directed logarithm and strict margin are
external exact numerical certificates. This is not an end-to-end
kernel proof of those inputs.
-/

namespace ImbalancedChen.S1LiteralTerminal

noncomputable section

open Filter
open ImbalancedChen.S1Unpaired

def q80 : ℝ := 1208925819614629174706176

def start : ℝ :=
  3 * (16277054284462455830437051 / q80) +
    8586547972866441938526945 / q80 -
    141178561378510030798830300751831 / 2596148429267413814265248164610048 -
    43198430030913582340978331223541 / 2596148429267413814265248164610048 +
    3 / 32 + 5900940623085383187303 / q80

def u34 : ℝ := (24556212011015763559960381 + 16995904880905900972965867) / q80
def l5 : ℝ := 2870595040977434131076026 / q80
def l6 : ℝ := 3650774173156900914101685 / q80
def u7 : ℝ := 1672464594622060236183097 / q80
def u8 : ℝ := 4904703865205402441361491 / q80
def u9 : ℝ := 3937512077512215599969887 / q80
def u1011 : ℝ := 408427750921032759710349 / 604462909807314587353088

/-- Each of the distinct density and realization reserves has this value. -/
def baseReserve : ℝ :=
  2504748318091942808229694219379799307550987 /
    5485905019957289209587556738836463616000000000

def cCheap : ℝ :=
  5338720766231038778519728113167480005801824013 /
    2742952509978644604793778369418231808000000000

def k1 : ℝ := 3380883 / 500000
def q4 : ℝ := 2018504682889651 / 1037664180000000

/-- Literal S1 result from eight original actual groups, the source-proved
same-rho smooth-ramp bad-tail bound, and directed numerical certificates.
Neither the final count bound nor a lower bound on D12 is an input. -/
theorem eventually_realDb_threeQuarters_ge_oneThousandth
    (hReserveNonneg : 0 ≤ baseReserve)
    (hSignedLedger : 4 * (cCheap + baseReserve + baseReserve) ≤
      signedEndpoint start u34 l5 l6 u7 u8 u9 u1011)
    (hDirectedLog : k1 * Real.log (4 / 3 : ℝ) ≤ q4)
    (hStrictMargin : (1 / 1000 : ℝ) < cCheap - q4)
    (hActualStarts : LowerActual start
      (fun N => 3 * currentChenUpsilon1 N + currentChenUpsilon2 N))
    (hActualU34 : UpperActual u34
      (fun N => currentChenUpsilon3 N + currentChenUpsilon4 N))
    (hActualL5 : LowerActual l5 currentChenUpsilon5)
    (hActualL6 : LowerActual l6 (fun N => currentChenUpsilon6 N emptyDeletion))
    (hActualU7 : UpperActual u7 currentChenUpsilon7)
    (hActualU8 : UpperActual u8 currentChenUpsilon8)
    (hActualU9 : UpperActual u9 currentChenUpsilon9)
    (hActualU1011 : UpperActual u1011
      (fun N => currentChenUpsilon10 N + currentChenUpsilon11 N emptyDeletion))
    (hActualSameRhoBad : UpperActual (k1 * Real.log (4 / 3 : ℝ))
      (fun N => (RealB (3 / 4 : ℝ) N : ℝ))) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (1 / 1000 : ℝ) * singularNormalization N ≤
        (RealDb (3 / 4 : ℝ) N : ℝ) := by
  have hPositive : ∀ᶠ N : ℕ in atTop, Even N → 0 < singularNormalization N :=
    eventually_singularNormalization_pos.mono (fun _ hN _ => hN)
  have hLower :=
    eventually_D12_lower_from_actual_unpaired_groups
      (c := cCheap) (rDensity := baseReserve) (rRealization := baseReserve)
      hReserveNonneg hReserveNonneg hSignedLedger hActualStarts hActualU34 hActualL5
      hActualL6 hActualU7 hActualU8 hActualU9 hActualU1011
  have hUpper : UpperActual q4 (fun N => (RealB (3 / 4 : ℝ) N : ℝ)) := by
    intro e he
    filter_upwards [hActualSameRhoBad e he, eventually_singularNormalization_pos]
      with N hBad hN
    intro hEven
    exact (hBad hEven).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right hDirectedLog e) hN.le)
  exact eventually_real_transfer_of_bounds
    (b := (3 / 4 : ℝ)) (H := singularNormalization)
    (c := cCheap) (k := q4) (delta := (1 / 1000 : ℝ))
    hPositive hLower hUpper hStrictMargin

end

end ImbalancedChen.S1LiteralTerminal
