import ImbalancedChen.CurrentChenMeanLedger
import ImbalancedChen.CurrentMainTheorem
import Mathlib.Tactic.Linarith

/-!
Minimal S1 unpaired lower-ledger consumer, source candidate.
This is not a source for any analytic term estimate and it is not a new
real-exponent transfer. The public S1 chain must supply the eight genuine
count conclusions using the audited mathematical bridges.
-/

namespace ImbalancedChen.S1Unpaired

open Filter

noncomputable section

/-- E describes the selectors that are removed. False keeps all original rows. -/
def emptyDeletion : ℕ × ℕ → Prop := fun _ => False

/-- An actual oriented count supplier, not a density or a harmonic proxy. -/
def LowerActual (c : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    (c - ε) * singularNormalization N ≤ f N

def UpperActual (c : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    f N ≤ (c + ε) * singularNormalization N

/-- The starts already contain their 3:1 weighting; U7 alone has multiplicity 2. -/
def signedEndpoint
    (start u34 l5 l6 u7 u8 u9 u1011 : ℝ) : ℝ :=
  start + l5 + l6 - u34 - 2*u7 - u8 - u9 - u1011

/-- Assemble the physical empty-mask Chen lower count. The two externally
certified numeric budgets are used only here. No part of the signed arithmetic
estimates is replaced by a parameter of type "whole D12 lower bound". -/
theorem eventually_D12_lower_from_actual_unpaired_groups
    {c start u34 l5 l6 u7 u8 u9 u1011 rDensity rRealization : ℝ}
    (hDensity : 0 ≤ rDensity) (hRealization : 0 ≤ rRealization)
    (hCertifiedLedger : 4 * (c + rDensity + rRealization) ≤
      signedEndpoint start u34 l5 l6 u7 u8 u9 u1011)
    (hstart : LowerActual start (fun N => 3 * currentChenUpsilon1 N + currentChenUpsilon2 N))
    (h34 : UpperActual u34 (fun N => currentChenUpsilon3 N + currentChenUpsilon4 N))
    (h5 : LowerActual l5 currentChenUpsilon5)
    (h6 : LowerActual l6 (fun N => currentChenUpsilon6 N emptyDeletion))
    (h7 : UpperActual u7 currentChenUpsilon7)
    (h8 : UpperActual u8 currentChenUpsilon8)
    (h9 : UpperActual u9 currentChenUpsilon9)
    (h1011 : UpperActual u1011
      (fun N => currentChenUpsilon10 N + currentChenUpsilon11 N emptyDeletion)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (c - ε) * singularNormalization N ≤ (D12 N : ℝ) := by
  intro ε hε
  have hFour : 4 * c ≤ signedEndpoint start u34 l5 l6 u7 u8 u9 u1011 := by
    linarith only [hDensity, hRealization, hCertifiedLedger]
  have hδ : 0 < ε / 3 := by linarith
  filter_upwards [eventually_singularNormalization_pos,
    hstart (ε / 3) hδ, h34 (ε / 3) hδ, h5 (ε / 3) hδ, h6 (ε / 3) hδ,
    h7 (ε / 3) hδ, h8 (ε / 3) hδ, h9 (ε / 3) hδ, h1011 (ε / 3) hδ,
    eventually_currentChenPairedPrimeSum_sub_normalized_error_le_four_D12 ε hε]
    with N hHN hs hu34 hl5 hl6 hu7 hu8 hu9 hu1011 hcount
  intro hEven
  have hFourN := mul_le_mul_of_nonneg_right hFour hHN.le
  unfold signedEndpoint at hFourN
  have hc := hcount emptyDeletion
  rw [currentChenPairedPrimeSum_eq_upsilon] at hc
  have hs' : (start - ε / 3) * singularNormalization N ≤
      3 * currentChenUpsilon1 N + currentChenUpsilon2 N := hs hEven
  have hu34' : currentChenUpsilon3 N + currentChenUpsilon4 N ≤
      (u34 + ε / 3) * singularNormalization N := hu34 hEven
  have hl5' : (l5 - ε / 3) * singularNormalization N ≤
      currentChenUpsilon5 N := hl5 hEven
  have hl6' : (l6 - ε / 3) * singularNormalization N ≤
      currentChenUpsilon6 N emptyDeletion := hl6 hEven
  have hu7' : currentChenUpsilon7 N ≤ (u7 + ε / 3) * singularNormalization N := hu7 hEven
  have hu8' : currentChenUpsilon8 N ≤ (u8 + ε / 3) * singularNormalization N := hu8 hEven
  have hu9' : currentChenUpsilon9 N ≤ (u9 + ε / 3) * singularNormalization N := hu9 hEven
  have hu1011' : currentChenUpsilon10 N + currentChenUpsilon11 N emptyDeletion ≤
      (u1011 + ε / 3) * singularNormalization N := hu1011 hEven
  nlinarith only [hFourN, hc, hs', hu34', hl5', hl6', hu7', hu8', hu9', hu1011']

end

end ImbalancedChen.S1Unpaired
