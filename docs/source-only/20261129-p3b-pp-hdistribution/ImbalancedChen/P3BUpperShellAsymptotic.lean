import ImbalancedChen.P3BSourceMassGeneric
import ImbalancedChen.P3BTargetScale
import Mathlib.Tactic

/-!
# Linear-target source shell mass

This module composes the generic sharp zero-cutoff source mass with the
integer target `ceil (c * N)` and its exact logarithmic scale.  It pays
only the genuine source difference

`S_b(ceil(cN)) \ S_b(N)`,

so the common `log(1 / b)` main term is subtracted before any later
boundary or smooth-weight budget is added.
-/

namespace ImbalancedChen.P3BUpperShellAsymptotic

noncomputable section
open Filter

/-- Increasing the target preserves every genuine ordered semiprime
source element at the same exponent and lower cutoff. -/
theorem realHalfProductSource_subset_of_target_le
    {b T : ℝ} {N Y : ℕ} (hNY : N ≤ Y) :
    realHalfProductSource b N T ⊆ realHalfProductSource b Y T := by
  intro m hm
  rcases mem_realHalfProductSource.mp hm with ⟨hmN, hT, hreceiver⟩
  exact mem_realHalfProductSource.mpr ⟨hmN.trans hNY, hT, hreceiver⟩

/-- A three-error finite version of the sharp linear-target source-shell
asymptotic.  The upper source error, lower source error, and target-scale
error remain separate so later modules can allocate them against an
arbitrary wall budget without hiding scalar losses. -/
theorem eventually_source_shell_ceil_mass_upper
    {b c : ℝ} (hb : 0 < b) (hb1 : b < 1) (hc : 1 ≤ c)
    (epsUpper epsLower epsScale : ℝ)
    (hUpper : 0 < epsUpper) (hLower : 0 < epsLower)
    (hScale : 0 < epsScale) :
    ∀ᶠ N : ℕ in atTop,
      ((realHalfProductSource b (Nat.ceil (c * (N : ℝ))) 0 \
        realHalfProductSource b N 0).card : ℝ) ≤
        ((Real.log (1 / b) + epsUpper) * (c + epsScale) -
          (Real.log (1 / b) - epsLower)) *
            ((N : ℝ) / Real.log (N : ℝ)) := by
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  let Y : ℕ → ℕ := fun N => Nat.ceil (c * (N : ℝ))
  have hYAtTop : Tendsto Y atTop atTop := by
    dsimp [Y]
    exact tendsto_nat_ceil_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hcpos)
  have hUpperRaw :=
    P3BSourceMassGeneric.eventually_realHalfProductSource_zero_mass_upper
      hb hb1 epsUpper hUpper
  have hUpperY : ∀ᶠ N : ℕ in atTop,
      ((realHalfProductSource b (Y N) 0).card : ℝ) ≤
        (Real.log (1 / b) + epsUpper) *
          (((Y N : ℕ) : ℝ) / Real.log (((Y N : ℕ) : ℝ))) :=
    hYAtTop.eventually hUpperRaw
  have hLowerN :=
    P3BSourceMassGeneric.eventually_realHalfProductSource_zero_mass_lower
      hb hb1 epsLower hLower
  have hRatioRaw : ∀ᶠ N : ℕ in atTop,
      (((Nat.ceil (c * (N : ℝ)) : ℝ) /
          Real.log (Nat.ceil (c * (N : ℝ)) : ℝ)) /
        ((N : ℝ) / Real.log (N : ℝ))) < c + epsScale :=
    (P3BTargetScale.tendsto_massScale_ceil_const_mul_ratio hcpos).eventually
      (gt_mem_nhds (by linarith only [hScale]))
  have hRatio : ∀ᶠ N : ℕ in atTop,
      ((((Y N : ℕ) : ℝ) / Real.log (((Y N : ℕ) : ℝ))) /
        ((N : ℝ) / Real.log (N : ℝ))) < c + epsScale := by
    simpa only [Y] using hRatioRaw
  filter_upwards [hUpperY, hLowerN, hRatio,
    eventually_ge_atTop (2 : ℕ)] with N hUpperN hLowerN hRatioN hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 1 < N by omega)
  have hScaleNPos : 0 < (N : ℝ) / Real.log (N : ℝ) :=
    div_pos (zero_lt_one.trans hN1) (Real.log_pos hN1)
  have hScaleY :
      (((Y N : ℕ) : ℝ) / Real.log (((Y N : ℕ) : ℝ))) ≤
        (c + epsScale) * ((N : ℝ) / Real.log (N : ℝ)) :=
    le_of_lt ((div_lt_iff₀ hScaleNPos).mp hRatioN)
  have hJ : 0 < Real.log (1 / b) := by
    apply Real.log_pos
    exact (one_lt_div hb).mpr hb1
  have hCoeff : 0 ≤ Real.log (1 / b) + epsUpper := by
    linarith only [hJ, hUpper]
  have hUpperScaled :
      ((realHalfProductSource b (Y N) 0).card : ℝ) ≤
        ((Real.log (1 / b) + epsUpper) * (c + epsScale)) *
          ((N : ℝ) / Real.log (N : ℝ)) := by
    calc
      ((realHalfProductSource b (Y N) 0).card : ℝ) ≤
          (Real.log (1 / b) + epsUpper) *
            (((Y N : ℕ) : ℝ) / Real.log (((Y N : ℕ) : ℝ))) := hUpperN
      _ ≤ (Real.log (1 / b) + epsUpper) *
            ((c + epsScale) * ((N : ℝ) / Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hScaleY hCoeff
      _ = ((Real.log (1 / b) + epsUpper) * (c + epsScale)) *
            ((N : ℝ) / Real.log (N : ℝ)) := by ring
  have hNYR : (N : ℝ) ≤ c * (N : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
  have hNYceilR : (N : ℝ) ≤
      (Nat.ceil (c * (N : ℝ)) : ℝ) :=
    hNYR.trans (Nat.le_ceil (c * (N : ℝ)))
  have hNY : N ≤ Y N := by
    dsimp [Y]
    exact_mod_cast hNYceilR
  have hsubset : realHalfProductSource b N 0 ⊆
      realHalfProductSource b (Y N) 0 :=
    realHalfProductSource_subset_of_target_le hNY
  have hcardNat := Finset.card_sdiff_add_card_eq_card hsubset
  have hcard :
      ((realHalfProductSource b (Y N) 0 \
        realHalfProductSource b N 0).card : ℝ) +
          ((realHalfProductSource b N 0).card : ℝ) =
            ((realHalfProductSource b (Y N) 0).card : ℝ) := by
    exact_mod_cast hcardNat
  have hdiff :
      ((realHalfProductSource b (Y N) 0 \
        realHalfProductSource b N 0).card : ℝ) =
          ((realHalfProductSource b (Y N) 0).card : ℝ) -
            ((realHalfProductSource b N 0).card : ℝ) := by
    linarith only [hcard]
  change
    ((realHalfProductSource b (Y N) 0 \
      realHalfProductSource b N 0).card : ℝ) ≤ _
  rw [hdiff]
  calc
    ((realHalfProductSource b (Y N) 0).card : ℝ) -
        ((realHalfProductSource b N 0).card : ℝ) ≤
      ((Real.log (1 / b) + epsUpper) * (c + epsScale)) *
          ((N : ℝ) / Real.log (N : ℝ)) -
        (Real.log (1 / b) - epsLower) *
          ((N : ℝ) / Real.log (N : ℝ)) :=
      sub_le_sub hUpperScaled hLowerN
    _ = ((Real.log (1 / b) + epsUpper) * (c + epsScale) -
          (Real.log (1 / b) - epsLower)) *
            ((N : ℝ) / Real.log (N : ℝ)) := by ring

end
end ImbalancedChen.P3BUpperShellAsymptotic

#print axioms ImbalancedChen.P3BUpperShellAsymptotic.realHalfProductSource_subset_of_target_le
#print axioms ImbalancedChen.P3BUpperShellAsymptotic.eventually_source_shell_ceil_mass_upper
