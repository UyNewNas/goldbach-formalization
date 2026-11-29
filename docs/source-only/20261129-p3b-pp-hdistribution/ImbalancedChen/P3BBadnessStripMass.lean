import ImbalancedChen.P3BBadnessStripSource
import ImbalancedChen.RealHalfProductMassSuppliers
import ImbalancedChen.RealHalfProductMassSplit
import Mathlib.Tactic

/-!
# Asymptotic mass of the localized badness-wall source difference

Both exponents are normalized on the SAME target 2N and the SAME
2N/log(2N) scale. Hence the common main term is subtracted before any
comparison with N/log N. This avoids the spurious fixed main term that
would result from subtracting two independently coarsened bounds.
-/

namespace ImbalancedChen.P3BBadnessStripMass

noncomputable section
open Filter

/-- Decreasing the badness exponent enlarges the genuine ordered source. -/
theorem realHalfProductSource_subset_of_exponent_le
    {beta b : ℝ} (hbeta : beta ≤ b) (N : ℕ) (T : ℝ) :
    realHalfProductSource b N T ⊆ realHalfProductSource beta N T := by
  intro m hm
  rcases mem_realHalfProductSource.mp hm with
    ⟨hmN, hT, r, q, hr, hq, hmul, hrq, hpow⟩
  apply mem_realHalfProductSource.mpr
  refine ⟨hmN, hT, r, q, hr, hq, hmul, hrq, ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast hq.one_lt.le
  exact (Real.rpow_le_rpow_of_exponent_le hq1 hbeta).trans_lt hpow

/-- Upper zero-cutoff source mass at doubled target, still on its exact
2N/log(2N) scale. -/
theorem eventually_realHalfProductSource_twiceN_zero_mass_upper_scale2
    {beta : ℝ} (hbeta : 0 < beta) (hbeta1 : beta < 1) :
    ∀ eps : ℝ, 0 < eps →
      ∀ᶠ N : ℕ in atTop,
        ((realHalfProductSource beta (2 * N) 0).card : ℝ) ≤
          (Real.log (1 / beta) + eps) *
            (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) := by
  intro eps heps
  let J : ℝ := Real.log (1 / beta)
  have hJ : 0 < J := by
    dsimp [J]
    apply Real.log_pos
    exact (one_lt_div hbeta).mpr hbeta1
  have heps2 : 0 < eps / 2 := by linarith only [heps]
  let kappa0 : ℝ := 1 / 2
  have hkappa0 : 0 < kappa0 := by norm_num [kappa0]
  have htendsto : Tendsto (fun N : ℕ => 2 * N) atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [eventually_ge_atTop B] with N hN
    omega
  have hMassRaw : ∀ᶠ M : ℕ in atTop,
      ((realHalfProductSource beta M
        (manuscriptHalfProductCutoff kappa0 M)).card : ℝ) /
          ((M : ℝ) / Real.log (M : ℝ)) < J + eps / 2 :=
    (tendsto_realHalfProductSource_manuscriptCutoff_mass_of_suppliers
        hbeta hbeta1 hkappa0).eventually
      (gt_mem_nhds (by dsimp [J]; linarith only [heps]))
  have hMass : ∀ᶠ N : ℕ in atTop,
      ((realHalfProductSource beta (2 * N)
        (manuscriptHalfProductCutoff kappa0 (2 * N))).card : ℝ) /
          (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) <
          J + eps / 2 :=
    htendsto.eventually hMassRaw
  have hCutRaw : ∀ᶠ M : ℕ in atTop,
      manuscriptHalfProductCutoff kappa0 M + 1 ≤
        (eps / 2) * ((M : ℝ) / Real.log (M : ℝ)) :=
    eventually_manuscriptHalfProductCutoff_add_one_le_massScale
      hkappa0 (eps / 2) heps2
  have hCut : ∀ᶠ N : ℕ in atTop,
      manuscriptHalfProductCutoff kappa0 (2 * N) + 1 ≤
        (eps / 2) *
          (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) :=
    htendsto.eventually hCutRaw
  filter_upwards [hMass, hCut, eventually_ge_atTop (2 : ℕ)] with
    N hMassN hCutN hN
  have hN2 : (1 : ℝ) < ((2 * N : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < 2 * N by omega)
  have hLog2N : 0 < Real.log (((2 * N : ℕ) : ℝ)) := Real.log_pos hN2
  have hScale2pos :
      0 < (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) :=
    div_pos (zero_lt_one.trans hN2) hLog2N
  have hMainBound :
      ((realHalfProductSource beta (2 * N)
        (manuscriptHalfProductCutoff kappa0 (2 * N))).card : ℝ) ≤
        (J + eps / 2) *
          (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) :=
    le_of_lt ((div_lt_iff₀ hScale2pos).mp hMassN)
  have hSmallBound :
      ((smallRealHalfProductSource beta (2 * N)
        (manuscriptHalfProductCutoff kappa0 (2 * N))).card : ℝ) ≤
      manuscriptHalfProductCutoff kappa0 (2 * N) + 1 := by
    have hsmall := smallRealHalfProductSource_card_le_ceil
      beta (2 * N) (manuscriptHalfProductCutoff kappa0 (2 * N))
    have hceil : ((Nat.ceil
        (manuscriptHalfProductCutoff kappa0 (2 * N)) : ℕ) : ℝ) <
        manuscriptHalfProductCutoff kappa0 (2 * N) + 1 :=
      Nat.ceil_lt_add_one (manuscriptHalfProductCutoff_nonneg kappa0 (2 * N))
    have hsmallReal :
        ((smallRealHalfProductSource beta (2 * N)
          (manuscriptHalfProductCutoff kappa0 (2 * N))).card : ℝ) ≤
            ((Nat.ceil (manuscriptHalfProductCutoff kappa0 (2 * N)) : ℕ) : ℝ) := by
      exact_mod_cast hsmall
    exact hsmallReal.trans (le_of_lt hceil)
  have hSum :
      ((realHalfProductSource beta (2 * N) 0).card : ℝ) =
      ((realHalfProductSource beta (2 * N)
        (manuscriptHalfProductCutoff kappa0 (2 * N))).card : ℝ) +
      ((smallRealHalfProductSource beta (2 * N)
        (manuscriptHalfProductCutoff kappa0 (2 * N))).card : ℝ) := by
    exact_mod_cast realHalfProductSource_zero_card_eq_cutoff_add_small
      beta (2 * N) (manuscriptHalfProductCutoff kappa0 (2 * N))
  calc
    ((realHalfProductSource beta (2 * N) 0).card : ℝ) =
      ((realHalfProductSource beta (2 * N)
        (manuscriptHalfProductCutoff kappa0 (2 * N))).card : ℝ) +
      ((smallRealHalfProductSource beta (2 * N)
        (manuscriptHalfProductCutoff kappa0 (2 * N))).card : ℝ) := hSum
    _ ≤ (J + eps / 2) *
          (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) +
        (eps / 2) *
          (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) :=
      add_le_add hMainBound (hSmallBound.trans hCutN)
    _ = (Real.log (1 / beta) + eps) *
          (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) := by
      dsimp [J]
      ring

/-- Lower zero-cutoff source mass at doubled target on the same scale. -/
theorem eventually_realHalfProductSource_twiceN_zero_mass_lower_scale2
    {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∀ eps : ℝ, 0 < eps →
      ∀ᶠ N : ℕ in atTop,
        (Real.log (1 / b) - eps) *
            (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) ≤
          ((realHalfProductSource b (2 * N) 0).card : ℝ) := by
  intro eps heps
  let J : ℝ := Real.log (1 / b)
  let kappa0 : ℝ := 1 / 2
  have hkappa0 : 0 < kappa0 := by norm_num [kappa0]
  have htendsto : Tendsto (fun N : ℕ => 2 * N) atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [eventually_ge_atTop B] with N hN
    omega
  have hMassRaw : ∀ᶠ M : ℕ in atTop,
      J - eps <
        ((realHalfProductSource b M
          (manuscriptHalfProductCutoff kappa0 M)).card : ℝ) /
            ((M : ℝ) / Real.log (M : ℝ)) :=
    (tendsto_realHalfProductSource_manuscriptCutoff_mass_of_suppliers
      hb hb1 hkappa0).eventually
      (lt_mem_nhds (by dsimp [J]; linarith only [heps]))
  have hMass : ∀ᶠ N : ℕ in atTop,
      J - eps <
        ((realHalfProductSource b (2 * N)
          (manuscriptHalfProductCutoff kappa0 (2 * N))).card : ℝ) /
            (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) :=
    htendsto.eventually hMassRaw
  filter_upwards [hMass, eventually_ge_atTop (2 : ℕ)] with N hMassN hN
  have hN2 : (1 : ℝ) < ((2 * N : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < 2 * N by omega)
  have hScale2pos :
      0 < (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) :=
    div_pos (zero_lt_one.trans hN2) (Real.log_pos hN2)
  have hCutoffLower :
      (J - eps) *
          (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) ≤
        ((realHalfProductSource b (2 * N)
          (manuscriptHalfProductCutoff kappa0 (2 * N))).card : ℝ) :=
    le_of_lt ((lt_div_iff₀ hScale2pos).mp hMassN)
  have hsubset : realHalfProductSource b (2 * N)
      (manuscriptHalfProductCutoff kappa0 (2 * N)) ⊆
      realHalfProductSource b (2 * N) 0 := by
    intro m hm
    rcases mem_realHalfProductSource.mp hm with ⟨hmN, _hcut, hreceiver⟩
    exact mem_realHalfProductSource.mpr
      ⟨hmN, Nat.cast_nonneg _, hreceiver⟩
  have hcard := Finset.card_le_card hsubset
  calc
    (Real.log (1 / b) - eps) *
        (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) =
      (J - eps) *
        (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) := by rfl
    _ ≤ ((realHalfProductSource b (2 * N)
          (manuscriptHalfProductCutoff kappa0 (2 * N))).card : ℝ) :=
      hCutoffLower
    _ ≤ ((realHalfProductSource b (2 * N) 0).card : ℝ) := by
      exact_mod_cast hcard

/-- Exact cancellation of the common real semiprime source main term. -/
theorem eventually_source_diff_twiceN_mass_upper
    {beta b : ℝ} (hbeta : 0 < beta) (hbeta1 : beta < 1)
    (hb : 0 < b) (hb1 : b < 1) (hbetab : beta ≤ b) :
    ∀ eps : ℝ, 0 < eps →
      ∀ᶠ N : ℕ in atTop,
        ((realHalfProductSource beta (2 * N) 0 \
          realHalfProductSource b (2 * N) 0).card : ℝ) ≤
          (Real.log (1 / beta) - Real.log (1 / b) + 2 * eps) *
            (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) := by
  intro eps heps
  have hUpper := eventually_realHalfProductSource_twiceN_zero_mass_upper_scale2
    hbeta hbeta1 eps heps
  have hLower := eventually_realHalfProductSource_twiceN_zero_mass_lower_scale2
    hb hb1 eps heps
  filter_upwards [hUpper, hLower] with N hUpperN hLowerN
  have hsubset : realHalfProductSource b (2 * N) 0 ⊆
      realHalfProductSource beta (2 * N) 0 :=
    realHalfProductSource_subset_of_exponent_le hbetab (2 * N) 0
  have hcardNat := Finset.card_sdiff_add_card_eq_card hsubset
  have hcard :
      ((realHalfProductSource beta (2 * N) 0 \
        realHalfProductSource b (2 * N) 0).card : ℝ) +
        ((realHalfProductSource b (2 * N) 0).card : ℝ) =
          ((realHalfProductSource beta (2 * N) 0).card : ℝ) := by
    exact_mod_cast hcardNat
  linarith only [hUpperN, hLowerN, hcard]

end
end ImbalancedChen.P3BBadnessStripMass

#print axioms ImbalancedChen.P3BBadnessStripMass.realHalfProductSource_subset_of_exponent_le
#print axioms ImbalancedChen.P3BBadnessStripMass.eventually_realHalfProductSource_twiceN_zero_mass_upper_scale2
#print axioms ImbalancedChen.P3BBadnessStripMass.eventually_realHalfProductSource_twiceN_zero_mass_lower_scale2
#print axioms ImbalancedChen.P3BBadnessStripMass.eventually_source_diff_twiceN_mass_upper
