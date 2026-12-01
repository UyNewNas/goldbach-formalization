import ImbalancedChen.RealHalfProductMassSuppliers
import ImbalancedChen.RealHalfProductMassSplit
import Mathlib.Tactic

/-!
# Generic zero-cutoff real half-product source mass

The production supplier proves the sharp source mass at the literal
manuscript lower cutoff.  The already-proved small-prefix estimate
removes that cutoff without changing the leading coefficient.

These are generic eventual statements in the target M.  They introduce
no new prime-distribution input and will be composed with the true
upper-shell target sequence in a later module.
-/

namespace ImbalancedChen.P3BSourceMassGeneric

noncomputable section
open Filter

/-- Upper zero-cutoff source mass at its own target and logarithmic scale. -/
theorem eventually_realHalfProductSource_zero_mass_upper
    {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∀ eps : ℝ, 0 < eps →
      ∀ᶠ N : ℕ in atTop,
        ((realHalfProductSource b N 0).card : ℝ) ≤
          (Real.log (1 / b) + eps) *
            ((N : ℝ) / Real.log (N : ℝ)) := by
  intro eps heps
  let J : ℝ := Real.log (1 / b)
  have heps2 : 0 < eps / 2 := by linarith only [heps]
  let kappa0 : ℝ := 1 / 2
  have hkappa0 : 0 < kappa0 := by norm_num [kappa0]
  have hMass : ∀ᶠ N : ℕ in atTop,
      ((realHalfProductSource b N
        (manuscriptHalfProductCutoff kappa0 N)).card : ℝ) /
          ((N : ℝ) / Real.log (N : ℝ)) < J + eps / 2 :=
    (tendsto_realHalfProductSource_manuscriptCutoff_mass_of_suppliers
        hb hb1 hkappa0).eventually
      (gt_mem_nhds (by dsimp [J]; linarith only [heps]))
  have hCut : ∀ᶠ N : ℕ in atTop,
      manuscriptHalfProductCutoff kappa0 N + 1 ≤
        (eps / 2) * ((N : ℝ) / Real.log (N : ℝ)) :=
    eventually_manuscriptHalfProductCutoff_add_one_le_massScale
      hkappa0 (eps / 2) heps2
  filter_upwards [hMass, hCut, eventually_ge_atTop (2 : ℕ)] with
    N hMassN hCutN hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 1 < N by omega)
  have hScalePos : 0 < (N : ℝ) / Real.log (N : ℝ) :=
    div_pos (zero_lt_one.trans hN1) (Real.log_pos hN1)
  have hMainBound :
      ((realHalfProductSource b N
        (manuscriptHalfProductCutoff kappa0 N)).card : ℝ) ≤
        (J + eps / 2) * ((N : ℝ) / Real.log (N : ℝ)) :=
    le_of_lt ((div_lt_iff₀ hScalePos).mp hMassN)
  have hSmallBound :
      ((smallRealHalfProductSource b N
        (manuscriptHalfProductCutoff kappa0 N)).card : ℝ) ≤
      manuscriptHalfProductCutoff kappa0 N + 1 := by
    have hsmall := smallRealHalfProductSource_card_le_ceil
      b N (manuscriptHalfProductCutoff kappa0 N)
    have hceil : ((Nat.ceil
        (manuscriptHalfProductCutoff kappa0 N) : ℕ) : ℝ) <
        manuscriptHalfProductCutoff kappa0 N + 1 :=
      Nat.ceil_lt_add_one (manuscriptHalfProductCutoff_nonneg kappa0 N)
    have hsmallReal :
        ((smallRealHalfProductSource b N
          (manuscriptHalfProductCutoff kappa0 N)).card : ℝ) ≤
            ((Nat.ceil (manuscriptHalfProductCutoff kappa0 N) : ℕ) : ℝ) := by
      exact_mod_cast hsmall
    exact hsmallReal.trans (le_of_lt hceil)
  have hSum :
      ((realHalfProductSource b N 0).card : ℝ) =
      ((realHalfProductSource b N
        (manuscriptHalfProductCutoff kappa0 N)).card : ℝ) +
      ((smallRealHalfProductSource b N
        (manuscriptHalfProductCutoff kappa0 N)).card : ℝ) := by
    exact_mod_cast realHalfProductSource_zero_card_eq_cutoff_add_small
      b N (manuscriptHalfProductCutoff kappa0 N)
  calc
    ((realHalfProductSource b N 0).card : ℝ) =
      ((realHalfProductSource b N
        (manuscriptHalfProductCutoff kappa0 N)).card : ℝ) +
      ((smallRealHalfProductSource b N
        (manuscriptHalfProductCutoff kappa0 N)).card : ℝ) := hSum
    _ ≤ (J + eps / 2) * ((N : ℝ) / Real.log (N : ℝ)) +
        (eps / 2) * ((N : ℝ) / Real.log (N : ℝ)) :=
      add_le_add hMainBound (hSmallBound.trans hCutN)
    _ = (Real.log (1 / b) + eps) *
        ((N : ℝ) / Real.log (N : ℝ)) := by dsimp [J]; ring

/-- Lower zero-cutoff source mass at its own target and logarithmic scale. -/
theorem eventually_realHalfProductSource_zero_mass_lower
    {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∀ eps : ℝ, 0 < eps →
      ∀ᶠ N : ℕ in atTop,
        (Real.log (1 / b) - eps) *
            ((N : ℝ) / Real.log (N : ℝ)) ≤
          ((realHalfProductSource b N 0).card : ℝ) := by
  intro eps heps
  let J : ℝ := Real.log (1 / b)
  let kappa0 : ℝ := 1 / 2
  have hkappa0 : 0 < kappa0 := by norm_num [kappa0]
  have hMass : ∀ᶠ N : ℕ in atTop,
      J - eps <
        ((realHalfProductSource b N
          (manuscriptHalfProductCutoff kappa0 N)).card : ℝ) /
            ((N : ℝ) / Real.log (N : ℝ)) :=
    (tendsto_realHalfProductSource_manuscriptCutoff_mass_of_suppliers
      hb hb1 hkappa0).eventually
      (lt_mem_nhds (by dsimp [J]; linarith only [heps]))
  filter_upwards [hMass, eventually_ge_atTop (2 : ℕ)] with N hMassN hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 1 < N by omega)
  have hScalePos : 0 < (N : ℝ) / Real.log (N : ℝ) :=
    div_pos (zero_lt_one.trans hN1) (Real.log_pos hN1)
  have hCutoffLower :
      (J - eps) * ((N : ℝ) / Real.log (N : ℝ)) ≤
        ((realHalfProductSource b N
          (manuscriptHalfProductCutoff kappa0 N)).card : ℝ) :=
    le_of_lt ((lt_div_iff₀ hScalePos).mp hMassN)
  have hsubset : realHalfProductSource b N
      (manuscriptHalfProductCutoff kappa0 N) ⊆
      realHalfProductSource b N 0 := by
    intro m hm
    rcases mem_realHalfProductSource.mp hm with ⟨hmN, _hcut, hreceiver⟩
    exact mem_realHalfProductSource.mpr
      ⟨hmN, Nat.cast_nonneg _, hreceiver⟩
  have hcard := Finset.card_le_card hsubset
  calc
    (Real.log (1 / b) - eps) *
        ((N : ℝ) / Real.log (N : ℝ)) =
      (J - eps) * ((N : ℝ) / Real.log (N : ℝ)) := by rfl
    _ ≤ ((realHalfProductSource b N
          (manuscriptHalfProductCutoff kappa0 N)).card : ℝ) :=
      hCutoffLower
    _ ≤ ((realHalfProductSource b N 0).card : ℝ) := by
      exact_mod_cast hcard

end
end ImbalancedChen.P3BSourceMassGeneric

#print axioms ImbalancedChen.P3BSourceMassGeneric.eventually_realHalfProductSource_zero_mass_upper
#print axioms ImbalancedChen.P3BSourceMassGeneric.eventually_realHalfProductSource_zero_mass_lower
