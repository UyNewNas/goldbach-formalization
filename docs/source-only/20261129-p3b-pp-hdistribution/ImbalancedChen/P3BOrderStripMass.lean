import ImbalancedChen.RealHalfProductMassSuppliers
import ImbalancedChen.RealHalfProductMassSplit
import Mathlib.Tactic

/-!
# Real ordered semiprime source with zero product cutoff at doubled N

The true pinned PNT + weighted Mertens mass theorem is used with the
literal manuscript lower cutoff. The prefix below that cutoff is paid
by the already-proved power-decay term. No new analytic estimate.
-/

namespace ImbalancedChen.P3BOrderStripMass
noncomputable section
open Filter

theorem eventually_realHalfProductSource_twiceN_zero_mass_upper
    {beta : ℝ} (hbeta : 0 < beta) (hbeta1 : beta < 1) :
    ∀ eps : ℝ, 0 < eps →
      ∀ᶠ N : ℕ in atTop,
        ((realHalfProductSource beta (2 * N) 0).card : ℝ) ≤
          2 * (Real.log (1 / beta) + eps) *
            ((N : ℝ) / Real.log (N : ℝ)) := by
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
  have hN1 : (1 : ℝ) < N := by
    exact_mod_cast (show 1 < N by omega)
  have hN2 : (1 : ℝ) < ((2 * N : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < 2 * N by omega)
  have hLogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hLog2N : 0 < Real.log (((2 * N : ℕ) : ℝ)) := Real.log_pos hN2
  have hScale2pos :
      0 < (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) :=
    div_pos (zero_lt_one.trans hN2) hLog2N
  have hLogMono :
      Real.log (N : ℝ) ≤ Real.log (((2 * N : ℕ) : ℝ)) :=
    Real.log_le_log (zero_lt_one.trans hN1) (by
      exact_mod_cast (show N ≤ 2 * N by omega))
  have hScaleComparison :
      (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) ≤
        2 * ((N : ℝ) / Real.log (N : ℝ)) := by
    have hcast : (((2 * N : ℕ) : ℝ)) = 2 * (N : ℝ) := by
      push_cast
      ring
    calc
      (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) =
          (2 * (N : ℝ)) / Real.log (((2 * N : ℕ) : ℝ)) := by rw [hcast]
      _ ≤ (2 * (N : ℝ)) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hLogN hLogMono
      _ = 2 * ((N : ℝ) / Real.log (N : ℝ)) := by ring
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
    have hsmall :=
      smallRealHalfProductSource_card_le_ceil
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
  have hCoef : 0 ≤ J + eps := by linarith only [hJ, heps]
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
    _ = (J + eps) *
          (((2 * N : ℕ) : ℝ) / Real.log (((2 * N : ℕ) : ℝ))) := by ring
    _ ≤ (J + eps) * (2 * ((N : ℝ) / Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hScaleComparison hCoef
    _ = 2 * (Real.log (1 / beta) + eps) *
          ((N : ℝ) / Real.log (N : ℝ)) := by dsimp [J]; ring

end
end ImbalancedChen.P3BOrderStripMass

#print axioms ImbalancedChen.P3BOrderStripMass.eventually_realHalfProductSource_twiceN_zero_mass_upper

