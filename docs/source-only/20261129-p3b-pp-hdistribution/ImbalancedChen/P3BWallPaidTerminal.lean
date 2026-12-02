import ImbalancedChen.P3BUpperShellPaid
import ImbalancedChen.P3BUpperWallTerminal

/-!
# The smooth upper theorem after paying the physical walls

The analytic supplier can choose one fixed width below any prescribed
positive ceiling. The wall estimates and the log-cube signed error then
use that same width. The signed error and density also keep the same
attached moduli and coefficients.
-/

namespace ImbalancedChen.P3BWallPaidTerminal

noncomputable section

open Filter
open ImbalancedChen.Part3
open ImbalancedChen.P4B
open ImbalancedChen.P4BOuterRampRoughness
open ImbalancedChen.P3BUpperShellPaid
open ImbalancedChen.P3BUpperWallTerminal

/-- A fixed log-cube saving suffices for the relative singular budget. -/
theorem eventually_le_singularNormalization_of_logCube
    {error : ℕ → ℝ} {C delta : ℝ} (hdelta : 0 < delta)
    (herror : ∀ᶠ N : ℕ in atTop, Even N →
      |error N| ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ)) :
    ∀ᶠ N : ℕ in atTop, Even N →
      |error N| ≤ delta * singularNormalization N := by
  have hdeltaC : 0 < delta * twinPrimeConstant :=
    mul_pos hdelta twinPrimeConstant_pos
  have hlog : ∀ᶠ N : ℕ in atTop,
      C / (delta * twinPrimeConstant) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (C / (delta * twinPrimeConstant)))
  filter_upwards [herror, hlog, eventually_gt_atTop (1 : ℕ)] with N hN hlogN hNgt
  intro hEven
  have hNreal : (1 : ℝ) < N := by exact_mod_cast hNgt
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos hNreal
  have hcoef : C / Real.log (N : ℝ) ≤ delta * twinPrimeConstant := by
    apply (div_le_iff₀ hL).mpr
    simpa only [mul_comm] using (div_le_iff₀ hdeltaC).mp hlogN
  calc
    |error N| ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ) := hN hEven
    _ = (C / Real.log (N : ℝ)) *
        ((N : ℝ) / Real.log (N : ℝ) ^ (2 : ℕ)) := by
          field_simp [ne_of_gt hL]
    _ ≤ (delta * twinPrimeConstant) *
        ((N : ℝ) / Real.log (N : ℝ) ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_right hcoef
            (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ = delta * (twinPrimeConstant * (N : ℝ) /
        Real.log (N : ℝ) ^ (2 : ℕ)) := by ring
    _ ≤ delta * singularNormalization N :=
          mul_le_mul_of_nonneg_left (singularNormalization_lower N) hdelta.le

/-- P4B's upper bound from actual attached density and a same-family,
fixed-width signed smooth PP log-cube saving. All physical wall
estimates are supplied internally. -/
/- The original actual upper proof with its density constant explicit.
This parameter is the coefficient of the same physical density sum; it
is independent of any modulus-support cap. It permits the separately
authorized Phase I budget without asserting its density or signed-mode
inputs. All policies, widths, coefficients and quantifier order remain
those of the original consumer. -/
theorem eventually_RealB_le_densityConstant_log_of_actual_smooth_logCube
    {densityConstant : ℝ} (hDensityConstant : 0 < densityConstant)
    {b kappa nu r : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hkappa : 0 < kappa)
    (hnu : 0 < nu) (hr : 0 < r) (hsieve : nu * r < 1)
    (hbelow : nu * r < baseline b kappa)
    (epsilon : ℝ → ℝ)
    (retain : ℝ → ℕ → List ℕ → Bool)
    (cap : ℝ → ℕ → ℕ)
    (hepsilon : ∀ delta : ℝ, 0 < delta →
      0 < epsilon delta ∧ epsilon delta ≤ 1 ∧ (epsilon delta) ^ 2 ≤ r)
    (hcap : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      (N : ℝ) ^ (nu * r) ≤ (cap delta N : ℝ))
    (hDensity : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      physicalDensitySum
        (attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N)
        (attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N) ≤
          (densityConstant + delta) * (singularSeries N / Real.log (N : ℝ)))
    (hPP : ∀ delta : ℝ, 0 < delta → ∀ omegaMax : ℝ, 0 < omegaMax →
      ∃ omega : ℝ, 0 < omega ∧ omega ≤ omegaMax ∧
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
          |primeProductSignedError 2 N N
            (attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N)
            (attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N)
            (smoothPhysicalPairOuterRamp b N
              (manuscriptHalfProductCutoff kappa N) omega)| ≤
            C * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ)) :
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤
        (densityConstant * Real.log (1 / b) + tolerance) * singularNormalization N := by
  apply eventually_RealB_le_densityConstant_log_of_actual_smooth_upperWall_suppliers (densityConstant := densityConstant) hDensityConstant
    hb hb1 hkappa hnu hr hsieve hbelow epsilon retain cap hepsilon hcap hDensity
  intro delta hdelta omegaMax hOmegaMax
  have hbudget : 0 < delta / 12 := by positivity
  obtain ⟨wallMax, hWallMax, hWall⟩ :=
    exists_uniform_full_upper_wall_width_budget hb hb1
      (mul_pos hnu hr) hbelow (delta / 12) hbudget
  obtain ⟨omega, homega, hwidth, C, _, hpp⟩ :=
    hPP delta hdelta (min omegaMax wallMax) (lt_min hOmegaMax hWallMax)
  exact ⟨omega, homega, hwidth.trans (min_le_left _ _),
    hWall omega homega (hwidth.trans (min_le_right _ _)),
    eventually_le_singularNormalization_of_logCube hdelta hpp⟩

/-- Original frozen-currentK statement, preserved as an instance of
the same density-constant proof. -/
theorem eventually_RealB_le_currentK_log_of_actual_smooth_logCube
    {b kappa nu r : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hkappa : 0 < kappa)
    (hnu : 0 < nu) (hr : 0 < r) (hsieve : nu * r < 1)
    (hbelow : nu * r < baseline b kappa)
    (epsilon : ℝ → ℝ)
    (retain : ℝ → ℕ → List ℕ → Bool)
    (cap : ℝ → ℕ → ℕ)
    (hepsilon : ∀ delta : ℝ, 0 < delta →
      0 < epsilon delta ∧ epsilon delta ≤ 1 ∧ (epsilon delta) ^ 2 ≤ r)
    (hcap : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      (N : ℝ) ^ (nu * r) ≤ (cap delta N : ℝ))
    (hDensity : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      physicalDensitySum
        (attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N)
        (attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N) ≤
          (currentK + delta) * (singularSeries N / Real.log (N : ℝ)))
    (hPP : ∀ delta : ℝ, 0 < delta → ∀ omegaMax : ℝ, 0 < omegaMax →
      ∃ omega : ℝ, 0 < omega ∧ omega ≤ omegaMax ∧
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
          |primeProductSignedError 2 N N
            (attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N)
            (attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N)
            (smoothPhysicalPairOuterRamp b N
              (manuscriptHalfProductCutoff kappa N) omega)| ≤
            C * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ)) :
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤
        (currentK * Real.log (1 / b) + tolerance) * singularNormalization N := by
  exact eventually_RealB_le_densityConstant_log_of_actual_smooth_logCube (densityConstant := currentK)
    (by norm_num [currentK]) hb hb1 hkappa hnu hr hsieve hbelow epsilon retain cap hepsilon hcap hDensity hPP

end

end ImbalancedChen.P3BWallPaidTerminal

#print axioms ImbalancedChen.P3BWallPaidTerminal.eventually_le_singularNormalization_of_logCube
#print axioms ImbalancedChen.P3BWallPaidTerminal.eventually_RealB_le_currentK_log_of_actual_smooth_logCube

#print axioms ImbalancedChen.P3BWallPaidTerminal.eventually_RealB_le_densityConstant_log_of_actual_smooth_logCube
