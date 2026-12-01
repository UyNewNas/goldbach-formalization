import ImbalancedChen.P4BLabelledPairDictionary
import ImbalancedChen.RealUpperCountingAssembly
import ImbalancedChen.ActualUpperCountingInputs
import ImbalancedChen.SingularSeries
import Mathlib.Tactic

/-!
# Mainline B: actual rank-two signed PP -> P4 physical distribution

This is a SOURCE-ONLY, UNVERIFIED adapter candidate until checked by the
pinned Lean toolchain and its exact dependencies. The analytic `hPP`
hypothesis is the genuine remaining P3.5/P3.6 obligation; the proof
below is only the valid logarithmic-budget transfer. It does not assert
any new unconditional prime-product distribution estimate.

The same `Q δ N`, `rho δ N`, `b` and the literal physical cutoff
`manuscriptHalfProductCutoff κ N` occur on both sides. There is no
coefficient substitution, no changed prime rank, and no new axiom.
-/

namespace ImbalancedChen

noncomputable section

open Filter
open ImbalancedChen.Part3
open ImbalancedChen.P4BLabelledPairDictionary

/-- A fixed log-cube saving for the *actual* labelled rank-two source
pays the relative signed error in the real-exponent upper theorem.

`hPP` is deliberately a premise. It must be proved on the same actual
coefficients; a medium-atom estimate for an unrelated weight is not a
proof of this premise. -/
theorem eventually_realPhysicalDistributionError_le_of_actual_PP
    (b κ : ℝ) (Q : ℝ → ℕ → Finset ℕ)
    (rho : ℝ → ℕ → ℕ → ℝ)
    (hPP : ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
        Even N →
          |primeProductSignedError 2 N N (Q δ N) (rho δ N)
            (W b N (manuscriptHalfProductCutoff κ N))| ≤
              C * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 : ℕ)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      Even N →
        |realPhysicalDistributionError b N
            (manuscriptHalfProductCutoff κ N)
            (Q δ N) (rho δ N)| ≤
          δ * singularNormalization N := by
  intro δ hδ
  obtain ⟨C, hC, hPPN⟩ := hPP δ hδ
  have hδc : 0 < δ * twinPrimeConstant :=
    mul_pos hδ twinPrimeConstant_pos
  have hlog : ∀ᶠ N : ℕ in atTop,
      C / (δ * twinPrimeConstant) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (C / (δ * twinPrimeConstant)))
  filter_upwards [hPPN, hlog, eventually_gt_atTop (1 : ℕ)]
    with N hPPN' hlogN hNgt
  intro hEven
  have hNreal : (1 : ℝ) < N := by exact_mod_cast hNgt
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos hNreal
  have hcoef : C / Real.log (N : ℝ) ≤ δ * twinPrimeConstant := by
    apply (div_le_iff₀ hL).mpr
    have hmul : C ≤ Real.log (N : ℝ) * (δ * twinPrimeConstant) :=
      (div_le_iff₀ hδc).mp hlogN
    simpa only [mul_comm] using hmul
  have hfrac : 0 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ) :=
    div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hactual := hPPN' hEven
  rw [primeProductSignedError_eq_realPhysicalDistributionError] at hactual
  calc
    |realPhysicalDistributionError b N
        (manuscriptHalfProductCutoff κ N) (Q δ N) (rho δ N)| ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 : ℕ) := hactual
    _ = (C / Real.log (N : ℝ)) *
        ((N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ)) := by
          field_simp [ne_of_gt hL]
    _ ≤ (δ * twinPrimeConstant) *
        ((N : ℝ) / (Real.log (N : ℝ)) ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_right hcoef hfrac
    _ = δ * (twinPrimeConstant * (N : ℝ) /
        (Real.log (N : ℝ)) ^ (2 : ℕ)) := by ring
    _ ≤ δ * singularNormalization N :=
      mul_le_mul_of_nonneg_left (singularNormalization_lower N) hδ.le


/-- The exact terminal P4B upper statement, with the actual attached
coefficient used in the numerical density and signed rank-two distribution
hypotheses. It contains no free replacement Q, rho or surrogate W.

This remains CONDITIONAL on hdensity and the original hPP: those are genuine
P4A and P3.5/P3.6 analytic obligations, not conclusions of this lemma. -/
theorem eventually_RealB_le_currentK_log_of_actual_rankTwo_PP
    {b kappa nu r : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hkappa : 0 < kappa)
    (hnu : 0 < nu) (hr : 0 < r) (hsieve : nu * r < 1)
    (hgap : nu * r < (1 - kappa) * (b / (1 + b)))
    (epsilon : ℝ → ℝ) (retain : ℝ → ℕ → List ℕ → Bool)
    (cap : ℝ → ℕ → ℕ)
    (hepsilon : ∀ delta : ℝ, 0 < delta →
      0 < epsilon delta ∧ epsilon delta ≤ 1 ∧ (epsilon delta) ^ 2 ≤ r)
    (hcap : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (nu * r) ≤ (cap delta N : ℝ))
    (hdensity : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop,
      Even N →
        physicalDensitySum
          (attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N)
          (attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N)
            ≤ (currentK + delta) * (singularSeries N / Real.log (N : ℝ)))
    (hPP : ∀ delta : ℝ, 0 < delta →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
        Even N →
          |primeProductSignedError 2 N N
            (attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N)
            (attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N)
            (W b N (manuscriptHalfProductCutoff kappa N))| ≤
              C * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 : ℕ)) :
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤
        (currentK * Real.log (1 / b) + tolerance) * singularNormalization N := by
  exact eventually_RealB_le_currentK_log_of_actual_density_distribution
    hb hb1 hkappa hnu hr hsieve hgap epsilon retain cap
    hepsilon hcap hdensity
    (eventually_realPhysicalDistributionError_le_of_actual_PP b kappa
      (fun delta N =>
        attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N)
      (fun delta N =>
        attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N)
      hPP)

end

end ImbalancedChen
