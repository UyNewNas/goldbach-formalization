import ImbalancedChen.P3BActualCoprimeMeanCorrection
import ImbalancedChen.PowerErrorBudget

/-!
# F044: the actual same-W coprime correction is o(H_N)

This file consumes the finite original prime-slot estimate and the existing PowerErrorBudget supplier. It does
not introduce a normalization axiom, assume a coprime correction, or
assume a prime-product distribution result.

The only mass input is X_W = O(N/log N) for the very same original W_N.
This is precisely the consequence of the explicit finite limsup premise
of argument.tex, Proposition current-positive-product, lines 360--367.
The constant and eventual threshold are chosen before the final target N.

The conclusion is the even-target epsilon formulation of o(H_N), with
the existing singularNormalization. The full labelled product carrier,
including product=N and product>N, is preserved in its statement.
-/

namespace ImbalancedChen.P3BActualCoprimeMeanCorrection

noncomputable section
open Filter Topology Part3
open scoped BigOperators

/-- The manuscript's original source-mass hypothesis and prime cutoff
pay the actual compact coefficient's entire coprime mean correction.

`hMass` is an unsieved same-W mass premise, explicitly present in the
original proposition. It is not the desired error estimate. At a fixed
outer-approximation precision the coefficient, W, rank, prime cutoff,
and mass constant are all fixed before the eventual target quantifier.
-/
theorem eventually_actual_compact_coprime_correction_le_singularNormalization
    {e h epsilon aStar : ℝ} {m k : ℕ} (cap P : ℕ → ℕ)
    (he₀ : 0 ≤ e) (he : e ≤ 1 / 384) (hepsilon : epsilon ≤ e)
    (haStar : 0 < aStar)
    (W : (N : ℕ) → (Fin k → Fin (P N + 1)) → ℝ)
    (hW : ∀ᶠ N : ℕ in atTop, Even N →
      ∀ t ∈ labelledPrimeTuples k (P N), 0 ≤ W N t)
    (hrough : ∀ᶠ N : ℕ in atTop, Even N →
      ∀ t ∈ labelledPrimeTuples k (P N), W N t ≠ 0 →
        ∀ i : Fin k, (N : ℝ) ^ aStar ≤ ((t i).val : ℝ))
    (hMass : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ labelledPrimeTuples k (P N), W N t) ≤
        C * ((N : ℝ) / Real.log (N : ℝ))) :
    let retain := fun M => actualExtendedThirdCompactUpperPolicy e h m M false
    let Q := attachedUpperModuli 1 thirdPrefixRho epsilon retain cap
    let rho := attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      |∑ q ∈ Q N, rho N q *
        (((∑ t ∈ labelledPrimeTuples k (P N),
            if Nat.Coprime (labelledProduct t) q then W N t else 0) -
          (∑ t ∈ labelledPrimeTuples k (P N), W N t)) /
            (Nat.totient q : ℝ))| ≤
        tolerance * singularNormalization N := by
  intro retain Q rho tolerance htolerance
  obtain ⟨C, hC, hMass⟩ := hMass
  have hpower : ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ^ aStar :=
    ((tendsto_rpow_atTop haStar).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 : ℝ))
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
  have hsmall := eventually_powerLog_le_singularNormalization
    (16 * (k : ℝ) * C) (1 - aStar) 0 (by linarith only [haStar])
    tolerance htolerance
  filter_upwards [hW, hrough, hMass, hpower, hlog, hsmall,
    eventually_ge_atTop (2 : ℕ)] with N hWN hroughN hMassN hpowerN hlogN hsmallN hN
  intro hEven
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlogN
  have hL : 0 ≤ 1 + Real.log (N : ℝ) := by linarith only [hlogN]
  have hratio : (1 + Real.log (N : ℝ)) / Real.log (N : ℝ) ≤ 2 :=
    (div_le_iff₀ hlogpos).mpr (by linarith only [hlogN])
  have hpowid : (N : ℝ) ^ (1 - aStar) =
      (N : ℝ) * (N : ℝ) ^ (-aStar) := by
    rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one]
  have hfinite := actual_compact_prime_product_coprime_correction_le
    (e := e) (h := h) (epsilon := epsilon) (aStar := aStar)
    (m := m) (N := N) (k := k) (P := P N) cap hN he₀ he hepsilon hpowerN
    (W N) (hWN hEven) (hroughN hEven)
  have hscalar :
      8 * (k : ℝ) * (∑ t ∈ labelledPrimeTuples k (P N), W N t) *
        (N : ℝ) ^ (-aStar) * (1 + Real.log (N : ℝ)) ≤
      (16 * (k : ℝ) * C) * (N : ℝ) ^ (1 - aStar) *
        (Real.log (N : ℝ)) ^ (0 : ℕ) := by
    calc
      _ ≤ 8 * (k : ℝ) * (C * ((N : ℝ) / Real.log (N : ℝ))) *
          (N : ℝ) ^ (-aStar) * (1 + Real.log (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hL
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNpos.le _)
        exact mul_le_mul_of_nonneg_left (hMassN hEven) (by positivity)
      _ = (8 * (k : ℝ) * C * (N : ℝ) ^ (1 - aStar)) *
          ((1 + Real.log (N : ℝ)) / Real.log (N : ℝ)) := by
        rw [hpowid]
        ring
      _ ≤ (8 * (k : ℝ) * C * (N : ℝ) ^ (1 - aStar)) * 2 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by ring
  exact hfinite.trans (hscalar.trans hsmallN)

end
end ImbalancedChen.P3BActualCoprimeMeanCorrection
