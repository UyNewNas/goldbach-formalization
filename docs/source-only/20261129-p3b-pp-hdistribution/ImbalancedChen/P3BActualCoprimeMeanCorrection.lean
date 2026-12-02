import ImbalancedChen.P3BActualAttachedCoarseCap
import ImbalancedChen.P3BCoprimeMeanPrimeBudget
import Mathlib.Tactic

/-!
# F044: the original prime-slot coprime correction for the actual compact coefficient

Source baseline: B head a87d67baf3f2c95b548695870e027da820a7a02f;
pinned Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.

Manuscript: argument.tex, eq:current-coprime-correction, frozen blob
90234d94460f1d7d59982635d7bf54c9b19250da, lines 360--407.

The final declaration uses the existing actual compact policy, its literal
attached Q and rho, and arbitrary nonnegative labelled original-prime W
whose nonzero support has the prescribed lower prime cutoff. No coprime
error, distribution estimate, density estimate, or prime-divisor budget
is assumed by that declaration. The active support cap is discharged by
the already proved actual compact support supplier.

No product=N or product>N tuples are removed. The proof keeps the complete
labelled carrier and only bounds the coprimality mask in the mean. It does
not rewrite the moving congruence kernel or discard its diagonal.

The finite estimate is the substantive O(X_W N^(-a_*) log N) part of F044.
P3BActualCoprimeMeanCorrectionTerminal supplies the o(H_N) consequence
from the manuscript same-W mass hypothesis and the existing
singular-normalization transport.
-/

namespace ImbalancedChen.P3BActualCoprimeMeanCorrection

noncomputable section
open scoped BigOperators
open Part3 P3BActualAttachedCoarseCap

/-- F044's nonzero correction estimate for the current actual compact
coefficient, with an explicit constant and the exact original prime mass.

`P` is only the labelled-prime enumeration cap. The full product need not
be below N, be different from N, or be squarefree. Multiplicities and all
original prime slots survive. The only W assumptions are the manuscript's
nonnegativity and prime lower cutoff; no smoothness premise is needed for
this arithmetic step.

The coefficient is the same attachedUpperCoefficient used by the current
density and retained-mode upper terminal, not a freely supplied rho.
-/
theorem actual_compact_prime_product_coprime_correction_le
    {e h epsilon aStar : ℝ} {m N k P : ℕ} (cap : ℕ → ℕ)
    (hN : 2 ≤ N) (he₀ : 0 ≤ e) (he : e ≤ 1 / 384) (hepsilon : epsilon ≤ e)
    (hpower : 2 ≤ (N : ℝ) ^ aStar)
    (W : (Fin k → Fin (P + 1)) → ℝ)
    (hW : ∀ t ∈ labelledPrimeTuples k P, 0 ≤ W t)
    (hrough : ∀ t ∈ labelledPrimeTuples k P, W t ≠ 0 →
      ∀ i : Fin k, (N : ℝ) ^ aStar ≤ ((t i).val : ℝ)) :
    let retain := fun M => actualExtendedThirdCompactUpperPolicy e h m M false
    let Q := attachedUpperModuli 1 thirdPrefixRho epsilon retain cap N
    let rho := attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N
    |∑ q ∈ Q, rho q *
      (((∑ t ∈ labelledPrimeTuples k P,
          if Nat.Coprime (labelledProduct t) q then W t else 0) -
        (∑ t ∈ labelledPrimeTuples k P, W t)) / (Nat.totient q : ℝ))| ≤
      8 * (k : ℝ) * (∑ t ∈ labelledPrimeTuples k P, W t) *
        (N : ℝ) ^ (-aStar) * (1 + Real.log (N : ℝ)) := by
  classical
  intro retain Q rho
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hactive : ∀ q ∈ activeModuli e h epsilon m N cap, 0 < q ∧ q ≤ N := by
    intro q hq
    obtain ⟨hqpos, _, _, _, hqcap⟩ :=
      activeModuli_geometry e h epsilon m N cap hN he₀ he hepsilon hq
    have hpow : (N : ℝ) ^ thirdPrefixTheta ≤ (N : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNreal
        (by norm_num [thirdPrefixTheta] : thirdPrefixTheta ≤ (1 : ℝ))
    exact ⟨hqpos, by exact_mod_cast hqcap.trans hpow⟩
  apply labelled_coprime_correction_le_power_budget Q rho hN hpower _ _ W hW hrough
  · intro q hq hnz
    exact hactive q (Finset.mem_filter.mpr ⟨hq, hnz⟩)
  · intro q hq
    dsimp only [rho, attachedUpperCoefficient]
    exact actualSmallRoughRho_abs_le_one _ _ _ _ _ _ _

end
end ImbalancedChen.P3BActualCoprimeMeanCorrection
