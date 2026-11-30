import ImbalancedChen.P5OriginalStartsOneSidedCentre

open Filter ImbalancedChen
open ImbalancedChen.P5OriginalStartsOneSidedCentre

example (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ N : ℕ in atTop, ∀ (cap : ℕ) (w tau L : ℝ) (ra rh : List ℕ → Bool),
      Even N → 1 < L → w ≤ L →
      w ≤ (N : ℝ) ^ (417 / 5000 : ℝ) → w ≤ (N : ℝ) ^ (19 / 125 : ℝ) →
      (N : ℝ) ^ (417 / 5000 : ℝ) ≤ (cap : ℝ) → (N : ℝ) ^ (19 / 125 : ℝ) ≤ (cap : ℝ) →
      ((chenPrimePrefix N).card : ℝ) *
          (3 * compiledDensity N cap w ((N : ℝ) ^ (417 / 5000 : ℝ)) tau L ra +
            compiledDensity N cap w ((N : ℝ) ^ (19 / 125 : ℝ)) tau L rh) +
        3 * compiledSharpError N cap w ((N : ℝ) ^ (417 / 5000 : ℝ)) tau L ra +
          compiledSharpError N cap w ((N : ℝ) ^ (19 / 125 : ℝ)) tau L rh -
        eta * singularNormalization N ≤ 3 * currentChenUpsilon1 N + currentChenUpsilon2 N :=
  eventually_actual_grouped_starts_total_pi_lower_paid eta heta

#print axioms eventually_actual_grouped_starts_total_pi_lower_paid
