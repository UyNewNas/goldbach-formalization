import ImbalancedChen.P5OriginalStartsCommonBetaCount

open ImbalancedChen
open ImbalancedChen.P5OriginalStartsCommonBetaCount
open ImbalancedChen.P5OriginalStartsOneSidedCentre

example (C K epsilon : ℝ) (N : ℕ) (z tau : ℝ) (retain : List ℕ → Bool) :
    rawMain C K epsilon N z tau retain =
      reciprocalTotientDensity (fixedEvenRoughSupport retain N (commonCap N) 0 z)
        (fixedEvenRoughCoefficient retain N (commonCap N) 0 z) -
      actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
        P2LowerFiniteCellRounding.roundingLoss retain N (commonCap N)
          (commonPresieve epsilon N) z tau -
      (actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
        actualSmallRosserDensityError C K (rootLevel N) epsilon) *
        reciprocalTotientDensity
          (P2LowerFiniteCellRounding.«universe» N (commonCap N) (commonPresieve epsilon N) z)
          (fun d => |P2LowerFiniteCellRounding.coefficient retain N (commonCap N)
            (commonPresieve epsilon N) z tau d|) := rfl

example :
    ∃ C K : ℝ, 0 < C ∧ 1 < K ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon < 1 / 8 →
      ∀ eta : ℝ, 0 < eta → ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (ra rh : List ℕ → Bool) (tau : ℝ),
        ((chenPrimePrefix N).card : ℝ) *
            (3 * rawMain C K epsilon N (cutoffA N) tau ra +
              rawMain C K epsilon N (cutoffH N) tau rh) +
          3 * compiledSharpError N (commonCap N) (commonPresieve epsilon N) (cutoffA N) tau
            (commonBetaLevel epsilon N) ra +
          compiledSharpError N (commonCap N) (commonPresieve epsilon N) (cutoffH N) tau
            (commonBetaLevel epsilon N) rh -
          eta * singularNormalization N ≤ 3 * currentChenUpsilon1 N + currentChenUpsilon2 N :=
  exists_original_common_beta_grouped_count

#print axioms exists_original_common_beta_grouped_count
