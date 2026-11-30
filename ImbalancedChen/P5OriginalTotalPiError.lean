import ImbalancedChen.ChenInitialPrimeSource

namespace ImbalancedChen.P5OriginalSharpPrime

noncomputable section

open scoped BigOperators

/-- The signed AP error measured against the full prime prefix. -/
def totalPiError (N : ℕ) (S : Finset ℕ) (rho : ℕ → ℝ) : ℝ :=
  ∑ q ∈ S, rho q*(chenPrimeAPCount N N q -
    ((chenPrimePrefix N).card : ℝ)/(Nat.totient q : ℝ))

end

end ImbalancedChen.P5OriginalSharpPrime
