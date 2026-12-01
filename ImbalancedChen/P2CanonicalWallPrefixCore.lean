import ImbalancedChen.FinitePrimeGeometryCore

/-!
Canonical prime-prefix and tail definitions, shared without the residual
mass estimates. Existing public names and definitions are preserved.
-/
namespace ImbalancedChen.P2CanonicalWallFullResidualPayment
noncomputable section
open scoped Classical BigOperators

abbrev Prefix (j : ℕ) := Fin j → ℕ

/-- The prefix is the first j primes in the actual canonical decreasing
word. The construction is total, but its data theorems retain j<=rank. -/
def canonicalPrefix (j r : ℕ) : Prefix j :=
  primeHistoryTuple j ((r.primeFactorsList.reverse.take j).reverse)

def canonicalTail (j r : ℕ) : ℕ := (r.primeFactorsList.reverse.drop j).prod

end
end ImbalancedChen.P2CanonicalWallFullResidualPayment
