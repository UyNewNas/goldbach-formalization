import ImbalancedChen.P3BActualTaggedRankTwo

/-! Audit only: the minimal A-side targets are literal unfoldings of
the existing B predicates. These examples add no production supplier. -/

namespace ImbalancedChen

example (e : ℝ) (m N p : ℕ) :
    P3BActualTaggedRankTwo.historicalFirstTests e m N p ↔
      (ordinaryRosserPrefixAdmissible false
        ((N : ℝ)^HistoricalThirdCoarse.initial e) [p] ∧
        HistoricalThirdCoarse.firstStop e m N [p]) := Iff.rfl

example (N cap : ℕ) (w z : ℝ)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    P3BActualTaggedRankTwo.preservesFirst N cap w z keep tag ↔
      (∀ p q r s : ℕ, q < p → s < r →
        p ∈ roughPrimeUniverse N cap w z → q ∈ roughPrimeUniverse N cap w z →
        r ∈ roughPrimeUniverse N cap w z → s ∈ roughPrimeUniverse N cap w z →
        tag (p*q) = tag (r*s) → keep [p] = keep [r]) := Iff.rfl

end ImbalancedChen
