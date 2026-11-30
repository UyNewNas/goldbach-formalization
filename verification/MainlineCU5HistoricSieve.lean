import ImbalancedChen.P2HistoricSieveStateInduction

open ImbalancedChen
open ImbalancedChen.P2HistoricSieveStateInduction
open ImbalancedChen.P2HistoricSieveTableSemantics

example (q : ℚ) :
    (sf 16384 8 q).Contains (actualExtendedThirdLowerFactor (q : ℝ)) :=
  sf_contains_actual q

example {q : ℚ} (hq : 2 ≤ q) :
    (sf 16384 8 q).Contains (thirdTailLowerFactor (q : ℝ)) :=
  sf_contains_normalized_lower hq

#print axioms sf_contains_actual
#print axioms sf_contains_normalized_lower
