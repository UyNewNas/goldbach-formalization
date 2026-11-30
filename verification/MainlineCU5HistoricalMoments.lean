import ImbalancedChen.P5OriginalU5HistoricalMoments

open ImbalancedChen.P5OriginalU5PairMesh ImbalancedChen.P5OriginalU5HistoricalMoments
open ImbalancedChen.P5OriginalU5CellLowerBound
open ImbalancedChen.Certificates.P2HistoricLogPointInterpreter (logI logI_contains_of_one_le)

example (q : ℚ) (hq : 1 ≤ q) : (logI q).Contains (Real.log (q : ℝ)) :=
  logI_contains_of_one_le q hq

example (p : Index 512) (hp : p.1 ≤ p.2) :
    (massQ80 512 p).Contains (mass 512 p) ∧
      (firstMomentQ80 512 p).Contains (firstMoment 512 p) ∧
      (secondMomentQ80 512 p).Contains (secondMoment 512 p) :=
  cellMomentsQ80_contains (by decide) p hp

/- Exact directed numerators from the frozen Python `pair_cell` formulas
for the first strict diagonal cell. -/
set_option maxRecDepth 4096 in
example : (massQ80 512 (0, 0), firstMomentQ80 512 (0, 0), secondMomentQ80 512 (0, 0)) =
    (⟨1557573774903534299, 1557573774903534300⟩,
      ⟨129971188428195362, 129971188428195370⟩,
      ⟨130040751941456805, 130040751941456813⟩) := by decide +kernel

/- The adjacent off-diagonal rectangle uses the original product order. -/
set_option maxRecDepth 4096 in
example : (massQ80 512 (0, 1), firstMomentQ80 512 (0, 1), secondMomentQ80 512 (0, 1)) =
    (⟨3110155009127815502, 3110155009127815504⟩,
      ⟨259595228105262831, 259595228105262832⟩,
      ⟨260011940369652174, 260011940369652175⟩) := by decide +kernel

#print axioms cellMomentsQ80_contains
#print axioms logI_contains_of_one_le
