import ImbalancedChen.P2OriginalSaving19Direct00LU
import ImbalancedChen.P2OriginalSaving19HigherMoments

/-! Exact Q80 and Q96 check of the same original G19 cell 00, simplex 0. -/
namespace ImbalancedChen.P2OriginalSaving19Direct00
open P2OriginalSaving19Original28918 P2OriginalSaving19RowNumerics
open P2OriginalSaving19HigherMoments P2OriginalLogMomentQ96CheckerSourceOnly
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

def momentQ (j : Fin 10) (k : ℕ) : ℚ :=
  rationalMoment (fun i => gapQ (vertices i))
    (fun i => 1 - factorsQ (vertices i) j / topsOf row j) k

def savedQ80 : Fin 10 → ℤ := ![223715091813231429146, 243836725014720429762, 175451819875193653081, 540386383004951903861, 208681187597528508097, 443694450592304814666, 482220998682511591720, 542783189871415701929, 508195511639769104855, 424408015639575199546]

theorem firstMoment : ∀ j : Fin 10,
    momentQ j 1 = 1 - meansOf row j / topsOf row j := by
  decide +kernel

theorem factorFloors : ∀ j : Fin 10,
    savedQ80 j = factorFloorQ80 (momentQ j) := by
  decide +kernel

theorem saved_q96 : (6729532351297 : ℤ) =
    max (oldFloorQ96 (massOf row) (meansOf row))
      (newFloorQ96 (massOf row) (meansOf row) momentQ) := by
  unfold newFloorQ96 newEvaluator
  rw [totalLowerQ80_integer_formula]
  simp_rw [← factorFloors]
  decide +kernel

#print axioms firstMoment
#print axioms factorFloors
#print axioms saved_q96
end ImbalancedChen.P2OriginalSaving19Direct00
