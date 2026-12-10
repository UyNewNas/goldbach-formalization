# G3 S1 actual new5 positive cell test limit — PASS, 2026-12-10

Base fb88cb3feda14bd2f144df6ff6f31f33a25d53b2. ISOLATED_ACTUAL_CONSUMER_REPLAY_PASS. Exact original tendsto_actualNew5_positiveCell_integral from P1ActualVariableFifthPositiveCellLimit blob 86dcbf853c80fd412ce17312d01cd6fe82a2d37a. Imports New5AtomEqualities and AtomPrimeLimit. Source SHA256 599c644a76e36da9758a390824bed865fc6b10551517ba3f023132c5658f7b62; object New5Limit.olean SHA256 680307aad5339b33471bb18e4ec15fd0d646c88f8d9f92adaae16340da4fed03. Source reconstruction in ActualNew5AtomEqualitiesPass20261210.md. Task 4bce506cde78492597c7dfd3c6a3d754 exit 0, elapsed 8.141s, wall 7.81s, 2 CPU, 10000 MiB, Lean -j1. One clean axiom report. No new mathematics, assumptions, numerical coverage or F/S1 closure. Test-function integral limit only; not arithmetic residual mean, original module build or independent kernel verification.

```text
AVAILABLE_KIB=18994264
REPLAY=/workspace/g3-s1-new5-positive-limit-20261210.KUgP0T/New5Limit.lean
599c644a76e36da9758a390824bed865fc6b10551517ba3f023132c5658f7b62  /workspace/g3-s1-new5-positive-limit-20261210.KUgP0T/New5Limit.lean
1905 /workspace/g3-s1-new5-positive-limit-20261210.KUgP0T/New5Limit.lean
'ImbalancedChen.P1ActualVariableFifthPositiveCellLimit.tendsto_actualNew5_positiveCell_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALL=7.81 USER=4.75 SYS=2.91 RSS=7051188 MAJFAULT=65
680307aad5339b33471bb18e4ec15fd0d646c88f8d9f92adaae16340da4fed03  /workspace/g3-s1-new5-positive-limit-20261210.KUgP0T/New5Limit.olean
NEW5_LIMIT_PASS

```

Next minimal gated difference consumer, exact original actualPrimeBoxTestSum_region_sub and tendsto_gatedTest_integral. Reuse New5Limit and Old4Tail; no prefix rebuild. Reconstruction:

```lean
import New5Limit
import Old4Tail

namespace ImbalancedChen.P1CorrectedFifthCellArithmeticError
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators

theorem actualPrimeBoxTestSum_region_sub {k : ℕ}
    (N : ℕ) (a b : Fin k → ℝ) (R : Set (Fin k → ℝ))
    (f g : (Fin k → ℝ) → ℝ) :
    actualPrimeBoxTestSum N a b (fun t => if t ∈ R then f t - g t else 0) =
      actualPrimeBoxTestSum N a b (fun t => if t ∈ R then f t else 0) -
        actualPrimeBoxTestSum N a b (fun t => if t ∈ R then g t else 0) := by
  unfold actualPrimeBoxTestSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _hp
  dsimp only
  split_ifs <;> ring
#print axioms actualPrimeBoxTestSum_region_sub

end
end ImbalancedChen.P1CorrectedFifthCellArithmeticError

namespace ImbalancedChen.P1ActualVariableFifthPositiveCellLimit
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthContinuation
open P1OriginalVariableFifthContinuation P1CorrectedFifthDensityDictionary
open P1OriginalVariableFourthEligibilityPartition P1ActualVariableFifthProfiles
theorem tendsto_gatedTest_integral
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (ha : 0 < a) (hab : a < (19 / 96 : ℝ))
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (J5 : Finset (Label5 m)) (rows5 : Finset (FifthRow m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5) :
    Tendsto (fun N : ℕ => actualPrimeBoxTestSum N
        (fun _ : Fin 5 => a) (fun _ => (19 / 96 : ℝ))
        (fun t => if t ∈ P1OriginalFifthLimit.sourceRegion e chi m omega j then
          gatedDifference e chi m omega j rows4 licensed4 rows5 t else 0)) atTop
      (𝓝 (variableCellIntegral e chi m omega a j rows4 licensed4 rows5)) := by
  have hnew := tendsto_actualNew5_positiveCell_integral
    e chi m omega a ha hab J5 j hj rows4 licensed4 rows5
  have hold := P1ActualVariableFourthFifthCellTestLimit.tendsto_actualOld4_positiveCell_integral
    e chi m omega a ha hab J5 j hj rows4 licensed4
  have hIntegral : variableCellIntegral e chi m omega a j rows4 licensed4 rows5 =
      (∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j,
        actualNewTest e chi m omega j rows4 licensed4 rows5 t * ∏ i, 1 / t i) -
      ∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j,
        P1ActualVariableFourthFifthCellTestLimit.actualOldTest e chi omega m j rows4 licensed4 t *
          ∏ i, 1 / t i := by
    unfold variableCellIntegral variableCellKernel gatedDifference
    simp_rw [sub_mul]
    exact integral_sub
      (integrableOn_actualNew5_weight e chi m omega a ha J5 j hj rows4 licensed4 rows5)
      (P1ActualVariableFourthFifthCellTestLimit.integrableOn_actualOld4_weight
        e chi m omega a ha J5 j hj rows4 licensed4)
  rw [hIntegral]
  apply (hnew.sub hold).congr'
  apply Eventually.of_forall
  intro N
  symm
  exact P1CorrectedFifthCellArithmeticError.actualPrimeBoxTestSum_region_sub N
    (fun _ : Fin 5 => a) (fun _ => (19 / 96 : ℝ))
    (P1OriginalFifthLimit.sourceRegion e chi m omega j)
    (actualNewTest e chi m omega j rows4 licensed4 rows5)
    (P1ActualVariableFourthFifthCellTestLimit.actualOldTest e chi omega m j rows4 licensed4)
#print axioms tendsto_gatedTest_integral

end
end ImbalancedChen.P1ActualVariableFifthPositiveCellLimit
```
