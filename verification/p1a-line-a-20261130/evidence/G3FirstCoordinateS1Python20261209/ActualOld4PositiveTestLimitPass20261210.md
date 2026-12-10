# G3 S1 actual old4 positive cell test limit — PASS, 2026-12-10

Base cdc3c0de91c8843308da28869fe078587b603ba1. ISOLATED_ACTUAL_CONSUMER_REPLAY_PASS. Three exact original declarations from P1ActualVariableFourthFifthCellTestLimit blob ad3350c523c7de19c9218053d72867cec0c610d0: tendsto_actualOld4_positiveCell_refinedIntegral, actualOld4_integral_eq_sum_atoms, tendsto_actualOld4_positiveCell_integral. Imports First and AtomPrimeLimit. Source SHA256 6d7c0aac7f44e548cc7b2bcaffe5780b2b6a380c731ccdb5c080f12cbd236382. Prior source reconstruction recorded in ActualOld4SumMemoryControlPass20261210.md. Object Old4Tail.olean SHA256 1fc13d878f8c5d39faf052da2ddd5f60b5219a68d531875f0e126a535a2f7972. Task 157e0034ef2b4a07b37bd001613cdac4 exit 0, elapsed 38.151s, wall 38.04s, 2 CPU, 10000 MiB, Lean -j1, 3 standard axiom reports. No new math or hypothesis, no numerical coverage or F/S1 closure. This is test-function integral limit, NOT actual residual arithmetic mean. Original module build, complete transitive provenance and independent kernel review remain open.

```text
AVAILABLE_KIB=18887568
REPLAY=/workspace/g3-s1-old4-limit-tail-20261210.0QHhuD/Old4Tail.lean
6d7c0aac7f44e548cc7b2bcaffe5780b2b6a380c731ccdb5c080f12cbd236382  /workspace/g3-s1-old4-limit-tail-20261210.0QHhuD/Old4Tail.lean
5493 /workspace/g3-s1-old4-limit-tail-20261210.0QHhuD/Old4Tail.lean
'ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit.tendsto_actualOld4_positiveCell_refinedIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit.actualOld4_integral_eq_sum_atoms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit.tendsto_actualOld4_positiveCell_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALL=38.04 USER=12.08 SYS=23.07 RSS=6991188 MAJFAULT=2942
1fc13d878f8c5d39faf052da2ddd5f60b5219a68d531875f0e126a535a2f7972  /workspace/g3-s1-old4-limit-tail-20261210.0QHhuD/Old4Tail.olean
OLD4_TAIL_PASS

```

Next smallest reusable group, original new5 test identities and limit with shared signed difference consumer. P1ActualVariableFifthPositiveCellLimit blob 86dcbf853c80fd412ce17312d01cd6fe82a2d37a and P1CorrectedFifthCellArithmeticError blob a81ec31419e21168174a2a3e55eddf00db06eb76. Exact declaration reconstruction, no claims before terminal acceptance:

```lean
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
theorem actual_new_primeTest_eq_sum_atoms
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a b : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (FifthRow m)) (N : ℕ) :
    actualPrimeBoxTestSum N (fun _ : Fin 5 => a) (fun _ => b)
        ((P1OriginalFifthLimit.sourceRegion e chi m omega j).indicator
          (actualNewTest e chi m omega j rows4 licensed4 rows5)) =
      ∑ s : Pattern rows4, actualPrimeBoxTestSum N (fun _ : Fin 5 => a) (fun _ => b)
        ((P1OriginalFifthLimit.sourceRegion e chi m omega j ∩
          P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4 s).indicator
          (fixedNewTest e m j rows4 licensed4 s rows5)) := by
  unfold actualPrimeBoxTestSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _hp
  rw [actual_source_newTest_eq_sum_atoms e chi m omega J5 j hj rows4 licensed4 rows5,
    Finset.mul_sum]
#print axioms actual_new_primeTest_eq_sum_atoms

theorem actualNew5_integral_eq_sum_atoms
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (ha : 0 < a)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (FifthRow m)) :
    (∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j,
      actualNewTest e chi m omega j rows4 licensed4 rows5 t * ∏ i, 1 / t i) =
      ∑ s : Pattern rows4,
        ∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j ∩
            P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4 s,
          fixedNewTest e m j rows4 licensed4 s rows5 t * ∏ i, 1 / t i := by
  have hint (s : Pattern rows4) : IntegrableOn
      ((P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4 s).indicator
        (fun t => fixedNewTest e m j rows4 licensed4 s rows5 t * ∏ i, 1 / t i))
      (P1OriginalFifthIntegral.truncatedCell e chi m omega a j) :=
    (integrableOn_fixedNewTest_weight e chi m omega a ha j rows4 licensed4 s rows5).indicator
      (P1ActualVariableFourthFifthCellTestLimit.measurableSet_liftedAtom rows4 s)
  calc
    _ = ∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j,
        ∑ s : Pattern rows4,
          (P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4 s).indicator
            (fun t => fixedNewTest e m j rows4 licensed4 s rows5 t * ∏ i, 1 / t i) t := by
      apply setIntegral_congr_fun (P1OriginalFifthIntegral.truncatedCell_measurable e chi m omega a j)
      intro t ht
      have hs : t ∈ P1OriginalFifthLimit.sourceRegion e chi m omega j := ht.2
      have h := actual_source_newTest_eq_sum_atoms e chi m omega J5 j hj rows4 licensed4 rows5 t
      simp only [indicator_of_mem hs] at h
      change actualNewTest e chi m omega j rows4 licensed4 rows5 t * (∏ i, 1 / t i) =
        ∑ s : Pattern rows4,
          (P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4 s).indicator
            (fun t => fixedNewTest e m j rows4 licensed4 s rows5 t * ∏ i, 1 / t i) t
      rw [h, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _hs
      by_cases ha : t ∈ P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4 s
      · simp only [indicator_of_mem (show t ∈
          P1OriginalFifthLimit.sourceRegion e chi m omega j ∩
            P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4 s from ⟨hs, ha⟩),
          indicator_of_mem ha]
      · simp only [Set.indicator_of_notMem ha, Set.indicator_of_notMem
          (show t ∉ P1OriginalFifthLimit.sourceRegion e chi m omega j ∩
            P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4 s from fun hh => ha hh.2), zero_mul]
    _ = ∑ s : Pattern rows4, ∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j,
        (P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4 s).indicator
          (fun t => fixedNewTest e m j rows4 licensed4 s rows5 t * ∏ i, 1 / t i) t :=
      integral_finsetSum _ (fun s _hs => hint s)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _hs
      rw [setIntegral_indicator
        (P1ActualVariableFourthFifthCellTestLimit.measurableSet_liftedAtom rows4 s)]
#print axioms actualNew5_integral_eq_sum_atoms

theorem tendsto_actualNew5_positiveCell_integral
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (ha : 0 < a) (hab : a < (19 / 96 : ℝ))
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (FifthRow m)) :
    Tendsto (fun N : ℕ => actualPrimeBoxTestSum N
        (fun _ : Fin 5 => a) (fun _ => (19 / 96 : ℝ))
        ((P1OriginalFifthLimit.sourceRegion e chi m omega j).indicator
          (actualNewTest e chi m omega j rows4 licensed4 rows5))) atTop
      (𝓝 (∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j,
        actualNewTest e chi m omega j rows4 licensed4 rows5 t * ∏ i, 1 / t i)) := by
  rw [actualNew5_integral_eq_sum_atoms e chi m omega a ha J5 j hj rows4 licensed4 rows5]
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Pattern rows4)) (fun s _hs =>
    P1ActualVariableFourthFifthCellTestLimit.tendsto_original_source_liftedAtom_test
      e chi m omega a ha hab J5 j hj rows4 s _
        (continuousOn_fixedNewTest e m j a (19 / 96) ha rows4 licensed4 s rows5))
  apply hlim.congr'
  exact Eventually.of_forall (fun N =>
    (actual_new_primeTest_eq_sum_atoms e chi m omega a (19 / 96) J5 j hj rows4 licensed4 rows5 N).symm)
#print axioms tendsto_actualNew5_positiveCell_integral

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
