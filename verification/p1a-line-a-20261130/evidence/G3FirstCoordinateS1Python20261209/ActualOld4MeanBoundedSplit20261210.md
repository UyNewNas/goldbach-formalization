# G3 S1 positive-cell test mean — bounded old4 split, 2026-12-10

Base 24ac726c9c9391b113cb52684431cfabfb44d3f6. Status: OPEN / NOT_ACCEPTED. No F/S1 or G3 root acceptance. Full transitive source/object provenance and independent kernel review remain open.

Combined prior task 2ee67abecd2742ffaac0d33a74e7b3e1: timed_out, exit 137, elapsed 100.251s. No target axiom reports. Do not infer mathematical failure from timeout or count as PASS. Prior replay path and hash below.

```text
REPLAY=/workspace/g3-s1-actual-gated-test-limit-20261210.52Gx6J/GatedTestLimit.lean
5b858156f0b6a5808856f42f517d0d1f9041a70799cb57db6c547491831d8524  /workspace/g3-s1-actual-gated-test-limit-20261210.52Gx6J/GatedTestLimit.lean
15564 /workspace/g3-s1-actual-gated-test-limit-20261210.52Gx6J/GatedTestLimit.lean

```

Split into original old4 source four declarations, exact source blob ad3350c523c7de19c9218053d72867cec0c610d0, 6321 characters of replay reconstruction. Import existing AtomPrimeLimit object (SHA256 88537cb7c02c00bed6f65f577585b95ba1d71c87df5c63a77435efdb5691312f) and check each original theorem separately with #print axioms. No new mathematics. Task 93a90e06cb3f4031a74177d7c68f2ca8: running, exit null at observation. 2 CPUs, 4096 MiB, timeout 150s. LEAN_PATH scratch plus prior actual atom, integral-limit, full-kernel, bridge, domination, majorant and Cauchy objects and existing read-only C/G19/Mathlib roots. No duplicate pending work, no C/G19 mutation. Poll existing task before any retry; if repeated timeout, check actual resource queue and isolate one declaration, not add more tasks.

## Replay reconstruction
```lean
import AtomPrimeLimit
namespace ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthEligibilityPartition
theorem actual_prime_test_eq_sum_atoms
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a b : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows : Finset ProducerRow) (licensed : ProducerRow → Prop) (N : ℕ) :
    actualPrimeBoxTestSum N (fun _ : Fin 5 => a) (fun _ => b)
        ((P1OriginalFifthLimit.sourceRegion e chi m omega j).indicator
          (actualOldTest e chi omega m j rows licensed)) =
      ∑ s : Pattern rows, actualPrimeBoxTestSum N (fun _ : Fin 5 => a) (fun _ => b)
        ((P1OriginalFifthLimit.sourceRegion e chi m omega j ∩ liftedAtom rows s).indicator
          (fixedOldTest (e : ℝ) (selectedSeed e m j) rows licensed s)) := by
  unfold actualPrimeBoxTestSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [actual_source_test_eq_sum_atoms e chi m omega J5 j hj rows licensed,
    Finset.mul_sum]
#print axioms actual_prime_test_eq_sum_atoms

theorem tendsto_actualOld4_positiveCell_refinedIntegral
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (ha : 0 < a) (haRho : a < (19 / 96 : ℝ))
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows : Finset ProducerRow) (licensed : ProducerRow → Prop) :
    Tendsto (fun N : ℕ => actualPrimeBoxTestSum N
        (fun _ : Fin 5 => a) (fun _ => (19 / 96 : ℝ))
        ((P1OriginalFifthLimit.sourceRegion e chi m omega j).indicator
          (actualOldTest e chi omega m j rows licensed))) atTop
      (𝓝 (∑ s : Pattern rows,
        ∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j ∩ liftedAtom rows s,
          fixedOldTest (e : ℝ) (selectedSeed e m j) rows licensed s t * ∏ i, 1 / t i)) := by
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Pattern rows)) (fun s _ =>
    tendsto_original_source_liftedAtom_test e chi m omega a ha haRho J5 j hj rows s _
      (continuousOn_fixedOldTest (e : ℝ) (selectedSeed e m j) a (19 / 96) ha rows licensed s))
  apply hlim.congr'
  exact Eventually.of_forall (fun N =>
    (actual_prime_test_eq_sum_atoms e chi m omega a (19 / 96) J5 j hj rows licensed N).symm)
#print axioms tendsto_actualOld4_positiveCell_refinedIntegral

theorem actualOld4_integral_eq_sum_atoms
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (ha : 0 < a)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows : Finset ProducerRow) (licensed : ProducerRow → Prop) :
    (∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j,
      actualOldTest e chi omega m j rows licensed t * ∏ i, 1 / t i) =
      ∑ s : Pattern rows,
        ∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j ∩ liftedAtom rows s,
          fixedOldTest (e : ℝ) (selectedSeed e m j) rows licensed s t * ∏ i, 1 / t i := by
  have hint (s : Pattern rows) : IntegrableOn
      ((liftedAtom rows s).indicator (fun t =>
        fixedOldTest (e : ℝ) (selectedSeed e m j) rows licensed s t * ∏ i, 1 / t i))
      (P1OriginalFifthIntegral.truncatedCell e chi m omega a j) :=
    (integrableOn_fixedOldTest_weight e chi m omega a ha j rows licensed s).indicator
      (measurableSet_liftedAtom rows s)
  calc
    _ = ∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j,
        ∑ s : Pattern rows, (liftedAtom rows s).indicator (fun t =>
          fixedOldTest (e : ℝ) (selectedSeed e m j) rows licensed s t * ∏ i, 1 / t i) t := by
      apply setIntegral_congr_fun (P1OriginalFifthIntegral.truncatedCell_measurable e chi m omega a j)
      intro t ht
      have hs : t ∈ P1OriginalFifthLimit.sourceRegion e chi m omega j := ht.2
      have h := actual_source_test_eq_sum_atoms e chi m omega J5 j hj rows licensed t
      simp only [indicator_of_mem hs] at h
      change actualOldTest e chi omega m j rows licensed t * (∏ i, 1 / t i) =
        ∑ s : Pattern rows, (liftedAtom rows s).indicator (fun t =>
          fixedOldTest (e : ℝ) (selectedSeed e m j) rows licensed s t * ∏ i, 1 / t i) t
      rw [h, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      by_cases ha : t ∈ liftedAtom rows s
      · simp only [indicator_of_mem (show t ∈
          P1OriginalFifthLimit.sourceRegion e chi m omega j ∩ liftedAtom rows s
            from ⟨hs, ha⟩), indicator_of_mem ha]
      · simp only [Set.indicator_of_notMem ha, Set.indicator_of_notMem
          (show t ∉ P1OriginalFifthLimit.sourceRegion e chi m omega j ∩ liftedAtom rows s
            from fun hh => ha hh.2), zero_mul]
    _ = ∑ s : Pattern rows, ∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j,
        (liftedAtom rows s).indicator (fun t =>
          fixedOldTest (e : ℝ) (selectedSeed e m j) rows licensed s t * ∏ i, 1 / t i) t :=
      integral_finsetSum _ (fun s _ => hint s)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [setIntegral_indicator (measurableSet_liftedAtom rows s)]
#print axioms actualOld4_integral_eq_sum_atoms

theorem tendsto_actualOld4_positiveCell_integral
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (ha : 0 < a) (haRho : a < (19 / 96 : ℝ))
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows : Finset ProducerRow) (licensed : ProducerRow → Prop) :
    Tendsto (fun N : ℕ => actualPrimeBoxTestSum N
        (fun _ : Fin 5 => a) (fun _ => (19 / 96 : ℝ))
        ((P1OriginalFifthLimit.sourceRegion e chi m omega j).indicator
          (actualOldTest e chi omega m j rows licensed))) atTop
      (𝓝 (∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j,
        actualOldTest e chi omega m j rows licensed t * ∏ i, 1 / t i)) := by
  rw [actualOld4_integral_eq_sum_atoms e chi m omega a ha J5 j hj rows licensed]
  exact tendsto_actualOld4_positiveCell_refinedIntegral
    e chi m omega a ha haRho J5 j hj rows licensed
#print axioms tendsto_actualOld4_positiveCell_integral

end
end ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit
```

## Output at observation
```text
REPLAY=/workspace/g3-s1-old4-mean-20261210.HxwTvM/Old4Mean.lean
5758bc55d365709832dcaba27e3b8079f27f1722a438cdd11af4400422cc2055  /workspace/g3-s1-old4-mean-20261210.HxwTvM/Old4Mean.lean
6469 /workspace/g3-s1-old4-mean-20261210.HxwTvM/Old4Mean.lean

```

## Remaining exact arithmetic interfaces
P1VariableOwnCubeResidualUniformity blob 6c0c518fc994643e2b789b41c1216049afbc97cc: exists_actualPrimeTupleOwnCubeMinus_uniform_levels_threshold, actualPrimeBoxVariableOwnCubeMinusSum, tendsto_actualPrimeBoxVariableOwnCubeMinus_error. The first uses compact normalized physical quotient threshold exists_actualSmallRosserMinusDensity_quotient_compact_normalized_threshold on compact image of (lambda,t) under (lambda-sum t,t_last), with lambda in Icc lower upper, a>0 and weak own-cube gate defining compactness. Pointwise actual strict own-cube dictionary retained. Second error theorem uses prime mass and uniform weighted-sum replacement, without requiring profile continuity. This is source audit only, no acceptance. Reuse existing actualOld4_mem_interval and actualNext5_mem_interval; no new global continuity condition or assumption on residual. After old4 receipt, verify original new5 and gated difference mean, then actual arithmetic error and positiveCellCharge_eq_residualSums. Global assembly and variable-old tail still open. Zero new numerical coverage and no F/S1 closure.
