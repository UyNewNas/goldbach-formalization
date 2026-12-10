# G3 S1 original old4 sum consumer — PASS, 2026-12-10

Base 42ff89412c7d67cb823db6cf38e050240a572d04. ISOLATED_ACTUAL_CONSUMER_REPLAY_PASS. Exact original theorem actual_prime_test_eq_sum_atoms from P1ActualVariableFourthFifthCellTestLimit blob ad3350c523c7de19c9218053d72867cec0c610d0. Source SHA256 6434e63f09a19b50b08b400170725830d8695c8c8fa3eb5af0012bca461c22f2 (only import reduced to LocalAtom; original declaration and proof body unchanged). Task 55906c299f2846b3b817eb10547927ce exit 0, 2 CPU 10000 MiB, Lean -j1. Peak RSS 7136932 KiB, elapsed 55.76s, elaboration 20.6ms. First.olean SHA256 4018f3cd9dd7be4b143bdd76797985600d67e13d64065d63743794a8a15d58e7. Clean axiom report. Successful higher-memory and longer-deadline control, not a uniquely isolated causal diagnosis. Do not claim full module build or independent kernel verification. No F/S1 closure, no new math or numerical coverage.

```text
CONTROL_ROOT=/workspace/g3-s1-first-memory-control-20261210.STi0ln
AVAILABLE_KIB=18902416
               total        used        free      shared  buff/cache   available
Mem:           20000        1541         795           2       17941       18459
Swap:           8192          32        8159
real-time non-blocking time  (microseconds, -R) unlimited
core file size              (blocks, -c) 0
data seg size               (kbytes, -d) unlimited
scheduling priority                 (-e) 0
file size                   (blocks, -f) unlimited
pending signals                     (-i) 79959
max locked memory           (kbytes, -l) 65536
max memory size             (kbytes, -m) unlimited
open files                          (-n) 1024
pipe size                (512 bytes, -p) 8
POSIX message queues         (bytes, -q) 819200
real-time priority                  (-r) 0
stack size                  (kbytes, -s) 8192
cpu time                   (seconds, -t) unlimited
max user processes                  (-u) 79959
virtual memory              (kbytes, -v) unlimited
file locks                          (-x) unlimited
MEMORY_CONTROL_START
'ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit.actual_prime_test_eq_sum_atoms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
cumulative profiling times:
	attribute application 0.0236ms
	elaboration 20.6ms
	fix level params 0.071ms
	instantiate metavars 0.307ms
	let-to-have transformation 0.145ms
	overlappingInstancesLinter 1.17ms
	process pre-definitions 0.754ms
	share common exprs 1.63ms
	tactic execution 10.2ms
	tacticAnalysis 1.85ms
	type checking 2.2ms
	typeclass inference 18.9ms
WALL=55.76 USER=10.55 SYS=32.33 RSS=7136932 MAJFAULT=26602
FIRST_EXIT=0
4018f3cd9dd7be4b143bdd76797985600d67e13d64065d63743794a8a15d58e7  /workspace/g3-s1-first-memory-control-20261210.STi0ln/First.olean
MEMORY_CONTROL_FIRST_PASS

```

Next exact three old4 declarations, reuse First and AtomPrimeLimit in the same environment with 10000 MiB and >=13 GiB available resource gate. Source reconstruction:

```lean
import First
import AtomPrimeLimit
namespace ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthEligibilityPartition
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
