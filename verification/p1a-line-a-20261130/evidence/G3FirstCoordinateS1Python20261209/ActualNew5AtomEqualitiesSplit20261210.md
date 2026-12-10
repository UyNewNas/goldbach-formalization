# G3 S1 new5 gated test split, 2026-12-10

Base a6bd1a836782c614aa5b37175416927e5666b097. OPEN / NOT_ACCEPTED for new5. Prior old4 accepted receipt preserved. Combined new5/gated task e371b99ab7b941049d676a1b1e411aad terminated exit 124, no target reports. No mathematical error established. Wall 105.22s, user 9.01s, system 87.15s, RSS 6361912 KiB, major faults 7372.

```text
AVAILABLE_KIB=18963656
REPLAY=/workspace/g3-s1-new5-gated-limit-20261210.xDl8xe/New5Gated.lean
72979737c51d28dfbe9102260c21baa6aa6cef9f0056deb67110ca58def05962  /workspace/g3-s1-new5-gated-limit-20261210.xDl8xe/New5Gated.lean
9288 /workspace/g3-s1-new5-gated-limit-20261210.xDl8xe/New5Gated.lean
Command exited with non-zero status 124
WALL=105.22 USER=9.01 SYS=87.15 RSS=6361912 MAJFAULT=7372

```

New bounded task 1a8f545b97504da3b746b936cc0725e2, initial state queued: original actual_new_primeTest_eq_sum_atoms and actualNew5_integral_eq_sum_atoms only, source blob 86dcbf853c80fd412ce17312d01cd6fe82a2d37a, import LocalAtom (verified hash 993d839aaab7b8c6cfa85b019b405e738290b27f2d255762462f116c72ed0631) instead of Old4Tail. Avoid importing later consumers, no proof change. 2 CPU, 10000 MiB, >=13GiB available gate, Lean -j1, 145s inner deadline. Source follows. Do not count until exit 0, both standard axiom reports, output object hash and NEW5_ATOM_EQUALITIES_PASS. If another timeout, stop repeated same-worker new5 runs and examine runtime/storage or compatible worker. No C/G19 changes; no new assumptions or scope changes. Original module and independent kernel/provenance checks remain open.

```lean
import LocalAtom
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

end
end ImbalancedChen.P1ActualVariableFifthPositiveCellLimit
```

Actual arithmetic uniform residual remains separate. Original P1VariableOwnCubeResidualUniformity blob 6c0c518fc994643e2b789b41c1216049afbc97cc: compact uniform threshold, exact variable sum, weighted uniform error. Source audit only; not accepted. Reuse actual compact quotient threshold and existing own-cube dictionary rather than introduce profile continuity. After successful atom equalities, combine with old4 and atom prime limit for new5 test limit and gated difference. No F/S1 closure.
