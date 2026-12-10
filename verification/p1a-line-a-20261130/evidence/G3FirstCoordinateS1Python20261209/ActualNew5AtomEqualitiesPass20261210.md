# G3 S1 new5 atom equalities — PASS, 2026-12-10

Base 864a4a2550d5f36973fbbd20cc12dfed6a7df3e9. ISOLATED_ACTUAL_CONSUMER_REPLAY_PASS. Exact original actual_new_primeTest_eq_sum_atoms and actualNew5_integral_eq_sum_atoms, source blob 86dcbf853c80fd412ce17312d01cd6fe82a2d37a. Prior replay reconstruction in ActualNew5AtomEqualitiesSplit20261210.md. Source SHA256 2238b07e4fc7d15760e86174fad415189a1ed3fbbbdd379118843a86cf3f7010; object SHA256 decf2c443851043135e8d9cae41a0f88ae467806442492dcbc42d5dc904d8380. Task 1a8f545b97504da3b746b936cc0725e2 exit 0, elapsed 61.403s, wall 61.24s, 2 CPU, 10000 MiB. Both standard axiom reports. No mathematical statement changes or new assumptions. This is not the original module build, full transitive provenance or independent kernel review. No F/S1 closure or numerical coverage. 

```text
AVAILABLE_KIB=19011036
REPLAY=/workspace/g3-s1-new5-atom-equalities-20261210.J9YHSO/New5AtomEqualities.lean
2238b07e4fc7d15760e86174fad415189a1ed3fbbbdd379118843a86cf3f7010  /workspace/g3-s1-new5-atom-equalities-20261210.J9YHSO/New5AtomEqualities.lean
4878 /workspace/g3-s1-new5-atom-equalities-20261210.J9YHSO/New5AtomEqualities.lean
'ImbalancedChen.P1ActualVariableFifthPositiveCellLimit.actual_new_primeTest_eq_sum_atoms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthPositiveCellLimit.actualNew5_integral_eq_sum_atoms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALL=61.24 USER=16.40 SYS=37.14 RSS=7012896 MAJFAULT=4150
decf2c443851043135e8d9cae41a0f88ae467806442492dcbc42d5dc904d8380  /workspace/g3-s1-new5-atom-equalities-20261210.J9YHSO/New5AtomEqualities.olean
NEW5_ATOM_EQUALITIES_PASS

```

Next original single declaration tendsto_actualNew5_positiveCell_integral, importing New5AtomEqualities and AtomPrimeLimit, omitting unnecessary Old4Tail consumer. Retain exact original statement/body. Then gated difference using Old4Tail and new5 limit. Source reconstruction:

```lean
import New5AtomEqualities
import AtomPrimeLimit
namespace ImbalancedChen.P1ActualVariableFifthPositiveCellLimit
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthContinuation
open P1OriginalVariableFifthContinuation P1CorrectedFifthDensityDictionary
open P1OriginalVariableFourthEligibilityPartition P1ActualVariableFifthProfiles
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
end
end ImbalancedChen.P1ActualVariableFifthPositiveCellLimit
```
