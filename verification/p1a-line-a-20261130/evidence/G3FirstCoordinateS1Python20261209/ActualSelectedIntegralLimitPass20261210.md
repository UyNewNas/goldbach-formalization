# G3 S1 actual selected integral zero-cutoff limit — 2026-12-10

Status: ISOLATED_ACTUAL_CONSUMER_REPLAY_PASS. Continuous full actual variable-old integral chain locally closed, no arithmetic mean identification or F/S1 root acceptance. Complete transitive source/object provenance, original module builds, independent leanchecker review remain open.

Base ff9da57a87ed203e30e64f0381f81b0748b375b0. Exact original declarations extracted from P1ActualVariableFifthPositiveCellLimit (86dcbf853c80fd412ce17312d01cd6fe82a2d37a) variableCellIntegral, P1ActualVariableFifthGlobalPositiveLimit (76a5904d0fbeb9fc98dc8ddd922ec95aea7905d6) actual selectedIntegral with original section variables, and P1ActualVariableFifthUntruncatedDomination (2010d63a0e7b271cf58523de390887df62f7b549) fullCellIntegral through tendsto_selectedCellIntegral_fullSelectedIntegral. Original conditions retained; no replacement of actual source by coarse policy, no new assumptions. Exact source /workspace/g3-s1-actual-integral-limit-20261210.KqSLpD/ActualIntegralLimit.lean SHA256 2fc0f1bb722863e0d5da7d7eb396b586ab666e4723cf96c95dc1fc5c247c3c83, 6541 bytes; captured by cat task e8f3f5a6c657448588b61c7a9ecaf19f.

Task e02063021d6e4edbb185d7b456804f52, exit 0, elapsed 20.757s, 2 CPU, 6144 MiB, timeout 150s. Reuse previous LocalAtom and ActualIntegralBridge objects, verify pinned hashes before compile. New FullKernel.olean SHA256 9d0289cec662805c218020abd45a3eccd78f8e7fced52c35fc632c33b6414536 and ActualIntegralLimit.olean SHA256 26ceabcd7b1193215adb14c70d771012e26d2963d3983a17f5b2887c76ed8e41 in same scratch directory. Four clean standard axiom reports, three new targets and one previous. No G19/C mutation; binary upload not supported by current connector.

## Exact replay
```lean
import FullKernel
namespace ImbalancedChen.P1ActualVariableFifthPositiveCellLimit
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFifthContinuation
def variableCellIntegral (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (j : Label5 m)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (FifthRow m)) : ℝ :=
  ∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j,
    variableCellKernel e chi m omega j rows4 licensed4 rows5 t


end
end ImbalancedChen.P1ActualVariableFifthPositiveCellLimit
namespace ImbalancedChen.P1ActualVariableFifthGlobalSourceAssembly
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFifthContinuation P1OriginalCoarseFifthContinuation
section PositiveMean
variable (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
  (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
  (J5 : Finset (P1OriginalVariableFifthContinuation.Label5 m)) (rows5 : Finset (FifthRow m))

/-- Actual selected variable5-minus-ACTUAL-old4 integral, with both strict
own-cube gates and the original initial firstStop/rawQ3 source. -/
def selectedIntegral (a : ℝ) : ℝ :=
  ∑ j ∈ selectedFifthCells e chi m omega J5,
    P1ActualVariableFifthPositiveCellLimit.variableCellIntegral e chi m omega a j rows4 licensed4 rows5


end PositiveMean
end
end ImbalancedChen.P1ActualVariableFifthGlobalSourceAssembly
namespace ImbalancedChen.P1ActualVariableFifthUntruncatedDomination
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical BigOperators
open HistoricalThirdCoarse VariableEnvelope P2OriginalFourthCapProducerInterface P1OriginalCoarseFifthContinuation P1CorrectedFifthDensityDictionary P1ActualVariableFifthProfiles P1OriginalFifthIntegral
def fullCellIntegral (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (P1OriginalVariableFifthContinuation.FifthRow m)) (j : Label5 m) : ℝ :=
  ∫ t in P1OriginalFifthUntruncatedIntegral.fullCell e chi m omega j,
    actualKernel e chi m omega j rows4 licensed4 rows5 t

def fullSelectedIntegral (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (J5 : Finset (Label5 m)) (rows5 : Finset (P1OriginalVariableFifthContinuation.FifthRow m)) : ℝ :=
  ∑ j ∈ selectedFifthCells e chi m omega J5,
    fullCellIntegral e chi m omega rows4 licensed4 rows5 j

/-- Reuses the exact canonical per-owner variableCellIntegral. -/
abbrev selectedCellIntegral (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (J5 : Finset (Label5 m)) (rows5 : Finset (P1OriginalVariableFifthContinuation.FifthRow m)) : ℝ → ℝ :=
  P1ActualVariableFifthGlobalSourceAssembly.selectedIntegral e chi m omega rows4 licensed4 J5 rows5

theorem fullCellIntegral_nonneg_le_coarse
    (e : ℚ) (he : 0 ≤ e) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ selectedFifthCells e chi m omega J5)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (P1OriginalVariableFifthContinuation.FifthRow m)) :
    0 ≤ fullCellIntegral e chi m omega rows4 licensed4 rows5 j ∧
      fullCellIntegral e chi m omega rows4 licensed4 rows5 j ≤
        ∫ t in P1OriginalFifthUntruncatedIntegral.fullCell e chi m omega j, coarseMajorant e m j t := by
  have hK := P1OriginalFifthUntruncatedIntegral.fullCell_measurable e chi m omega j
  constructor
  · exact setIntegral_nonneg hK (fun t ht =>
      (actualKernel_domination e he chi m omega J5 j hj rows4 licensed4 rows5 t ht).1)
  · exact setIntegral_mono_on
      (integrableOn_actualKernel_fullCell e he chi m omega homega homegaRho J5 j hj rows4 licensed4 rows5)
      (integrableOn_coarseMajorant e he chi m omega homega homegaRho J5 j hj) hK
      (fun t ht => (actualKernel_domination e he chi m omega J5 j hj rows4 licensed4 rows5 t ht).2)

/-- Genuine a↓0 convergence to a specified FULL actual-variable integral,
not an unnamed limit or a coarse-source identification. -/
theorem tendsto_variableCellIntegral_fullCellIntegral
    (e : ℚ) (he : 0 ≤ e) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ selectedFifthCells e chi m omega J5)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (P1OriginalVariableFifthContinuation.FifthRow m)) :
    Tendsto (fun a : ℝ => P1ActualVariableFifthPositiveCellLimit.variableCellIntegral
      e chi m omega a j rows4 licensed4 rows5) (𝓝[Ioi 0] (0 : ℝ))
      (𝓝 (fullCellIntegral e chi m omega rows4 licensed4 rows5 j)) := by
  exact tendsto_positive_cut_integral_of_integrable e chi m omega j
    (actualKernel e chi m omega j rows4 licensed4 rows5)
    (integrableOn_actualKernel_fullCell e he chi m omega homega homegaRho J5 j hj rows4 licensed4 rows5)

/-- The finite exact selected sum has its real full-integral limit. -/
theorem tendsto_selectedCellIntegral_fullSelectedIntegral
    (e : ℚ) (he : 0 ≤ e) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (J5 : Finset (Label5 m)) (rows5 : Finset (P1OriginalVariableFifthContinuation.FifthRow m)) :
    Tendsto (P1ActualVariableFifthGlobalSourceAssembly.selectedIntegral e chi m omega rows4 licensed4 J5 rows5)
      (𝓝[Ioi 0] (0 : ℝ)) (𝓝 (fullSelectedIntegral e chi m omega rows4 licensed4 J5 rows5)) := by
  exact tendsto_finsetSum (selectedFifthCells e chi m omega J5) (fun j hj =>
    tendsto_variableCellIntegral_fullCellIntegral e he chi m omega homega homegaRho J5 j hj rows4 licensed4 rows5)
end
end ImbalancedChen.P1ActualVariableFifthUntruncatedDomination
#print axioms ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.fullCellIntegral_nonneg_le_coarse
#print axioms ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.tendsto_variableCellIntegral_fullCellIntegral
#print axioms ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.tendsto_selectedCellIntegral_fullSelectedIntegral
```

## Actual output
```text
REPLAY=/workspace/g3-s1-actual-integral-limit-20261210.KqSLpD/ActualIntegralLimit.lean
2fc0f1bb722863e0d5da7d7eb396b586ab666e4723cf96c95dc1fc5c247c3c83  /workspace/g3-s1-actual-integral-limit-20261210.KqSLpD/ActualIntegralLimit.lean
6541 /workspace/g3-s1-actual-integral-limit-20261210.KqSLpD/ActualIntegralLimit.lean
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.integrableOn_actualKernel_fullCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
9d0289cec662805c218020abd45a3eccd78f8e7fced52c35fc632c33b6414536  /workspace/g3-s1-actual-integral-limit-20261210.KqSLpD/FullKernel.olean
FULL_OBJECT_PASS
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.fullCellIntegral_nonneg_le_coarse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.tendsto_variableCellIntegral_fullCellIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.tendsto_selectedCellIntegral_fullSelectedIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
26ceabcd7b1193215adb14c70d771012e26d2963d3983a17f5b2887c76ed8e41  /workspace/g3-s1-actual-integral-limit-20261210.KqSLpD/ActualIntegralLimit.olean
INTEGRAL_LIMIT_PASS

```

## Terminal delta
fullCellIntegral_nonneg_le_coarse, tendsto_variableCellIntegral_fullCellIntegral, tendsto_selectedCellIntegral_fullSelectedIntegral locally replayed using actual full-kernel integrability; actual integral of finite selected sum converges to actual fullSelectedIntegral. No local/full integrability premise added. Actual arithmetic consumer P1ActualVariableFifthGlobalPositiveLimit.tendsto_normalizedSaving_sub_smallRemainder requires true positive-charge limit and source split, not original coarse arithmetic mean. Next inspect actual G3 root DAG and genuine variable-old small remainder suppliers; determine already available exact providers and verify actual missing source premises. Do not duplicate coarse tail estimates or infer their transfer without proof. No new finite coverage or F/S1 closure.
