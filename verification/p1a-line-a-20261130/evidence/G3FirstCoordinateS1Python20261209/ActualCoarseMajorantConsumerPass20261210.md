# G3 S1 actual coarse majorant consumer replay — 2026-12-10

Status: ISOLATED_ACTUAL_CONSUMER_REPLAY_PASS. No original module/root/F/S1 acceptance. G3 remains OPEN for actual variable-old domination, local integrability, cutoff exhaustion and actual consumer closure. Full imported-object/source provenance and independent kernel verification remain open.

Base f0169767fa4b1a0816084c4fbc25c075e867bc64. Actual source blobs domination 2010d63a0e7b271cf58523de390887df62f7b549, selectedSeed ad3350c523c7de19c9218053d72867cec0c610d0, ceiling c3eb0a9d5a1259c859bb9c781d759211f0ffa642. Exact original theorem bodies; only unused opens and actualKernel abbreviation omitted for minimal coarse consumer. No new mathematical assumption, no substitute supplier. The following replay is reconstructed from the exact extraction used to submit task 9dbd0002bc134331aa4a85a056471b97; recorded compiler source SHA256 60cae03a338d638480f2816a7a6011dd76683fb1c94da8f7b5911b6331c08877.

Task 9dbd0002bc134331aa4a85a056471b97 exit 0, elapsed 51.292s for combined tail object compile, import check and consumer replay. 2 CPUs, 6144 MiB, 150s timeout. Existing ZeroCutoff.olean SHA256 b50d2ff6a199bf197062e3979829c69fb5ae8d0f32e5342215ccf09aa6852f47; FullIntegralTail.lean SHA256 d0926365db576e88d43a46d3c9d5fc4944d4ffbb5a359b36680891de2792d619. New object /workspace/g3-s1-majorant-consumer-20261210.UOoqf0/FullIntegralTail.olean SHA256 d7b8e1d66b4c23955546627eca0a89be769c514f4b5ad74298bccea274d7d426. Independent import check of integrableOn_kernel_fullCell passes, six original consumer axiom reports clean, fourteen combined reports all only propext, Classical.choice, Quot.sound. No C/G19 mutation. Binary release upload is not supported by available connector; object exists in compile workspace, GitHub evidence is text only.

## Consumer replay
```lean
import FullIntegralTail
namespace ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit
noncomputable section
abbrev Label5 (m : ℕ) := P1OriginalCoarseFifthContinuation.Label5 m
def selectedSeed (e : ℚ) (m : ℕ) (j : Label5 m) : ℝ :=
  HistoricalThirdCoarse.levelExponent (e : ℝ)
    (HistoricalThirdCoarse.box m (HistoricalThirdCoarse.P1OriginalCoarseFifth.thirdOwner j))


end
end ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit
namespace ImbalancedChen.P1ActualCoarseLevelCeiling
noncomputable section
open scoped Classical
open HistoricalThirdCoarse VariableEnvelope
theorem selected_levelExponent_lt_initial (e chi : ℝ) (he : 0 ≤ e)
    (m : ℕ) (j : Cell m) (hj : j ∈ cells e chi m) :
    levelExponent e (box m j) < initial e := by
  have hc := (mem_cells e chi m j).mp hj
  exact levelExponent_lt_initial e (box m j) he hc.1 hc.2.1


end
end ImbalancedChen.P1ActualCoarseLevelCeiling
namespace ImbalancedChen.P1ActualVariableFifthUntruncatedDomination
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical BigOperators
open HistoricalThirdCoarse VariableEnvelope
open P1OriginalCoarseFifthContinuation
open P1OriginalFifthIntegral

abbrev Point5 := Fin 5 → ℝ
abbrev Label5 (m : ℕ) := Fin 5 → Fin (m + 1)

/-- The fourth table is EXACTLY the raw selected third-cell exponent. -/
def coarseCap4 (e : ℚ) (m : ℕ) : P1OriginalCoarseContinuation.FourthCell m → ℚ :=
  P1OriginalCoarseContinuation.thirdCellExponent e m

def coarseCap5 (e : ℚ) {m : ℕ} (_j : Label5 m) : ℚ := (299 / 500 : ℚ) - 2 * e

def coarseSeed (e : ℚ) (m : ℕ) (j : Label5 m) : ℚ :=
  P1OriginalCoarseContinuation.thirdCellExponent e m
    (historicalPrefixProject (by omega : 4 ≤ 5) j)

theorem coarse_old5_eq_seed (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (j : Label5 m) :
    old5 e chi m omega Finset.univ (coarseCap4 e m) j = coarseSeed e m j := by
  simp [old5, coarseCap4, coarseSeed]

theorem coarseSeed_cast (e : ℚ) (m : ℕ) (j : Label5 m) :
    (coarseSeed e m j : ℝ) = P1ActualVariableFourthFifthCellTestLimit.selectedSeed e m j := by
  simp only [coarseSeed, P1OriginalCoarseContinuation.cast_thirdCellExponent,
    historicalPrefixProject_comp, P1ActualVariableFourthFifthCellTestLimit.selectedSeed,
    HistoricalThirdCoarse.P1OriginalCoarseFifth.thirdOwner]

theorem coarseCap5_cast (e : ℚ) {m : ℕ} (j : Label5 m) :
    (coarseCap5 e j : ℝ) = initial (e : ℝ) := by
  simp [coarseCap5, initial, extendedDistributionCap]

/-- h34 is reflexivity on every actual selected fourth owner, not a
requested comparison with the variable fourth producer. -/
theorem coarse_h34 (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) :
    P1OriginalCoarseContinuation.h34Check e chi m omega Finset.univ (coarseCap4 e m) = true := by
  simp [P1OriginalCoarseContinuation.h34Check, coarseCap4, decide_eq_true_eq]

/-- h45 follows from the actual selected original Gamma bound. No cap
check or pointwise majorant is assumed as a supplier. -/
theorem coarse_h45 (e : ℚ) (he : 0 ≤ e) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) :
    h45Check e chi m omega Finset.univ (coarseCap4 e m) J5 (coarseCap5 e) = true := by
  simp only [h45Check, decide_eq_true_eq]
  intro j hj
  rw [coarse_old5_eq_seed]
  apply (Rat.cast_le (K := ℝ)).mp
  rw [coarseSeed_cast, coarseCap5_cast]
  have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hs := ((mem_selectedFifthCells e chi m omega J5 j).mp hj).2.1
  exact (P1ActualCoarseLevelCeiling.selected_levelExponent_lt_initial
    (e : ℝ) chi heR m _ hs).le

def coarseMajorant (e : ℚ) (m : ℕ) (j : Label5 m) (t : Point5) : ℝ :=
  cellKernel (coarseSeed e m j : ℝ) (initial (e : ℝ)) t

/-- A genuine integrable continuous majorant from the constructed tables.
Only this integrability theorem is consumed; its arithmetic equalities are
not used to identify an actual variable-old source. -/
theorem integrableOn_coarseMajorant (e : ℚ) (he : 0 ≤ e) (chi : ℝ) (m : ℕ)
    (omega : ℝ) (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ selectedFifthCells e chi m omega J5) :
    IntegrableOn (coarseMajorant e m j)
      (P1OriginalFifthUntruncatedIntegral.fullCell e chi m omega j) := by
  have h := P1OriginalFifthUntruncatedIntegral.integrableOn_kernel_fullCell
    e chi m omega homega homegaRho Finset.univ (coarseCap4 e m) J5 (coarseCap5 e)
    (coarse_h34 e chi m omega) (coarse_h45 e he chi m omega J5) j hj
  rw [coarse_old5_eq_seed, coarseCap5_cast] at h
  exact h


end
end ImbalancedChen.P1ActualVariableFifthUntruncatedDomination
#print axioms ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.coarse_old5_eq_seed
#print axioms ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.coarseSeed_cast
#print axioms ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.coarseCap5_cast
#print axioms ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.coarse_h34
#print axioms ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.coarse_h45
#print axioms ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.integrableOn_coarseMajorant
```

## Actual output
```text
CONSUMER=/workspace/g3-s1-majorant-consumer-20261210.UOoqf0/CoarseMajorant.lean
60cae03a338d638480f2816a7a6011dd76683fb1c94da8f7b5911b6331c08877  /workspace/g3-s1-majorant-consumer-20261210.UOoqf0/CoarseMajorant.lean
TAIL_OBJECT_START
/workspace/g3-s1-reusable-prefix-20261210.QkniD0/FullIntegralTail.lean:16:65: warning: This simp argument is unused:
  and_assoc

Hint: Omit it from the simp argument list.
  [apply] simp [jointRegion, currentExponent, inactiveRegion, hr, hlt]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/workspace/g3-s1-reusable-prefix-20261210.QkniD0/FullIntegralTail.lean:34:33: warning: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead
/workspace/g3-s1-reusable-prefix-20261210.QkniD0/FullIntegralTail.lean:48:34: warning: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead
/workspace/g3-s1-reusable-prefix-20261210.QkniD0/FullIntegralTail.lean:49:31: warning: `Set.setOf_false` has been deprecated: Use `Set.ofPred_false` instead
/workspace/g3-s1-reusable-prefix-20261210.QkniD0/FullIntegralTail.lean:177:29: warning: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.truncatedCell_aecover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.kernel_nonneg_on_fullCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.cellIntegral_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.integrableOn_kernel_fullCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.tendsto_cellIntegral_fullCellIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.tendsto_selectedIntegral_fullSelectedIntegral_sequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.tendsto_selectedIntegral_fullSelectedIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
d7b8e1d66b4c23955546627eca0a89be769c514f4b5ad74298bccea274d7d426  /workspace/g3-s1-majorant-consumer-20261210.UOoqf0/FullIntegralTail.olean
TAIL_OBJECT_PASS
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.integrableOn_kernel_fullCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
CONSUMER_START
/workspace/g3-s1-majorant-consumer-20261210.UOoqf0/CoarseMajorant.lean:64:59: warning: This simp argument is unused:
  decide_eq_true_eq

Hint: Omit it from the simp argument list.
  [apply] simp [P1OriginalCoarseContinuation.h34Check, coarseCap4]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.coarse_old5_eq_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.coarseSeed_cast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.coarseCap5_cast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.coarse_h34' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.coarse_h45' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.integrableOn_coarseMajorant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
CONSUMER_PASS
```

## Next exact node
actualNext5_le_initial_on_owner (original source lines 101–123), then actualKernel_domination (125–154). Restore actual profiles and producer dictionary suppliers, do not assume desired pointwise bound. Original coarse majorant is only a continuous dominating kernel; no coarse-to-corrected arithmetic mean equality follows. Prefer one-time compilation of coarse consumer object, reuse two prior objects, no long replay. No new F/S1 formula or numerical coverage.
