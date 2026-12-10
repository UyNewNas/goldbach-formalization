# G3 S1 exact finite cell carrier — source extraction and reuse gate, 2026-12-10

Base d872e8693be130a16ac1b5674214e553b6fa44ae. SOURCE_ONLY / NOT_ACCEPTED. Existing actual weighted residual and gated test limit passes retained. No new Lean theorem accepted. Inventory cc9c4b33ebd54254a4873d0c05d6076a terminal exit 0 identified positive_candidates_weighted_sum in accepted ZeroCutoff, but did not find literalTupleCharge or selected-owner identity in archived replay sources or original module objects in the two checked shared roots. This is a limited search, not proof of absence throughout workspace.

```text
/workspace/g3-s1-replay-handoff-20261210.E7XqmV/src/ActualDomination.lean:128:namespace ImbalancedChen.P1ActualVariableFifthProfiles
/workspace/g3-s1-replay-handoff-20261210.E7XqmV/src/ZeroCutoff.lean:3555:theorem positive_candidates_weighted_sum
ORIGINAL_OBJECTS
CELL_CHARGE_INVENTORY_PASS

```

Exact source dependency checkpoints: P1OriginalVariableFifthContinuation blob 317508aad4940b15e1bb65a1a723021407f25e44; P1CorrectedFifthCausalTupleDictionary blob 1bbd01ad874e9d2bfeab2ced9669ebdab18972ad; P1ActualVariableFifthProfiles blob d6b1ad41c3bbecb951f918f070c8c974031d42f1. Inspect lower dictionary provider names before adding missing declarations; do not redefine existing names. Read-only expanded inventory ddadda078be74a35bfadaeaed966f017, state succeeded, exit 0 at observation.
```text
/workspace/g3-s1-replay-handoff-20261210.E7XqmV/src/ZeroCutoff.lean:2188:def level5 (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
/workspace/g3-s1-replay-handoff-20261210.E7XqmV/src/ZeroCutoff.lean:2248:def tupleHistory (p : Fin 5 → ℕ) : List ℕ := (List.ofFn p).reverse
/workspace/g3-s1-replay-handoff-20261210.E7XqmV/src/ZeroCutoff.lean:2250:theorem primeHistoryTuple_tupleHistory (p : Fin 5 → ℕ) :
/workspace/g3-s1-replay-handoff-20261210.E7XqmV/src/ZeroCutoff.lean:2256:theorem tupleHistory_log (N : ℕ) (p : Fin 5 → ℕ) :
/workspace/g3-s1-replay-handoff-20261210.E7XqmV/src/ZeroCutoff.lean:2429:theorem actualPrimeTupleOwnCubeMinus_primeHistoryTuple
DICTIONARY_INVENTORY_PASS

```

Minimal proof order: original eligible_iff_ownerEligible and old4_exponent_on_fifth_cell independently when their exact providers exist; exponent5_on_selected_owner consumes both; literalTupleCharge definition and literalTupleCharge_on_selected_owner; positiveCellCharge definition and positiveCellCharge_eq_residualSums using accepted WeightedResidualError and positive_candidates_weighted_sum. No actualSaving global identity or outside-owner lemma needed for this local cell until later real consumer requires them. Extracted original fragments below are not a compilable standalone module; namespace/open and necessary exact missing suppliers remain to be checked. No new hypotheses or mathematical scope.

```lean
theorem eligible_iff_ownerEligible (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (t : Point5) (ht : t ∈ logPrimeMeshCell 0 (19 / 96) m j) (r : FifthRow m) :
    eligible e chi m omega J5 r t ↔ ownerEligible e m j r := by
  constructor
  · intro hr
    exact ⟨logPrimeMeshCell_unique (by norm_num : (0 : ℝ) ≤ 19 / 96) hr.2.2 ht,
      hr.2.1⟩
  · rintro ⟨hcell, hgate⟩
    exact ⟨hcell.symm ▸ hj, hgate, hcell.symm ▸ ht⟩

theorem old4_exponent_on_fifth_cell
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (N : ℕ) (hN : 1 < N) (p : Fin 5 → ℕ) (hp : ∀ i, 0 < p i)
    (j : Label5 m) (ht : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j) :
    exponent4 (e : ℝ) chi m omega (N : ℝ) rows4 (producerEligible licensed4)
        (fun r => r.bufferedCandidate (e : ℝ)) (rosserAncestor 4 (tupleHistory p)) =
      originalVariableFourthProfile e chi omega m j rows4 licensed4 (actualPrimeTupleLog N p) := by
  have hancestor : rosserAncestor 3 (tupleHistory p) =
      HistoricalThirdCoarse.P1OriginalCoarseFifth.thirdHistory p := by
    simp [tupleHistory, List.ofFn_succ, rosserAncestor,
      HistoricalThirdCoarse.P1OriginalCoarseFifth.thirdHistory]
  have hraw := HistoricalThirdCoarse.P1OriginalCoarseFifth.rawLevel_on_fifth_cell
    (e : ℝ) chi m omega N hN p hp j ht
  rw [P1CoarseFirstCubeFallbackMargin.rawLevel_eq_rpow_effectiveExponent] at hraw
  have hpow : (N : ℝ) ^ seedExponent (e : ℝ) chi m omega (N : ℝ) (tupleHistory p) =
      (N : ℝ) ^ HistoricalThirdCoarse.P1OriginalCoarseFifth.currentExponent
        (e : ℝ) chi m omega j (actualPrimeTupleLog N p) := by
    simpa only [seedExponent, hancestor] using hraw
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hseed := le_antisymm ((Real.rpow_le_rpow_left_iff hNr).mp hpow.le)
    ((Real.rpow_le_rpow_left_iff hNr).mp hpow.ge)
  have hlen : (tupleHistory p).length = 5 := by simp [tupleHistory]
  have hlen4 : (rosserAncestor 4 (tupleHistory p)).length = 4 := by
    rw [rosserAncestor_length, hlen]
    norm_num
  have hcoords := primeHistoryLogCoordinates_eq_historicalPrefixProject
    (N : ℝ) (by omega : 4 ≤ 5) hlen
  rw [tupleHistory_log] at hcoords
  rw [exponent4, if_pos hlen4, seedExponent_ancestor_four, hseed, hcoords]
  rfl

theorem exponent5_on_selected_owner
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (J5 : Finset (Label5 m)) (rows5 : Finset (FifthRow m))
    (N : ℕ) (hN : 1 < N) (p : Fin 5 → ℕ) (hp : ∀ i, 0 < p i)
    (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (ht : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j) :
    exponent5 e chi m omega (N : ℝ) rows4 licensed4 J5 rows5 (tupleHistory p) =
      actualNext5 e chi m omega j rows4 licensed4 rows5 (actualPrimeTupleLog N p) := by
  have hpred : (fun r => eligible e chi m omega J5 r (actualPrimeTupleLog N p)) =
      ownerEligible e m j := by
    funext r
    exact propext (eligible_iff_ownerEligible e chi m omega J5 j hj _ ht r)
  unfold exponent5 inherited4
  rw [if_pos (show (tupleHistory p).length = 5 by simp [tupleHistory]), tupleHistory_log,
    old4_exponent_on_fifth_cell e chi m omega rows4 licensed4 N hN p hp j ht, hpred]
  rfl

def literalTupleCharge (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (J5 : Finset (Label5 m)) (rows5 : Finset (FifthRow m))
    (N cap : ℕ) (p : Fin 5 → ℕ) : ℝ :=
  literalTupleDifference (originalQ4 e chi m omega N rows4 licensed4)
    (level5 e chi m omega (N : ℝ) rows4 licensed4 J5 rows5) N cap p

theorem literalTupleCharge_on_selected_owner
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (J5 : Finset (Label5 m)) (rows5 : Finset (FifthRow m))
    (N cap : ℕ) (hN : 1 < N) (p : Fin 5 → ℕ) (hp : ∀ i, 0 < p i)
    (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (ht : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j) :
    literalTupleCharge e chi m omega rows4 licensed4 J5 rows5 N cap p =
      actualPrimeTupleOwnCubeMinus N cap
        (actualNext5 e chi m omega j rows4 licensed4 rows5 (actualPrimeTupleLog N p)) p -
      actualPrimeTupleOwnCubeMinus N cap
        (originalVariableFourthProfile e chi omega m j rows4 licensed4 (actualPrimeTupleLog N p)) p := by
  have hlen : (tupleHistory p).length = 5 := by simp [tupleHistory]
  have hnew := actualPrimeTupleOwnCubeMinus_primeHistoryTuple N cap
    (actualNext5 e chi m omega j rows4 licensed4 rows5 (actualPrimeTupleLog N p)) (k := 4) hlen
  have hold := actualPrimeTupleOwnCubeMinus_primeHistoryTuple N cap
    (originalVariableFourthProfile e chi omega m j rows4 licensed4 (actualPrimeTupleLog N p)) (k := 4) hlen
  rw [primeHistoryTuple_tupleHistory] at hnew hold
  have hnewLevel : level5 e chi m omega (N : ℝ) rows4 licensed4 J5 rows5 (tupleHistory p) =
      (N : ℝ) ^ actualNext5 e chi m omega j rows4 licensed4 rows5 (actualPrimeTupleLog N p) :=
    congrArg (fun x : ℝ => (N : ℝ) ^ x)
      (exponent5_on_selected_owner e chi m omega rows4 licensed4 J5 rows5 N hN p hp j hj ht)
  have holdLevel : originalQ4 e chi m omega N rows4 licensed4 (rosserAncestor 4 (tupleHistory p)) =
      (N : ℝ) ^ originalVariableFourthProfile e chi omega m j rows4 licensed4 (actualPrimeTupleLog N p) :=
    congrArg (fun x : ℝ => (N : ℝ) ^ x)
      (old4_exponent_on_fifth_cell e chi m omega rows4 licensed4 N hN p hp j ht)
  rw [hnew, hold]
  simp only [literalTupleCharge, literalTupleDifference, actualOwnCubeGatedMinusDensity,
    hnewLevel, holdLevel]
  ring

def positiveCellCharge (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (J5 : Finset (Label5 m)) (rows5 : Finset (FifthRow m)) (a : ℝ)
    (N cap : ℕ) (j : Label5 m) : ℝ :=
  ∑ p ∈ (firstExitFrontierTuples 4 (HistoricalThirdCoarse.policy (e : ℝ) chi m omega (N : ℝ))
      (roughPrimeUniverse N cap 0 ((N : ℝ) ^ (19 / 96 : ℝ)))).filter
      (fun p => ∀ i, a ≤ actualPrimeTupleLog N p i),
    (∏ i, 1 / ((p i : ℝ) - 1)) * (if actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 (19 / 96) m j
      then literalTupleCharge e chi m omega rows4 licensed4 J5 rows5 N cap p else 0)

theorem positiveCellCharge_eq_residualSums
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (J5 : Finset (Label5 m)) (rows5 : Finset (FifthRow m))
    (N cap : ℕ) (hN : 1 < N)
    (hcap : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5) :
    positiveCellCharge e chi m omega rows4 licensed4 J5 rows5 a N cap j =
      P1VariableOwnCubeResidualUniformity.actualPrimeBoxVariableOwnCubeMinusSum
        4 N cap a (19 / 96) (actualNext5 e chi m omega j rows4 licensed4 rows5)
        (P1OriginalFifthLimit.sourceRegion e chi m omega j) -
      P1VariableOwnCubeResidualUniformity.actualPrimeBoxVariableOwnCubeMinusSum
        4 N cap a (19 / 96) (originalVariableFourthProfile e chi omega m j rows4 licensed4)
        (P1OriginalFifthLimit.sourceRegion e chi m omega j) := by
  unfold positiveCellCharge
  rw [P1OriginalFifthLimit.positive_candidates_weighted_sum e chi m omega a N cap hN hcap j]
  unfold P1VariableOwnCubeResidualUniformity.actualPrimeBoxVariableOwnCubeMinusSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases ht : actualPrimeTupleLog N p ∈ P1OriginalFifthLimit.sourceRegion e chi m omega j
  · simp only [if_pos ht]
    rw [literalTupleCharge_on_selected_owner e chi m omega rows4 licensed4 J5 rows5
      N cap hN p (fun i => (mem_actualPrimeBoxTuples_iff.mp hp i).1.pos) j hj ht.1]
    ring
  · simp only [if_neg ht, mul_zero, sub_self]

```

Resume existing inventory first. No new Lean task submitted this round; no S1/F closure, no original module build or independent kernel acceptance. C/G19 read-only, unchanged.
