# G3 S1 actual local atom and full variable kernel integrability — 2026-12-10

Status: ISOLATED_ACTUAL_CONSUMER_REPLAY_PASS. Original full actual kernel integrability now re-elaborated with original local supplier; no hlocal premise remains. No original module/root/F/S1 acceptance. G3 still OPEN for actual integral convergence and arithmetic consumer; full provenance and independent kernel verification remain open.

Base 7a158ef089e6c5e6f23e0a7c3bc8235e6a8bbdf1. Direct extraction of 51 original declarations from current sources: P1OriginalVariableFourthContinuation fde349120fa6a7a8e7a4ca6150bdbd5fdc85beaa; P1OriginalVariableFourthProfileRegularity a6441cb8905691cf248bf1172b5def16d36e7bc5; P1OriginalVariableFourthCellTestLimit 129da319dbf95307db071e9483ef900c69d2a45b; P1OriginalVariableFourthEligibilityPartition bf0be9083172c7dd8ec42125dc25369b16cae6de; P1LiteralVariableFifthCompactSupplier a303ad4a525dc13c4d9cab5aee9335a77c43d424; P1ActualVariableFourthFifthCellTestLimit ad3350c523c7de19c9218053d72867cec0c610d0; P1ActualVariableFifthPositiveCellLimit 86dcbf853c80fd412ce17312d01cd6fe82a2d37a. Exact original declarations, unused imports/opens omitted, no replacement of actual eligibility or profile. Full consumer source blob 2010d63a0e7b271cf58523de390887df62f7b549. LocalAtom.lean SHA256 ed5a3dcbfe3b9830bd970c46065034cd52a26fdc6cdae855c947969510b9ed86, 30747 bytes, /workspace/g3-s1-local-atom-replay-20261210.ij280M/LocalAtom.lean. Captured exact source by task 5e213524b5a844b49ff4ce501d7bebca. FullKernel.lean SHA256 12856a4082091c69183013aaa9baa4f33832438b559fb44c15609076a2750d96, /workspace/g3-s1-actual-full-kernel-20261210.rWBIKv/FullKernel.lean. Reused actual domination object and bridge; generated LocalAtom.olean SHA256 993d839aaab7b8c6cfa85b019b405e738290b27f2d255762462f116c72ed0631 and ActualIntegralBridge.olean SHA256 a6ff9f219267da44ff87812aa6488c3effbb15736cc5cf8c672e6490e767dcdd in same full-kernel scratch directory. Both consumed by successful full-kernel check. 11 printed axiom reports over both runs, only propext, Classical.choice, Quot.sound (includes repeated reports). 2 CPU, 6144 MiB per compile, 120s timeout. No changes to G19/C, no new mathematics, no binary Release upload via current connector.

## Local exact replay
```lean
import ActualDomination
import ImbalancedChen.VariableEnvelopeRegularity
import Mathlib.Tactic.FunProp

namespace ImbalancedChen.P1OriginalVariableFourthContinuation
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open VariableEnvelope
def candidateExponent (loss : ℝ) (I : Finset (Fin 4)) (t : Fin 4 → ℝ) : ℝ :=
  v (∑ i ∈ I, t i) - loss

end
end ImbalancedChen.P1OriginalVariableFourthContinuation

namespace ImbalancedChen.P1OriginalVariableFourthProfileRegularity
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open VariableEnvelope P1OriginalVariableFourthContinuation P2OriginalFourthCapProducerInterface
theorem continuous_candidateExponent (loss : ℝ) (I : Finset (Fin 4)) :
    Continuous (candidateExponent loss I) := by
  have hsum : Continuous (fun t : Point => ∑ i ∈ I, t i) := by
    apply continuous_finset_sum
    intro i _hi
    exact continuous_apply i
  change Continuous (fun t : Point => v (∑ i ∈ I, t i) - loss)
  exact (continuous_v.comp hsum).sub continuous_const

def fixedMax {ι : Type*} (seed : ℝ) (rows : Finset ι)
    (profile : ι → Point → ℝ) (t : Point) : ℝ :=
  (insert seed (rows.image (fun r => profile r t))).max'
    (by exact ⟨seed, Finset.mem_insert_self _ _⟩)

private theorem fixedMax_insert {ι : Type*} (seed : ℝ) (rows : Finset ι)
    (profile : ι → Point → ℝ) (r : ι) (t : Point) :
    fixedMax seed (insert r rows) profile t =
      max (profile r t) (fixedMax seed rows profile t) := by
  classical
  simpa only [fixedMax, Finset.image_insert, Finset.insert_comm] using
    (Finset.max'_insert (profile r t) (insert seed (rows.image (fun s => profile s t)))
      (by exact ⟨seed, Finset.mem_insert_self _ _⟩))

theorem continuous_fixedMax {ι : Type*} (seed : ℝ) (rows : Finset ι)
    (profile : ι → Point → ℝ) :
    (∀ r ∈ rows, Continuous (profile r)) → Continuous (fixedMax seed rows profile) := by
  classical
  induction rows using Finset.induction_on with
  | empty =>
      intro _
      have heq : fixedMax seed (∅ : Finset ι) profile = fun _ : Point => seed := by
        funext t
        simp [fixedMax]
      rw [heq]
      exact continuous_const
  | @insert r rows _hr ih =>
      intro hrow
      have hr : Continuous (profile r) := hrow r (Finset.mem_insert_self _ _)
      have hs : Continuous (fixedMax seed rows profile) :=
        ih (fun s hs => hrow s (Finset.mem_insert_of_mem hs))
      have heq : fixedMax seed (insert r rows) profile =
          fun t => max (profile r t) (fixedMax seed rows profile t) := by
        funext t
        exact fixedMax_insert seed rows profile r t
      rw [heq]
      exact hr.sup hs

theorem profile4_eq_fixed_on_cell {ι : Type*} (seed : ℝ) (rows : Finset ι)
    (eligible : ι → Point → Prop) (profile : ι → Point → ℝ)
    (C : Set Point) (E : Finset ι)
    (hfixed : ∀ r ∈ rows, ∀ t ∈ C, eligible r t ↔ r ∈ E)
    {t : Point} (ht : t ∈ C) :
    profile4 seed rows eligible profile t =
      fixedMax seed (rows.filter (fun r => r ∈ E)) profile t := by
  classical
  have hfilter : rows.filter (fun r => eligible r t) =
      rows.filter (fun r => r ∈ E) := by
    ext r
    by_cases hr : r ∈ rows
    · simpa only [Finset.mem_filter, hr, true_and] using hfixed r hr t ht
    · simp [Finset.mem_filter, hr]
  simp only [profile4, finiteMax, finiteValues, fixedMax, hfilter]

theorem continuous_bufferedCandidate (r : ProducerRow) (e : ℝ) :
    Continuous (r.bufferedCandidate e) := by
  have h : Continuous (candidateExponent (2 * e) r.selected) :=
    continuous_candidateExponent (2 * e) r.selected
  have heq : r.bufferedCandidate e = candidateExponent (2 * e) r.selected := by
    funext t
    exact r.bufferedCandidate_eq e t
  rw [heq]
  exact h

end
end ImbalancedChen.P1OriginalVariableFourthProfileRegularity

namespace ImbalancedChen.P1OriginalVariableFourthCellTestLimit
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open P1OriginalVariableFourthContinuation P1OriginalVariableFourthProfileRegularity P2OriginalFourthCapProducerInterface
def fixedCellExponent (e : ℝ) (rows : Finset ProducerRow)
    (E : Finset ProducerRow) (seed : ℝ) (t : Point) : ℝ :=
  fixedMax seed (rows.filter (fun r => r ∈ E))
    (fun r => r.bufferedCandidate e) t

theorem continuous_fixedCellExponent (e : ℝ) (rows : Finset ProducerRow)
    (E : Finset ProducerRow) (seed : ℝ) :
    Continuous (fixedCellExponent e rows E seed) := by
  exact continuous_fixedMax seed _ _ (fun r _ =>
    continuous_bufferedCandidate r e)

theorem producerProfile4_eq_fixedCellExponent_on_source
    (e : ℝ) (rows : Finset ProducerRow)
    (licensed : ProducerRow → Prop) (E : Finset ProducerRow) (seed : ℝ)
    (C : Set Point)
    (hfixed : ∀ r ∈ rows, ∀ t ∈ C,
      producerEligible licensed r t ↔ r ∈ E)
    {t : Point} (ht : t ∈ C) :
    producerProfile4 e rows licensed seed t =
      fixedCellExponent e rows E seed t := by
  exact profile4_eq_fixed_on_cell seed rows (producerEligible licensed)
    (fun r => r.bufferedCandidate e) C E hfixed ht

end
end ImbalancedChen.P1OriginalVariableFourthCellTestLimit

namespace ImbalancedChen.P1OriginalVariableFourthEligibilityPartition
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthContinuation P1OriginalVariableFourthCellTestLimit
abbrev WallKey (rows : Finset ProducerRow) := {r // r ∈ rows} × (Fin 4 × Bool)

abbrev Pattern (rows : Finset ProducerRow) := WallKey rows → Bool

def wallForm {rows : Finset ProducerRow} (k : WallKey rows) : Point →L[ℝ] ℝ :=
  if k.2.2 then ContinuousLinearMap.proj k.2.1 else -ContinuousLinearMap.proj k.2.1

def wallBound {rows : Finset ProducerRow} (k : WallKey rows) : ℝ :=
  if k.2.2 then (k.1.val.upper k.2.1 : ℝ) else -(k.1.val.lower k.2.1 : ℝ)

def wallAtom (rows : Finset ProducerRow) (s : Pattern rows) : Set Point :=
  {t | ∀ k, if s k then wallForm k t ≤ wallBound k else wallBound k < wallForm k t}

def actualPattern (rows : Finset ProducerRow) (t : Point) : Pattern rows :=
  fun k => decide (wallForm k t ≤ wallBound k)

theorem mem_actual_wallAtom (rows : Finset ProducerRow) (t : Point) :
    t ∈ wallAtom rows (actualPattern rows t) := by
  intro k
  by_cases h : wallForm k t ≤ wallBound k
  · simp [actualPattern, h]
  · simp [actualPattern, h, lt_of_not_ge h]

theorem wallAtom_compare_iff {rows : Finset ProducerRow} {s : Pattern rows}
    {t : Point} (ht : t ∈ wallAtom rows s) (k : WallKey rows) :
    wallForm k t ≤ wallBound k ↔ s k = true := by
  have hk := ht k
  cases h : s k
  · simp only [h, Bool.false_eq_true, if_false] at hk
    simp only [Bool.false_eq_true, iff_false]
    exact not_le.mpr hk
  · simp only [h, if_true] at hk
    simpa [h] using hk

theorem wallAtom_unique {rows : Finset ProducerRow} {s u : Pattern rows}
    {t : Point} (hs : t ∈ wallAtom rows s) (hu : t ∈ wallAtom rows u) : s = u := by
  funext k
  have hk : (s k = true ↔ u k = true) :=
    (wallAtom_compare_iff hs k).symm.trans (wallAtom_compare_iff hu k)
  cases hsk : s k <;> cases huk : u k <;> simp_all

theorem measurableSet_wallAtom (rows : Finset ProducerRow) (s : Pattern rows) :
    MeasurableSet (wallAtom rows s) := by
  simp only [wallAtom, ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  cases h : s k
  · simpa only [h, Bool.false_eq_true, if_false] using
      (isOpen_lt (continuous_const : Continuous (fun _ : Point => wallBound k))
        (wallForm k).continuous).measurableSet
  · simpa only [h, if_true] using
      (isClosed_le (wallForm k).continuous
        (continuous_const : Continuous (fun _ : Point => wallBound k))).measurableSet

def eligibleRows (rows : Finset ProducerRow) (licensed : ProducerRow → Prop)
    (s : Pattern rows) : Finset ProducerRow :=
  rows.filter (fun r => licensed r ∧ ∀ (hr : r ∈ rows) (i : Fin 4),
    s (⟨r, hr⟩, (i, false)) = true ∧ s (⟨r, hr⟩, (i, true)) = true)

theorem row_box_iff_signs {rows : Finset ProducerRow} {s : Pattern rows}
    {t : Point} (ht : t ∈ wallAtom rows s) (r : ProducerRow) (hr : r ∈ rows) :
    t ∈ r.box ↔ ∀ i : Fin 4,
      s (⟨r, hr⟩, (i, false)) = true ∧ s (⟨r, hr⟩, (i, true)) = true := by
  have hlo (i : Fin 4) := wallAtom_compare_iff ht (⟨r, hr⟩, (i, false))
  have hhi (i : Fin 4) := wallAtom_compare_iff ht (⟨r, hr⟩, (i, true))
  simp only [wallForm, wallBound, Bool.false_eq_true, if_false, if_true,
    neg_apply, ContinuousLinearMap.proj_apply, neg_le_neg_iff] at hlo hhi
  constructor
  · intro h i
    exact ⟨(hlo i).mp (h.1 i), (hhi i).mp (h.2 i)⟩
  · intro h
    exact ⟨fun i => (hlo i).mpr (h i).1, fun i => (hhi i).mpr (h i).2⟩

theorem eligibility_fixed_on_atom (rows : Finset ProducerRow) (licensed : ProducerRow → Prop)
    (s : Pattern rows) :
    ∀ r ∈ rows, ∀ t ∈ wallAtom rows s,
      producerEligible licensed r t ↔ r ∈ eligibleRows rows licensed s := by
  intro r hr t ht
  rw [eligibleRows, Finset.mem_filter]
  constructor
  · rintro ⟨hl, hb⟩
    exact ⟨hr, hl, fun hmem i => (row_box_iff_signs ht r hmem).mp hb i⟩
  · rintro ⟨_, hl, hb⟩
    exact ⟨hl, (row_box_iff_signs ht r hr).mpr (hb hr)⟩

theorem producerProfile_eq_fixed_on_atom (e seed : ℝ) (rows : Finset ProducerRow)
    (licensed : ProducerRow → Prop) (s : Pattern rows) {t : Point}
    (ht : t ∈ wallAtom rows s) :
    producerProfile4 e rows licensed seed t =
      fixedCellExponent e rows (eligibleRows rows licensed s) seed t := by
  exact producerProfile4_eq_fixedCellExponent_on_source e rows licensed _ seed _
    (eligibility_fixed_on_atom rows licensed s) ht

end
end ImbalancedChen.P1OriginalVariableFourthEligibilityPartition

namespace ImbalancedChen.P1LiteralVariableFifthCompactSupplier
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators

abbrev Point := Fin 5 → ℝ

def positiveCube (a b : ℝ) : Set Point := univ.pi (fun _ => Icc a b)

theorem continuousOn_movingOwnCubeProfile (a b : ℝ) (ha : 0 < a)
    (level : Point → ℝ) (hlevel : Continuous level) :
    ContinuousOn (fun t => primeOwnCubeGatedProfile (level t) t) (positiveCube a b) := by
  have ht : ∀ t ∈ positiveCube a b, 0 < t (Fin.last 4) :=
    fun t ht => ha.trans_le (ht _ (mem_univ _)).1
  have hlast : ContinuousOn (fun t : Point => t (Fin.last 4)) (positiveCube a b) :=
    (continuous_apply _).continuousOn
  have hsum : Continuous (fun t : Point => ∑ i, t i) := by fun_prop
  have harg : ContinuousOn (fun t => (level t - ∑ i, t i) / t (Fin.last 4))
      (positiveCube a b) :=
    (hlevel.continuousOn.sub hsum.continuousOn).div hlast (fun t ht' => (ht t ht').ne')
  have hfactor := continuous_actualExtendedThirdLowerFactor.comp_continuousOn harg
  have hc : ContinuousOn (fun t => 4 * actualExtendedThirdLowerFactor
      ((level t - ∑ i, t i) / t (Fin.last 4)) / t (Fin.last 4))
      (positiveCube a b) :=
    (continuousOn_const.mul hfactor).div hlast (fun t ht' => (ht t ht').ne')
  apply hc.congr
  intro t ht'
  change primeOwnCubeGatedProfile (level t) t =
    4 * actualExtendedThirdLowerFactor ((level t - ∑ i, t i) / t (Fin.last 4)) /
      t (Fin.last 4)
  rw [p1PrimeOwnCubeGatedProfile_eq_profile _ t (ht t ht'),
    p1PrimeTupleMinusProfile_eq_lowerFactor _ t (ht t ht')]

end
end ImbalancedChen.P1LiteralVariableFifthCompactSupplier

namespace ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthContinuation P1OriginalVariableFourthCellTestLimit P1OriginalVariableFourthEligibilityPartition P1CorrectedFifthDensityDictionary
def firstFour : Point5 →L[ℝ] Point :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (i.castLE (by decide : 4 ≤ 5)))

theorem firstFour_apply (t : Point5) :
    firstFour t = historicalPrefixProject (by decide : 4 ≤ 5) t := rfl

def liftedAtom (rows : Finset ProducerRow) (s : Pattern rows) : Set Point5 :=
  firstFour ⁻¹' wallAtom rows s

theorem measurableSet_liftedAtom (rows : Finset ProducerRow) (s : Pattern rows) :
    MeasurableSet (liftedAtom rows s) :=
  (measurableSet_wallAtom rows s).preimage firstFour.continuous.measurable

def fixedOld4 (e seed : ℝ) (rows : Finset ProducerRow)
    (licensed : ProducerRow → Prop) (s : Pattern rows) (t : Point5) : ℝ :=
  fixedCellExponent e rows (eligibleRows rows licensed s) seed (firstFour t)

theorem continuous_fixedOld4 (e seed : ℝ) (rows : Finset ProducerRow)
    (licensed : ProducerRow → Prop) (s : Pattern rows) :
    Continuous (fixedOld4 e seed rows licensed s) :=
  (continuous_fixedCellExponent e rows (eligibleRows rows licensed s) seed).comp firstFour.continuous

def fixedOldTest (e seed : ℝ) (rows : Finset ProducerRow)
    (licensed : ProducerRow → Prop) (s : Pattern rows) (t : Point5) : ℝ :=
  primeOwnCubeGatedProfile (fixedOld4 e seed rows licensed s t) t

theorem continuousOn_fixedOldTest (e seed a b : ℝ) (ha : 0 < a)
    (rows : Finset ProducerRow) (licensed : ProducerRow → Prop) (s : Pattern rows) :
    ContinuousOn (fixedOldTest e seed rows licensed s)
      (univ.pi (fun _ : Fin 5 => Icc a b)) :=
  P1LiteralVariableFifthCompactSupplier.continuousOn_movingOwnCubeProfile a b ha _
    (continuous_fixedOld4 e seed rows licensed s)

theorem original_seed_constant_on_selected_owner
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    {t : Point5} (ht : t ∈ logPrimeMeshCell 0 (19 / 96) m j) :
    omega ≤ t 2 ∧
      HistoricalThirdCoarse.P1OriginalCoarseFifth.currentExponent
          (e : ℝ) chi m omega j t =
        HistoricalThirdCoarse.levelExponent (e : ℝ)
          (HistoricalThirdCoarse.box m (HistoricalThirdCoarse.P1OriginalCoarseFifth.thirdOwner j)) := by
  exact ⟨P1OriginalHistoricalFifthOwnCubeAffineGates.selected_cell_rough
      e chi m omega J5 j hj ht,
    P1OriginalHistoricalFifthOwnCubeAffineGates.selected_currentExponent
      e chi m omega J5 j hj ht⟩

theorem actualOld4_eq_fixed_on_atom
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows : Finset ProducerRow) (licensed : ProducerRow → Prop) (s : Pattern rows)
    {t : Point5} (ht : t ∈ logPrimeMeshCell 0 (19 / 96) m j)
    (hatom : t ∈ liftedAtom rows s) :
    originalVariableFourthProfile e chi omega m j rows licensed t =
      fixedOld4 (e : ℝ) (selectedSeed e m j) rows licensed s t := by
  have hs := (original_seed_constant_on_selected_owner e chi m omega J5 j hj ht).2
  unfold originalVariableFourthProfile
  rw [hs]
  change producerProfile4 (e : ℝ) rows licensed (selectedSeed e m j) (firstFour t) = _
  exact producerProfile_eq_fixed_on_atom (e : ℝ) (selectedSeed e m j) rows licensed s hatom

theorem actual_source_test_eq_sum_atoms
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows : Finset ProducerRow) (licensed : ProducerRow → Prop) (t : Point5) :
    (P1OriginalFifthLimit.sourceRegion e chi m omega j).indicator
        (actualOldTest e chi omega m j rows licensed) t =
      ∑ s : Pattern rows,
        (P1OriginalFifthLimit.sourceRegion e chi m omega j ∩ liftedAtom rows s).indicator
          (fixedOldTest (e : ℝ) (selectedSeed e m j) rows licensed s) t := by
  rw [Finset.sum_eq_single (actualPattern rows (firstFour t))]
  · by_cases ht : t ∈ P1OriginalFifthLimit.sourceRegion e chi m omega j
    · have ha : t ∈ liftedAtom rows (actualPattern rows (firstFour t)) :=
        mem_actual_wallAtom rows (firstFour t)
      simp only [indicator_of_mem ht, indicator_of_mem (show t ∈
          P1OriginalFifthLimit.sourceRegion e chi m omega j ∩
            liftedAtom rows (actualPattern rows (firstFour t)) from ⟨ht, ha⟩),
        actualOldTest, fixedOldTest,
        actualOld4_eq_fixed_on_atom e chi m omega J5 j hj rows licensed _ ht.1 ha]
    · simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem
        (show t ∉ P1OriginalFifthLimit.sourceRegion e chi m omega j ∩
          liftedAtom rows (actualPattern rows (firstFour t)) from fun h => ht h.1)]
  · intro s _ hne
    apply Set.indicator_of_notMem
    intro ht
    exact hne (wallAtom_unique ht.2 (mem_actual_wallAtom rows (firstFour t)))
  · simp

theorem integrableOn_fixedOldTest_weight
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (ha : 0 < a) (j : Label5 m)
    (rows : Finset ProducerRow) (licensed : ProducerRow → Prop) (s : Pattern rows) :
    IntegrableOn (fun t => fixedOldTest (e : ℝ) (selectedSeed e m j) rows licensed s t *
        ∏ i, 1 / t i) (P1OriginalFifthIntegral.truncatedCell e chi m omega a j) := by
  have hc := (continuousOn_fixedOldTest (e : ℝ) (selectedSeed e m j) a (19 / 96)
      ha rows licensed s).mul (P1OriginalFifthIntegral.continuousOn_reciprocalWeight ha)
  have hi := hc.integrableOn_compact (μ := volume) (isCompact_univ_pi (fun _ => isCompact_Icc))
  exact hi.mono_set (P1OriginalFifthIntegral.truncatedCell_subset_closedBox e chi m omega a j)

theorem integrableOn_actualOld4_weight
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (ha : 0 < a)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows : Finset ProducerRow) (licensed : ProducerRow → Prop) :
    IntegrableOn (fun t => actualOldTest e chi omega m j rows licensed t * ∏ i, 1 / t i)
      (P1OriginalFifthIntegral.truncatedCell e chi m omega a j) := by
  have hint (s : Pattern rows) : IntegrableOn
      ((liftedAtom rows s).indicator (fun t =>
        fixedOldTest (e : ℝ) (selectedSeed e m j) rows licensed s t * ∏ i, 1 / t i))
      (P1OriginalFifthIntegral.truncatedCell e chi m omega a j) :=
    (integrableOn_fixedOldTest_weight e chi m omega a ha j rows licensed s).indicator
      (measurableSet_liftedAtom rows s)
  refine (integrableOn_congr_fun ?_
    (P1OriginalFifthIntegral.truncatedCell_measurable e chi m omega a j)).mpr
      (integrable_finsetSum (Finset.univ : Finset (Pattern rows)) (fun s _ => hint s))
  intro t ht
  change actualOldTest e chi omega m j rows licensed t * (∏ i, 1 / t i) =
    ∑ s : Pattern rows, (liftedAtom rows s).indicator (fun t =>
      fixedOldTest (e : ℝ) (selectedSeed e m j) rows licensed s t * ∏ i, 1 / t i) t
  have hs : t ∈ P1OriginalFifthLimit.sourceRegion e chi m omega j := ht.2
  have h := actual_source_test_eq_sum_atoms e chi m omega J5 j hj rows licensed t
  simp only [indicator_of_mem hs] at h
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

end
end ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit

namespace ImbalancedChen.P1ActualVariableFifthPositiveCellLimit
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthContinuation P1OriginalVariableFifthContinuation P1CorrectedFifthDensityDictionary P1OriginalVariableFourthEligibilityPartition P1ActualVariableFifthProfiles
private theorem finiteMax_insert_all {ι : Type*} (rows : Finset ι)
    (f : ι → ℝ) (a : ℝ) (r : ι) :
    finiteMax (insert r rows) (fun _ => True) f a =
      max (f r) (finiteMax rows (fun _ => True) f a) := by
  simpa only [finiteMax, finiteValues, Finset.filter_true, Finset.image_insert,
    Finset.insert_comm] using
      (Finset.max'_insert (f r) (insert a (rows.image f))
        (by exact ⟨a, Finset.mem_insert_self _ _⟩))

private theorem continuous_finiteMax_moving {ι : Type*} (rows : Finset ι)
    (f : ι → Point5 → ℝ) (a : Point5 → ℝ) (ha : Continuous a) :
    (∀ r ∈ rows, Continuous (f r)) →
      Continuous (fun t => finiteMax rows (fun _ => True) (fun r => f r t) (a t)) := by
  induction rows using Finset.induction_on with
  | empty =>
    intro _hf
    simpa [finiteMax, finiteValues] using ha
  | @insert r rows hr ih =>
    intro hf
    have hcont := (hf r (Finset.mem_insert_self _ _)).sup
      (ih (fun s hs => hf s (Finset.mem_insert_of_mem hs)))
    simpa only [finiteMax_insert_all] using hcont

def fixedNext5 (e : ℚ) (m : ℕ) (j : Label5 m)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (s : Pattern rows4) (rows5 : Finset (FifthRow m)) (t : Point5) : ℝ :=
  finiteMax rows5 (ownerEligible e m j) (fun r => candidate (e : ℝ) r.selected t)
    (P1ActualVariableFourthFifthCellTestLimit.fixedOld4 (e : ℝ)
      (P1ActualVariableFourthFifthCellTestLimit.selectedSeed e m j) rows4 licensed4 s t)

theorem continuous_fixedNext5 (e : ℚ) (m : ℕ) (j : Label5 m)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (s : Pattern rows4) (rows5 : Finset (FifthRow m)) :
    Continuous (fixedNext5 e m j rows4 licensed4 s rows5) := by
  unfold fixedNext5
  have hcont := continuous_finiteMax_moving (rows5.filter (ownerEligible e m j))
    (fun r t => candidate (e : ℝ) r.selected t)
    (P1ActualVariableFourthFifthCellTestLimit.fixedOld4 (e : ℝ)
      (P1ActualVariableFourthFifthCellTestLimit.selectedSeed e m j) rows4 licensed4 s)
    (P1ActualVariableFourthFifthCellTestLimit.continuous_fixedOld4
      (e : ℝ) (P1ActualVariableFourthFifthCellTestLimit.selectedSeed e m j) rows4 licensed4 s)
    (by
      intro r _hr
      have hsum : Continuous (fun t : Point5 => ∑ i ∈ r.selected, t i) := by fun_prop
      simpa only [candidate, envelope_eq_v, Pi.sub_def, Function.comp_def] using
        (VariableEnvelope.continuous_v.comp hsum).sub continuous_const)
  simpa only [finiteMax, finiteValues, Finset.filter_true] using hcont

def fixedNewTest (e : ℚ) (m : ℕ) (j : Label5 m)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (s : Pattern rows4) (rows5 : Finset (FifthRow m)) (t : Point5) : ℝ :=
  primeOwnCubeGatedProfile (fixedNext5 e m j rows4 licensed4 s rows5 t) t

theorem continuousOn_fixedNewTest
    (e : ℚ) (m : ℕ) (j : Label5 m) (a b : ℝ) (ha : 0 < a)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (s : Pattern rows4) (rows5 : Finset (FifthRow m)) :
    ContinuousOn (fixedNewTest e m j rows4 licensed4 s rows5)
      (univ.pi (fun _ : Fin 5 => Icc a b)) :=
  P1LiteralVariableFifthCompactSupplier.continuousOn_movingOwnCubeProfile a b ha _
    (continuous_fixedNext5 e m j rows4 licensed4 s rows5)

theorem actualNext5_eq_fixed_on_atom
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (FifthRow m)) (s : Pattern rows4)
    {t : Point5} (ht : t ∈ logPrimeMeshCell 0 (19 / 96) m j)
    (hatom : t ∈ P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4 s) :
    actualNext5 e chi m omega j rows4 licensed4 rows5 t =
      fixedNext5 e m j rows4 licensed4 s rows5 t := by
  unfold actualNext5 fixedNext5
  rw [P1ActualVariableFourthFifthCellTestLimit.actualOld4_eq_fixed_on_atom
    e chi m omega J5 j hj rows4 licensed4 s ht hatom]

theorem actual_source_newTest_eq_sum_atoms
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (FifthRow m)) (t : Point5) :
    (P1OriginalFifthLimit.sourceRegion e chi m omega j).indicator
        (actualNewTest e chi m omega j rows4 licensed4 rows5) t =
      ∑ s : Pattern rows4,
        (P1OriginalFifthLimit.sourceRegion e chi m omega j ∩
          P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4 s).indicator
          (fixedNewTest e m j rows4 licensed4 s rows5) t := by
  rw [Finset.sum_eq_single
    (actualPattern rows4 (P1ActualVariableFourthFifthCellTestLimit.firstFour t))]
  · by_cases ht : t ∈ P1OriginalFifthLimit.sourceRegion e chi m omega j
    · have ha : t ∈ P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4
          (actualPattern rows4 (P1ActualVariableFourthFifthCellTestLimit.firstFour t)) :=
        mem_actual_wallAtom rows4 (P1ActualVariableFourthFifthCellTestLimit.firstFour t)
      simp only [indicator_of_mem ht, indicator_of_mem (show t ∈
          P1OriginalFifthLimit.sourceRegion e chi m omega j ∩
            P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4
              (actualPattern rows4 (P1ActualVariableFourthFifthCellTestLimit.firstFour t)) from ⟨ht, ha⟩),
        actualNewTest, fixedNewTest,
        actualNext5_eq_fixed_on_atom e chi m omega J5 j hj rows4 licensed4 rows5 _ ht.1 ha]
    · simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem
        (show t ∉ P1OriginalFifthLimit.sourceRegion e chi m omega j ∩
          P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4
            (actualPattern rows4 (P1ActualVariableFourthFifthCellTestLimit.firstFour t)) from
              fun h => ht h.1)]
  · intro s _hs hne
    apply Set.indicator_of_notMem
    intro ht
    exact hne (wallAtom_unique ht.2
      (mem_actual_wallAtom rows4 (P1ActualVariableFourthFifthCellTestLimit.firstFour t)))
  · simp

theorem integrableOn_fixedNewTest_weight
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (ha : 0 < a) (j : Label5 m)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (s : Pattern rows4) (rows5 : Finset (FifthRow m)) :
    IntegrableOn (fun t => fixedNewTest e m j rows4 licensed4 s rows5 t * ∏ i, 1 / t i)
      (P1OriginalFifthIntegral.truncatedCell e chi m omega a j) := by
  have hc := (continuousOn_fixedNewTest e m j a (19 / 96) ha rows4 licensed4 s rows5).mul
    (P1OriginalFifthIntegral.continuousOn_reciprocalWeight ha)
  exact (hc.integrableOn_compact (isCompact_univ_pi (fun _ => isCompact_Icc))).mono_set
    (P1OriginalFifthIntegral.truncatedCell_subset_closedBox e chi m omega a j)

theorem integrableOn_actualNew5_weight
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (ha : 0 < a)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (FifthRow m)) :
    IntegrableOn (fun t => actualNewTest e chi m omega j rows4 licensed4 rows5 t * ∏ i, 1 / t i)
      (P1OriginalFifthIntegral.truncatedCell e chi m omega a j) := by
  have hint (s : Pattern rows4) : IntegrableOn
      ((P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4 s).indicator
        (fun t => fixedNewTest e m j rows4 licensed4 s rows5 t * ∏ i, 1 / t i))
      (P1OriginalFifthIntegral.truncatedCell e chi m omega a j) :=
    (integrableOn_fixedNewTest_weight e chi m omega a ha j rows4 licensed4 s rows5).indicator
      (P1ActualVariableFourthFifthCellTestLimit.measurableSet_liftedAtom rows4 s)
  refine (integrableOn_congr_fun ?_
    (P1OriginalFifthIntegral.truncatedCell_measurable e chi m omega a j)).mpr
      (integrable_finsetSum (Finset.univ : Finset (Pattern rows4)) (fun s _hs => hint s))
  intro t ht
  change actualNewTest e chi m omega j rows4 licensed4 rows5 t * (∏ i, 1 / t i) =
    ∑ s : Pattern rows4,
      (P1ActualVariableFourthFifthCellTestLimit.liftedAtom rows4 s).indicator
        (fun t => fixedNewTest e m j rows4 licensed4 s rows5 t * ∏ i, 1 / t i) t
  have hs : t ∈ P1OriginalFifthLimit.sourceRegion e chi m omega j := ht.2
  have h := actual_source_newTest_eq_sum_atoms e chi m omega J5 j hj rows4 licensed4 rows5 t
  simp only [indicator_of_mem hs] at h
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

theorem integrableOn_actualVariable5_kernel
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ) (ha : 0 < a)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (FifthRow m)) :
    IntegrableOn (variableCellKernel e chi m omega j rows4 licensed4 rows5)
      (P1OriginalFifthIntegral.truncatedCell e chi m omega a j) := by
  change IntegrableOn
    (fun t : Point5 =>
      (actualNewTest e chi m omega j rows4 licensed4 rows5 t -
        P1ActualVariableFourthFifthCellTestLimit.actualOldTest e chi omega m j rows4 licensed4 t) *
        ∏ i, 1 / t i)
    (P1OriginalFifthIntegral.truncatedCell e chi m omega a j)
  simpa only [Pi.sub_def, sub_mul] using
    (integrableOn_actualNew5_weight e chi m omega a ha J5 j hj rows4 licensed4 rows5).sub
      (P1ActualVariableFourthFifthCellTestLimit.integrableOn_actualOld4_weight
        e chi m omega a ha J5 j hj rows4 licensed4)

end
end ImbalancedChen.P1ActualVariableFifthPositiveCellLimit

#print axioms ImbalancedChen.P1OriginalVariableFourthEligibilityPartition.measurableSet_wallAtom
#print axioms ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit.integrableOn_actualOld4_weight
#print axioms ImbalancedChen.P1ActualVariableFifthPositiveCellLimit.integrableOn_actualNew5_weight
#print axioms ImbalancedChen.P1ActualVariableFifthPositiveCellLimit.integrableOn_actualVariable5_kernel
```

## Full consumer replay reconstruction
```lean
import ActualIntegralBridge
import LocalAtom
namespace ImbalancedChen.P1ActualVariableFifthUntruncatedDomination
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical BigOperators
open HistoricalThirdCoarse VariableEnvelope P2OriginalFourthCapProducerInterface P1OriginalCoarseFifthContinuation P1CorrectedFifthDensityDictionary P1ActualVariableFifthProfiles P1OriginalFifthIntegral
theorem integrableOn_actualKernel_fullCell
    (e : ℚ) (he : 0 ≤ e) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ selectedFifthCells e chi m omega J5)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (P1OriginalVariableFifthContinuation.FifthRow m)) :
    IntegrableOn (actualKernel e chi m omega j rows4 licensed4 rows5)
      (P1OriginalFifthUntruncatedIntegral.fullCell e chi m omega j) := by
  apply integrableOn_actualKernel_of_local e he chi m omega homega homegaRho J5 j hj rows4 licensed4 rows5
  intro a ha
  exact P1ActualVariableFifthPositiveCellLimit.integrableOn_actualVariable5_kernel
    e chi m omega a ha J5 j hj rows4 licensed4 rows5


end
end ImbalancedChen.P1ActualVariableFifthUntruncatedDomination
#print axioms ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.integrableOn_actualKernel_fullCell
```

## Actual output
Task b7623a84d43047aaa4da5324213a94ed, exit 0, elapsed 11.392s.
```text
REPLAY=/workspace/g3-s1-local-atom-replay-20261210.ij280M/LocalAtom.lean
ed5a3dcbfe3b9830bd970c46065034cd52a26fdc6cdae855c947969510b9ed86  /workspace/g3-s1-local-atom-replay-20261210.ij280M/LocalAtom.lean
30747 /workspace/g3-s1-local-atom-replay-20261210.ij280M/LocalAtom.lean
/workspace/g3-s1-local-atom-replay-20261210.ij280M/LocalAtom.lean:24:10: warning: `continuous_finset_sum` has been deprecated: Use `continuous_finsetSum` instead
'ImbalancedChen.P1OriginalVariableFourthEligibilityPartition.measurableSet_wallAtom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit.integrableOn_actualOld4_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthPositiveCellLimit.integrableOn_actualNew5_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthPositiveCellLimit.integrableOn_actualVariable5_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
Task b1b3240a2b644c9eac9b6200113df5fb, exit 0, elapsed 67.946s.
```text
REPLAY=/workspace/g3-s1-actual-full-kernel-20261210.rWBIKv/FullKernel.lean
12856a4082091c69183013aaa9baa4f33832438b559fb44c15609076a2750d96  /workspace/g3-s1-actual-full-kernel-20261210.rWBIKv/FullKernel.lean
/workspace/g3-s1-local-atom-replay-20261210.ij280M/LocalAtom.lean:24:10: warning: `continuous_finset_sum` has been deprecated: Use `continuous_finsetSum` instead
'ImbalancedChen.P1OriginalVariableFourthEligibilityPartition.measurableSet_wallAtom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit.integrableOn_actualOld4_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthPositiveCellLimit.integrableOn_actualNew5_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthPositiveCellLimit.integrableOn_actualVariable5_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
993d839aaab7b8c6cfa85b019b405e738290b27f2d255762462f116c72ed0631  /workspace/g3-s1-actual-full-kernel-20261210.rWBIKv/LocalAtom.olean
ATOM_OBJECT_PASS
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.integrableOn_actualKernel_of_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.tendsto_positive_cut_integral_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
a6ff9f219267da44ff87812aa6488c3effbb15736cc5cf8c672e6490e767dcdd  /workspace/g3-s1-actual-full-kernel-20261210.rWBIKv/ActualIntegralBridge.olean
BRIDGE_OBJECT_PASS
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.integrableOn_actualKernel_fullCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
FULL_KERNEL_PASS
```

## Terminal delta
Original integrableOn_actualOld4_weight, integrableOn_actualNew5_weight, integrableOn_actualVariable5_kernel and integrableOn_actualKernel_fullCell now re-elaborated with actual producers and all eligible rows; original geometry and e>=0, omega bounds, selected labels retained. No new local/full integrability assumption. Next exact existing consumer: fullCellIntegral, fullCellIntegral_nonneg_le_coarse, variableCellIntegral, tendsto_variableCellIntegral_fullCellIntegral, selected sum convergence via actual P1ActualVariableFifthGlobalSourceAssembly.selectedIntegral. Then inspect actual arithmetic source consumer, not same-coarse mean. No new finite coverage or F/S1 closure.
