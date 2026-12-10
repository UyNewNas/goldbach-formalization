# G3 S1 actual variable-old kernel domination replay — 2026-12-10

Status: ISOLATED_ACTUAL_CONSUMER_REPLAY_PASS. No full module/root/F/S1 acceptance. G3 still OPEN for actual local atom integrability and cutoff exhaustion. Complete transitive source/object provenance and independent kernel review remain open.

Base 2b2c995160ff233c1a66e5bc8e3e67ee04cd27db. Historical source audit task 14c333d4493c4d9cafb4c934d9f9c003 confirmed 28 exact original declarations across actual fourth and fifth finite-max definitions, gate checks, original variable-old profile, actual next level bounds, and actual domination. Used direct extraction from current GitHub blobs rather than the 204967-byte historical replay; original statements/proofs retained, irrelevant opens omitted. Source blobs: P1OriginalVariableFourthContinuation fde349120fa6a7a8e7a4ca6150bdbd5fdc85beaa, P1OriginalVariableFifthContinuation 317508aad4940b15e1bb65a1a723021407f25e44, P1CorrectedFifthDensityDictionary 77852de2b374df7b11e940c05c34c1bd910d7a65, P1ActualVariableFifthProfiles d6b1ad41c3bbecb951f918f070c8c974031d42f1, P1ActualVariableFourthFifthCellTestLimit ad3350c523c7de19c9218053d72867cec0c610d0, P1ActualVariableFifthPositiveCellLimit 86dcbf853c80fd412ce17312d01cd6fe82a2d37a, P1ActualVariableFifthUntruncatedDomination 2010d63a0e7b271cf58523de390887df62f7b549. Actual ProducerRow and selected prefix gate imported, not assumed. Exact replay captured by cat task 7bc29957faf242b784148655c82ebb53, 15693 bytes, SHA256 c47b4ddd0f55b5b039ce1651120d87d4ec215112246d8981c90335a9f5c6c262.

Task d91e0a61915a481e8d6b11f0477121a6 exit 0, elapsed 35.881s, 2 CPUs, 6144 MiB, timeout 180s. Reused verified ZeroCutoff and FullIntegralTail objects. New /workspace/g3-s1-actual-domination-20261210.9aa7H5/CoarseMajorant.olean SHA256 327e1333a0ed28dda99912f2fc1a398a8333d9af08e8889b65a1fb1a9cef72ec, consumed by actual domination replay. Three new target axiom reports and six prior coarse consumer reports clean, only propext, Classical.choice, Quot.sound. No C/G19 changes or added mathematics. Binary upload unavailable via current connector.

## Exact replay
```lean
import CoarseMajorant
import ImbalancedChen.P2OriginalFourthCapProducerInterface
import ImbalancedChen.SelectedPrefixBoxCap

namespace ImbalancedChen.P1OriginalVariableFourthContinuation
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface
def finiteValues {ι : Type*} (rows : Finset ι) (eligible : ι → Prop)
    (profile : ι → ℝ) (seed : ℝ) : Finset ℝ :=
  insert seed ((rows.filter eligible).image profile)

theorem finiteValues_nonempty {ι : Type*} (rows : Finset ι) (eligible : ι → Prop)
    (profile : ι → ℝ) (seed : ℝ) : (finiteValues rows eligible profile seed).Nonempty := by
  exact ⟨seed, Finset.mem_insert_self _ _⟩

def finiteMax {ι : Type*} (rows : Finset ι) (eligible : ι → Prop)
    (profile : ι → ℝ) (seed : ℝ) : ℝ :=
  (finiteValues rows eligible profile seed).max' (finiteValues_nonempty rows eligible profile seed)

theorem finiteMax_seed_le {ι : Type*} (rows : Finset ι) (eligible : ι → Prop)
    (profile : ι → ℝ) (seed : ℝ) : seed ≤ finiteMax rows eligible profile seed := by
  exact Finset.le_max' _ seed (Finset.mem_insert_self _ _)

theorem finiteMax_le {ι : Type*} (rows : Finset ι) (eligible : ι → Prop)
    (profile : ι → ℝ) (seed upper : ℝ) (hseed : seed ≤ upper)
    (hrow : ∀ r ∈ rows, eligible r → profile r ≤ upper) :
    finiteMax rows eligible profile seed ≤ upper := by
  apply Finset.max'_le
  intro value hv
  rcases Finset.mem_insert.mp hv with h | h
  · simpa only [h] using hseed
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
    exact hrow r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2

def profile4 {ι : Type*} (seed : ℝ) (rows : Finset ι)
    (eligible : ι → (Fin 4 → ℝ) → Prop) (profile : ι → (Fin 4 → ℝ) → ℝ)
    (t : Fin 4 → ℝ) : ℝ :=
  finiteMax rows (fun r => eligible r t) (fun r => profile r t) seed

theorem profile4_seed_le {ι : Type*} (seed : ℝ) (rows : Finset ι)
    (eligible : ι → (Fin 4 → ℝ) → Prop) (profile : ι → (Fin 4 → ℝ) → ℝ)
    (t : Fin 4 → ℝ) : seed ≤ profile4 seed rows eligible profile t := by
  exact finiteMax_seed_le rows _ _ seed

def producerEligible (licensed : ProducerRow → Prop) (r : ProducerRow) (t : Point) : Prop :=
  licensed r ∧ t ∈ r.box

def producerProfile4 (e : ℝ) (rows : Finset ProducerRow) (licensed : ProducerRow → Prop)
    (seed : ℝ) (t : Point) : ℝ :=
  profile4 seed rows (producerEligible licensed) (fun r => r.bufferedCandidate e) t

end
end ImbalancedChen.P1OriginalVariableFourthContinuation

namespace ImbalancedChen.P1OriginalVariableFifthContinuation
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open VariableEnvelope HistoricalThirdCoarse P1OriginalVariableFourthContinuation P1OriginalCoarseFifthContinuation P2OriginalFourthCapProducerInterface
abbrev Point5 := Fin 5 → ℝ

abbrev Label5 (m : ℕ) := Fin 5 → Fin (m + 1)

structure FifthRow (m : ℕ) where
  cell : Label5 m
  selected : Finset (Fin 5)

def envelope (I : Finset (Fin 5)) (t : Point5) : ℝ :=
  let s := ∑ i ∈ I, t i
  min ((1 + s) / 2) (57 / 64 - (3 / 2) * s)

def candidate (e : ℝ) (I : Finset (Fin 5)) (t : Point5) : ℝ :=
  envelope I t - 2 * e

theorem envelope_eq_v (I : Finset (Fin 5)) (t : Point5) :
    envelope I t = v (∑ i ∈ I, t i) := by
  rw [envelope, v_eq_min]
  rfl

def gateCheck (e : ℚ) (m : ℕ) (r : FifthRow m) : Bool :=
  decide (selectedCapLower r.selected 0 (qLogPrimeMeshHi 0 (19 / 96) m r.cell) +
    2 * e < qVLo
      (∑ i ∈ r.selected, qLogPrimeMeshLo 0 (19 / 96) m r.cell i)
      (∑ i ∈ r.selected, qLogPrimeMeshHi 0 (19 / 96) m r.cell i))

end
end ImbalancedChen.P1OriginalVariableFifthContinuation

namespace ImbalancedChen.P1CorrectedFifthDensityDictionary
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators

abbrev Point5 := Fin 5 → ℝ

abbrev Label5 (m : ℕ) := Fin 5 → Fin (m + 1)

def originalVariableFourthProfile
    (e : ℚ) (chi omega : ℝ) (m : ℕ) (j : Label5 m)
    (rows4 : Finset P2OriginalFourthCapProducerInterface.ProducerRow)
    (licensed4 : P2OriginalFourthCapProducerInterface.ProducerRow → Prop)
    (t : Point5) : ℝ :=
  P1OriginalVariableFourthContinuation.profile4
    (HistoricalThirdCoarse.P1OriginalCoarseFifth.currentExponent
      (e : ℝ) chi m omega j t)
    rows4 (P1OriginalVariableFourthContinuation.producerEligible licensed4)
    (fun r => r.bufferedCandidate (e : ℝ))
    (historicalPrefixProject (by omega : 4 ≤ 5) t)

theorem originalVariableFourthProfile_inherits_rawQ3
    (e : ℚ) (chi omega : ℝ) (m : ℕ) (j : Label5 m)
    (rows4 : Finset P2OriginalFourthCapProducerInterface.ProducerRow)
    (licensed4 : P2OriginalFourthCapProducerInterface.ProducerRow → Prop)
    (t : Point5) :
    HistoricalThirdCoarse.P1OriginalCoarseFifth.currentExponent
      (e : ℝ) chi m omega j t ≤
        originalVariableFourthProfile e chi omega m j rows4 licensed4 t := by
  exact P1OriginalVariableFourthContinuation.profile4_seed_le
    _ rows4 (P1OriginalVariableFourthContinuation.producerEligible licensed4)
    (fun r => r.bufferedCandidate (e : ℝ))
    (historicalPrefixProject (by omega : 4 ≤ 5) t)

end
end ImbalancedChen.P1CorrectedFifthDensityDictionary

namespace ImbalancedChen.P1ActualVariableFifthProfiles
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthContinuation P1CorrectedFifthDensityDictionary P1OriginalVariableFifthContinuation
abbrev Point5 := Fin 5 → ℝ

abbrev Label5 (m : ℕ) := Fin 5 → Fin (m + 1)

def ownerEligible (e : ℚ) (m : ℕ) (j : Label5 m) (r : FifthRow m) : Prop :=
  r.cell = j ∧ gateCheck e m r = true

def actualNext5 (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (j : Label5 m)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (FifthRow m)) (t : Point5) : ℝ :=
  finiteMax rows5 (ownerEligible e m j) (fun r => candidate (e : ℝ) r.selected t)
    (originalVariableFourthProfile e chi omega m j rows4 licensed4 t)

theorem old4_le_actualNext5 (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (j : Label5 m)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (FifthRow m)) (t : Point5) :
    originalVariableFourthProfile e chi omega m j rows4 licensed4 t ≤
      actualNext5 e chi m omega j rows4 licensed4 rows5 t := finiteMax_seed_le _ _ _ _

def lowerLevel (e : ℚ) (chi : ℝ) (m : ℕ) (j : Label5 m) : ℝ :=
  min (HistoricalThirdCoarse.initial (e : ℝ))
    (HistoricalThirdCoarse.P1OriginalCoarseFifth.thirdCellExponent (e : ℝ) chi m j)

def upperLevel (e : ℚ) (chi : ℝ) (m : ℕ) (j : Label5 m) : ℝ :=
  max (max (HistoricalThirdCoarse.initial (e : ℝ))
    (HistoricalThirdCoarse.P1OriginalCoarseFifth.thirdCellExponent (e : ℝ) chi m j))
      (VariableEnvelope.cap - 2 * (e : ℝ))

theorem actualOld4_mem_interval
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (j : Label5 m)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop) (t : Point5) :
    originalVariableFourthProfile e chi omega m j rows4 licensed4 t ∈
      Icc (lowerLevel e chi m j) (upperLevel e chi m j) := by
  let seed := HistoricalThirdCoarse.P1OriginalCoarseFifth.currentExponent (e : ℝ) chi m omega j t
  have hseedlo : lowerLevel e chi m j ≤ seed := by
    dsimp [lowerLevel, seed, HistoricalThirdCoarse.P1OriginalCoarseFifth.currentExponent]
    split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hseedhi : seed ≤ upperLevel e chi m j := by
    dsimp [upperLevel, seed, HistoricalThirdCoarse.P1OriginalCoarseFifth.currentExponent]
    split_ifs
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_left _ _)
  constructor
  · exact hseedlo.trans (profile4_seed_le seed rows4 (producerEligible licensed4)
      (fun r => r.bufferedCandidate (e : ℝ)) _)
  · change finiteMax rows4 (fun r => producerEligible licensed4 r
      (historicalPrefixProject (by omega : 4 ≤ 5) t))
      (fun r => r.bufferedCandidate (e : ℝ)
        (historicalPrefixProject (by omega : 4 ≤ 5) t)) seed ≤ upperLevel e chi m j
    apply finiteMax_le _ _ _ _ _ hseedhi
    intro r _hr _he
    rw [r.bufferedCandidate_eq]
    exact (sub_le_sub_right (VariableEnvelope.v_le_cap _) _).trans (le_max_right _ _)

theorem actualNext5_mem_interval
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (j : Label5 m)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (FifthRow m)) (t : Point5) :
    actualNext5 e chi m omega j rows4 licensed4 rows5 t ∈
      Icc (lowerLevel e chi m j) (upperLevel e chi m j) := by
  have hold := actualOld4_mem_interval e chi m omega j rows4 licensed4 t
  constructor
  · exact hold.1.trans (old4_le_actualNext5 e chi m omega j rows4 licensed4 rows5 t)
  · apply finiteMax_le _ _ _ _ _ hold.2
    intro r _hr _he
    rw [candidate, envelope_eq_v]
    exact (sub_le_sub_right (VariableEnvelope.v_le_cap _) _).trans (le_max_right _ _)

end
end ImbalancedChen.P1ActualVariableFifthProfiles

namespace ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1CorrectedFifthDensityDictionary
abbrev Point5 := Fin 5 → ℝ

def actualOldTest (e : ℚ) (chi omega : ℝ) (m : ℕ) (j : Label5 m)
    (rows : Finset ProducerRow) (licensed : ProducerRow → Prop) (t : Point5) : ℝ :=
  primeOwnCubeGatedProfile (originalVariableFourthProfile e chi omega m j rows licensed t) t

end
end ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit

namespace ImbalancedChen.P1ActualVariableFifthPositiveCellLimit
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthContinuation P1OriginalVariableFifthContinuation P1CorrectedFifthDensityDictionary P1ActualVariableFifthProfiles
abbrev Point5 := Fin 5 → ℝ

abbrev Label5 (m : ℕ) := Fin 5 → Fin (m + 1)

def actualNewTest (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (j : Label5 m)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (FifthRow m)) (t : Point5) : ℝ :=
  primeOwnCubeGatedProfile (actualNext5 e chi m omega j rows4 licensed4 rows5 t) t

def gatedDifference (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (j : Label5 m)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (FifthRow m)) (t : Point5) : ℝ :=
  actualNewTest e chi m omega j rows4 licensed4 rows5 t -
    P1ActualVariableFourthFifthCellTestLimit.actualOldTest e chi omega m j rows4 licensed4 t

def variableCellKernel (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (j : Label5 m)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (FifthRow m)) (t : Point5) : ℝ :=
  gatedDifference e chi m omega j rows4 licensed4 rows5 t * ∏ i, 1 / t i

end
end ImbalancedChen.P1ActualVariableFifthPositiveCellLimit

namespace ImbalancedChen.P1ActualVariableFifthUntruncatedDomination
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open HistoricalThirdCoarse VariableEnvelope P2OriginalFourthCapProducerInterface P1OriginalCoarseFifthContinuation P1CorrectedFifthDensityDictionary P1ActualVariableFifthProfiles P1OriginalFifthIntegral
abbrev actualKernel (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (j : Label5 m)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (P1OriginalVariableFifthContinuation.FifthRow m)) : Point5 → ℝ :=
  P1ActualVariableFifthPositiveCellLimit.variableCellKernel e chi m omega j rows4 licensed4 rows5

theorem actualNext5_le_initial_on_owner (e : ℚ) (he : 0 ≤ e) (chi : ℝ) (m : ℕ)
    (omega : ℝ) (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ selectedFifthCells e chi m omega J5)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (P1OriginalVariableFifthContinuation.FifthRow m)) (t : Point5) :
    actualNext5 e chi m omega j rows4 licensed4 rows5 t ≤ initial (e : ℝ) := by
  have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hs := ((mem_selectedFifthCells e chi m omega J5 j).mp hj).2.1
  have hs' : HistoricalThirdCoarse.P1OriginalCoarseFifth.thirdOwner j ∈ cells (e : ℝ) chi m := hs
  have hseed : P1ActualVariableFourthFifthCellTestLimit.selectedSeed e m j ≤ initial (e : ℝ) :=
    (P1ActualCoarseLevelCeiling.selected_levelExponent_lt_initial
      (e : ℝ) chi heR m _ hs').le
  have hcap : VariableEnvelope.cap - 2 * (e : ℝ) ≤ initial (e : ℝ) := by
    dsimp [VariableEnvelope.cap, initial, extendedDistributionCap]
    linarith
  have hthird : HistoricalThirdCoarse.P1OriginalCoarseFifth.thirdCellExponent
      (e : ℝ) chi m j = P1ActualVariableFourthFifthCellTestLimit.selectedSeed e m j := by
    simp only [HistoricalThirdCoarse.P1OriginalCoarseFifth.thirdCellExponent, if_pos hs',
      P1ActualVariableFourthFifthCellTestLimit.selectedSeed]
  have hh := (actualNext5_mem_interval e chi m omega j rows4 licensed4 rows5 t).2
  simpa only [upperLevel, hthird, max_eq_left hseed, max_eq_left hcap] using hh

theorem actualKernel_domination (e : ℚ) (he : 0 ≤ e) (chi : ℝ) (m : ℕ)
    (omega : ℝ) (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ selectedFifthCells e chi m omega J5)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (P1OriginalVariableFifthContinuation.FifthRow m))
    (t : Point5) (ht : t ∈ P1OriginalFifthUntruncatedIntegral.fullCell e chi m omega j) :
    0 ≤ actualKernel e chi m omega j rows4 licensed4 rows5 t ∧
      actualKernel e chi m omega j rows4 licensed4 rows5 t ≤ coarseMajorant e m j t := by
  have hW : 0 ≤ (∏ i : Fin 5, 1 / t i) :=
    Finset.prod_nonneg (fun i _ => one_div_nonneg.mpr (ht.1 i).le)
  have holdnew := old4_le_actualNext5 e chi m omega j rows4 licensed4 rows5 t
  have hnew := actualNext5_le_initial_on_owner e he chi m omega J5 j hj rows4 licensed4 rows5 t
  have hseed := originalVariableFourthProfile_inherits_rawQ3 e chi omega m j rows4 licensed4 t
  have hselected := P1OriginalHistoricalFifthOwnCubeAffineGates.selected_currentExponent
    e chi m omega J5 j hj ht.2.2.1
  rw [hselected] at hseed
  have hseed' : (coarseSeed e m j : ℝ) ≤
      originalVariableFourthProfile e chi omega m j rows4 licensed4 t := by
    simpa only [coarseSeed_cast, P1ActualVariableFourthFifthCellTestLimit.selectedSeed] using hseed
  have hmono := p1PrimeOwnCubeGatedProfile_mono t (ht.1 (Fin.last 4)) holdnew
  have hnewmono := p1PrimeOwnCubeGatedProfile_mono t (ht.1 (Fin.last 4)) hnew
  have holdmono := p1PrimeOwnCubeGatedProfile_mono t (ht.1 (Fin.last 4)) hseed'
  constructor
  · exact mul_nonneg (sub_nonneg.mpr hmono) hW
  · change (_ - _) * (∏ i : Fin 5, 1 / t i) ≤ (_ - _) * (∏ i : Fin 5, 1 / t i)
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub hnewmono holdmono) hW

end
end ImbalancedChen.P1ActualVariableFifthUntruncatedDomination

#print axioms ImbalancedChen.P1ActualVariableFifthProfiles.actualNext5_mem_interval
#print axioms ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.actualNext5_le_initial_on_owner
#print axioms ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.actualKernel_domination
```

## Actual output
```text
REPLAY=/workspace/g3-s1-actual-domination-20261210.9aa7H5/ActualDomination.lean
c47b4ddd0f55b5b039ce1651120d87d4ec215112246d8981c90335a9f5c6c262  /workspace/g3-s1-actual-domination-20261210.9aa7H5/ActualDomination.lean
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
327e1333a0ed28dda99912f2fc1a398a8333d9af08e8889b65a1fb1a9cef72ec  /workspace/g3-s1-actual-domination-20261210.9aa7H5/CoarseMajorant.olean
COARSE_OBJECT_PASS
'ImbalancedChen.P1ActualVariableFifthProfiles.actualNext5_mem_interval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.actualNext5_le_initial_on_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.actualKernel_domination' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## Next minimum gate
Existing integrableOn_actualKernel_of_local (original local integrability premise preserved); then actual integrableOn_actualVariable5_kernel supplier from P1ActualVariableFifthPositiveCellLimit, and integrableOn_actualKernel_fullCell consumer. No new conditional premise counted as full closure. Reuse new coarse object; persist actual domination object once if needed. No F/S1 root or numerical coverage.
