# G3 S1 original owner eligibility — PASS, 2026-12-10

Base a1b9aae73b879022c446773531cb3caa4f494c0e. ISOLATED_ACTUAL_CONSUMER_REPLAY_PASS. Original eligible definition and eligible_iff_ownerEligible theorem from blobs 317508aad4940b15e1bb65a1a723021407f25e44 and d6b1ad41c3bbecb951f918f070c8c974031d42f1. Replay in ActualOwnerEligibilityReplay20261210.md. Source SHA256 349bb9f8b9d05f2ad0c7190f2279899e360cad29c2ed7dbdef86ff784cd94c32; object OwnerEligibility.olean SHA256 6ee0b6e5ba4f4738c1b89a79f0cf57fd9eb15b649f89786d1f9aa98caeed3329. Task 83b8edf8c4884383addf14bc44ad9aa5 terminal exit 0, wall 103.72s, 2 CPU, 10000 MiB, Lean -j1. Standard axiom report only. No original math changes or additional hypotheses. No F/S1 closure; original full module and independent kernel check remain open.

```text
EXISTING_DEFINITIONS
5:namespace ImbalancedChen.P1OriginalVariableFourthContinuation
57:namespace ImbalancedChen.P1OriginalVariableFifthContinuation
66:structure FifthRow (m : ℕ) where
82:def gateCheck (e : ℚ) (m : ℕ) (r : FifthRow m) : Bool :=
91:namespace ImbalancedChen.P1CorrectedFifthDensityDictionary
128:namespace ImbalancedChen.P1ActualVariableFifthProfiles
137:def ownerEligible (e : ℚ) (m : ℕ) (j : Label5 m) (r : FifthRow m) : Prop :=
206:namespace ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit
220:namespace ImbalancedChen.P1ActualVariableFifthPositiveCellLimit
248:namespace ImbalancedChen.P1ActualVariableFifthUntruncatedDomination
AVAILABLE_KIB=19018868
REPLAY=/workspace/g3-s1-owner-eligibility-20261210.uNjtaH/OwnerEligibility.lean
349bb9f8b9d05f2ad0c7190f2279899e360cad29c2ed7dbdef86ff784cd94c32  /workspace/g3-s1-owner-eligibility-20261210.uNjtaH/OwnerEligibility.lean
'ImbalancedChen.P1ActualVariableFifthProfiles.eligible_iff_ownerEligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALL=103.72 USER=12.76 SYS=84.62 RSS=6956900 MAJFAULT=17205
6ee0b6e5ba4f4738c1b89a79f0cf57fd9eb15b649f89786d1f9aa98caeed3329  /workspace/g3-s1-owner-eligibility-20261210.uNjtaH/OwnerEligibility.olean
OWNER_ELIGIBILITY_PASS

```

Next original old4_exponent_on_fifth_cell. Reuse the exact rawQ3 exponent dictionary, actual fourth history projection and existing producer profile. Candidate missing declarations from P1OriginalVariableFourthContinuation blob fde349120fa6a7a8e7a4ca6150bdbd5fdc85beaa: seedExponent, seedExponent_ancestor_four, exponent4. Do not redefine unless confirmed absent in their exact namespace; these fragments are source-only, not a standalone replay. Read-only inventory task e3c4be2766a94b0eba8a7cf8d1c29f6b, state queued, exit null at observation.

```text

```

```lean
def seedExponent (e chi : ℝ) (m : ℕ) (omega N : ℝ) (history : List ℕ) : ℝ :=
  P1CoarseFirstCubeFallbackMargin.effectiveExponent e chi m omega N (rosserAncestor 3 history)

theorem seedExponent_ancestor_four (e chi : ℝ) (m : ℕ) (omega N : ℝ)
    (history : List ℕ) :
    seedExponent e chi m omega N (rosserAncestor 4 history) =
      seedExponent e chi m omega N history := by
  unfold seedExponent
  rw [rosserAncestor_nested 3 4 (by omega)]

def exponent4 {ι : Type*} (e chi : ℝ) (m : ℕ) (omega N : ℝ) (rows : Finset ι)
    (eligible : ι → (Fin 4 → ℝ) → Prop) (profile : ι → (Fin 4 → ℝ) → ℝ)
    (history : List ℕ) : ℝ :=
  if history.length = 4 then
    profile4 (seedExponent e chi m omega N history) rows eligible profile
      (primeHistoryLogCoordinates N 4 history)
  else seedExponent e chi m omega N history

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
```

No new Lean compile scheduled until supplier inventory and exact interface confirmed. C/G19 unchanged.
