# G3 S1 actual old4 exponent dictionary — minimal replay, 2026-12-10

Base ec13d5fefbe5317cf3e53b4c873f3e403d7585c9. OPEN / NOT_ACCEPTED. Original raw-Q3 effective exponent provider P1CoarseFirstCubeFallbackMargin.olean found in original first shared root, SHA256 d0844991fc57e7dc64bc9155b2b36ac23e9ede8a6c791e63dfe0dd9d68f5b859; PrimeHistoryLogCoordinates object matches both roots. Exact historical projection is consumed in previously accepted ZeroCutoff. Original rawLevel_on_fifth_cell is present in ZeroCutoff. Its existing tupleHistory and tupleHistory_log are in P1OriginalCoarseFifthResidual; use same literal tuple convention via open (candidate compatibility, not confirmed acceptance). No use of coarse level5. Original source blobs fde349120fa6a7a8e7a4ca6150bdbd5fdc85beaa, d6b1ad41c3bbecb951f918f070c8c974031d42f1; exact two definitions and two theorems, no body changes. Import reduced to ActualDomination plus original provider. Task 20818d1bd2884673a2306cbb694919a7, initial state queued, 2 CPU, 10000 MiB, 13 GiB available gate, 145s inner deadline. Require terminal exit 0, two standard-only axiom reports, object hash, OLD4_EXPONENT_PASS. No new hypothesis, no C/G19 writes, no F/S1 closure. Full module/provenance/independent kernel acceptance remain open.

Inventory tasks exit 0:
```text
ZeroCutoff.lean 741 ImbalancedChen.HistoricalThirdCoarse.P1OriginalCoarseFifth theorem rawLevel_on_fifth_cell (e chi : ℝ) (m : ℕ) (omega : ℝ)
ZeroCutoff.lean 2248 ImbalancedChen.P1OriginalCoarseFifthResidual def tupleHistory (p : Fin 5 → ℕ) : List ℕ := (List.ofFn p).reverse
ZeroCutoff.lean 2256 ImbalancedChen.P1OriginalCoarseFifthResidual theorem tupleHistory_log (N : ℕ) (p : Fin 5 → ℕ) :
OLD4_PROVIDER_INVENTORY_PASS

d0844991fc57e7dc64bc9155b2b36ac23e9ede8a6c791e63dfe0dd9d68f5b859  /workspace/c-f086-enhanced-seed-positive-base-20261209/lib/ImbalancedChen/P1CoarseFirstCubeFallbackMargin.olean
c36a0c542cf4381abeec034880158cbf44b16bf84eccce041374d750ebd4a6ad  /workspace/c-f086-enhanced-seed-positive-base-20261209/lib/ImbalancedChen/PrimeHistoryLogCoordinates.olean
c36a0c542cf4381abeec034880158cbf44b16bf84eccce041374d750ebd4a6ad  /workspace/g19-runtime/lib/ImbalancedChen/PrimeHistoryLogCoordinates.olean
2172:def effectiveExponent5Q (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
2176:  let inherited := P1OriginalCoarseContinuation.effectiveExponent4Q
2182:def effectiveExponent5 (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
2186:  (effectiveExponent5Q e chi m omega J4 cap4 J5 cap5 N pre : ℝ)
2192:  N ^ effectiveExponent5 e chi m omega J4 cap4 J5 cap5 N pre
2194:theorem effectiveExponent5Q_on_selected_cell (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
2200:    effectiveExponent5Q e chi m omega J4 cap4 J5 cap5 N pre = cap5 j := by
2204:  unfold effectiveExponent5Q
2216:    P1OriginalCoarseContinuation.effectiveExponent4Q e chi m omega J4 cap4 N
2225:    rw [primeHistoryLogCoordinates_eq_historicalPrefixProject N (by omega : 4 ≤ 5) hlen]
2234:  exact P1OriginalCoarseContinuation.effectiveExponent4Q_on_wholeActive_cell
2240:#print axioms effectiveExponent5Q_on_selected_cell
2278:  (P1OriginalCoarseContinuation.effectiveExponent4Q e chi m omega J4 cap4 (N : ℝ)
2287:  P1OriginalCoarseFifthContinuation.effectiveExponent5 e chi m omega J4 cap4 J5 cap5
2367:    change (P1OriginalCoarseContinuation.effectiveExponent4Q e chi m omega J4 cap4 (N : ℝ)
2374:    change (effectiveExponent5Q e chi m omega J4 cap4 J5 cap5 (N : ℝ)
2376:    rw [effectiveExponent5Q_on_selected_cell e chi m omega J4 cap4 J5 cap5 (N : ℝ)
2452:      (effectiveExponent5Q e chi m omega J4 cap4 J5 cap5 (N : ℝ) (tupleHistory p) : ℝ) p -
2454:      (P1OriginalCoarseContinuation.effectiveExponent4Q e chi m omega J4 cap4 (N : ℝ)
2465:        (effectiveExponent5Q e chi m omega J4 cap4 J5 cap5 (N : ℝ) history : ℝ)
2468:  simp only [actualOwnCubeGatedMinusDensity, level5, effectiveExponent5]
2478:        (P1OriginalCoarseContinuation.effectiveExponent4Q e chi m omega J4 cap4 (N : ℝ)
2482:    P1OriginalCoarseContinuation.effectiveExponent4]
2515:  rw [effectiveExponent5Q_on_selected_cell e chi m omega J4 cap4 J5 cap5 (N : ℝ)
4204:theorem effectiveExponent5Q_outside (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ)
4210:    effectiveExponent5Q e chi m omega J4 cap4 J5 cap5 N pre =
4211:      P1OriginalCoarseContinuation.effectiveExponent4Q e chi m omega J4 cap4 N
4217:  unfold effectiveExponent5Q
4246:  rw [effectiveExponent5Q_outside e chi m omega J4 cap4 J5 cap5 (N : ℝ) (tupleHistory p)
RAW_SEED_INVENTORY_PASS

```

```lean
import ActualDomination
import ImbalancedChen.P1CoarseFirstCubeFallbackMargin
namespace ImbalancedChen.P1OriginalVariableFourthContinuation
noncomputable section
open scoped Classical BigOperators
open HistoricalThirdCoarse VariableEnvelope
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
#print axioms seedExponent_ancestor_four
end
end ImbalancedChen.P1OriginalVariableFourthContinuation

namespace ImbalancedChen.P1ActualVariableFifthProfiles
noncomputable section
open Filter Topology Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthContinuation
open P1CorrectedFifthDensityDictionary P1OriginalCoarseFifthResidual
open P1OriginalVariableFifthContinuation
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
#print axioms old4_exponent_on_fifth_cell
end
end ImbalancedChen.P1ActualVariableFifthProfiles
```

Next exact original inherited4 and exponent5 plus exponent5_on_selected_owner with OwnerEligibility. Keep variable and coarse namespaces distinct. No subsequent task until current receipt.
