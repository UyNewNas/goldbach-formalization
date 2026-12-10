import SeedAncestor
import ActualDomination

/-!
G3 S1 next necessary original consumer, SOURCE ONLY / UNCOMPILED.
Requires accepted SeedAncestor and compatible ActualDomination replay objects.
Original source blobs:
P1OriginalVariableFourthContinuation fde349120fa6a7a8e7a4ca6150bdbd5fdc85beaa
P1CorrectedFifthCausalTupleDictionary 1bbd01ad874e9d2bfeab2ced9669ebdab18972ad
P1ActualVariableFifthProfiles d6b1ad41c3bbecb951f918f070c8c974031d42f1
This is an isolated replay, not the original module build.
Do not import into the original full modules (duplicate declarations).
-/

namespace ImbalancedChen.P1OriginalVariableFourthContinuation
noncomputable section
open scoped Classical BigOperators
open HistoricalThirdCoarse VariableEnvelope
def exponent4 {ι : Type*} (e chi : ℝ) (m : ℕ) (omega N : ℝ) (rows : Finset ι)
    (eligible : ι → (Fin 4 → ℝ) → Prop) (profile : ι → (Fin 4 → ℝ) → ℝ)
    (history : List ℕ) : ℝ :=
  if history.length = 4 then
    profile4 (seedExponent e chi m omega N history) rows eligible profile
      (primeHistoryLogCoordinates N 4 history)
  else seedExponent e chi m omega N history
end
end ImbalancedChen.P1OriginalVariableFourthContinuation

namespace ImbalancedChen.P1CorrectedFifthCausalTupleDictionary
noncomputable section
open scoped Classical BigOperators
open P1CorrectedFifthDensityDictionary
def tupleHistory (p : Fin 5 → ℕ) : List ℕ := (List.ofFn p).reverse

theorem primeHistoryTuple_tupleHistory (p : Fin 5 → ℕ) :
    primeHistoryTuple 5 (tupleHistory p) = p := by
  apply List.ofFn_injective
  rw [primeHistoryTuple_ofFn (show (tupleHistory p).length = 5 by simp [tupleHistory])]
  simp only [tupleHistory, List.reverse_reverse]

theorem tupleHistory_log (N : ℕ) (p : Fin 5 → ℕ) :
    primeHistoryLogCoordinates (N : ℝ) 5 (tupleHistory p) = actualPrimeTupleLog N p := by
  rw [primeHistoryLogCoordinates_eq_actualPrimeTupleLog, primeHistoryTuple_tupleHistory]
#print axioms primeHistoryTuple_tupleHistory
#print axioms tupleHistory_log
end
end ImbalancedChen.P1CorrectedFifthCausalTupleDictionary

namespace ImbalancedChen.P1ActualVariableFifthProfiles
noncomputable section
open Filter Topology Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthContinuation
open P1CorrectedFifthDensityDictionary P1CorrectedFifthCausalTupleDictionary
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
