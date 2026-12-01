import ImbalancedChen.P1OriginalFourthAdmittedHistoryPrimeTuples
import ImbalancedChen.P1OriginalCoarseFourthJointGeometry
import ImbalancedChen.P1OriginalVariableFourthContinuation

/-!
The same cofinal historical lookup gives the original fourth admitted
prime tuples and the genuine frozen fourth profile at those histories.
The target-dependent prime test, first stop, and all three cubic tests
remain in the actual original source.
-/
namespace ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh

noncomputable section
open Set HistoricalThirdCoarse VariableEnvelope
open scoped Classical
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalVariableFourthContinuation (seedExponent frozenLevel_eq_rpow_seed
  producerEligible producerLevel4 producerProfile4 level4)
open HistoricalThirdCoarse.P1OriginalFourth (history3 history4 history4_log valid_fourth_iff)
open P1OriginalFifthGrid400RefinedFullBoxCover (refinedMesh)

private theorem actual_historical_fourth_seed
    (e chi : ℝ) (m : ℕ) (omega : ℝ) (N : ℕ) (hN : 1 < N) (p : Fin 4 → ℕ)
    (hraw : rawLevel e chi m omega (N : ℝ) [p 2, p 1, p 0] =
      (N : ℝ)^exponent e chi m (prefix3 (actualPrimeTupleLog N p))) :
    seedExponent e chi m omega (N : ℝ) (history4 p) =
      exponent e chi m (prefix3 (actualPrimeTupleLog N p)) := by
  have hh : rosserAncestor 3 (history4 p) = [p 2, p 1, p 0] := by rfl
  have hr : frozenLevel e chi m omega (N : ℝ) (history4 p) =
      (N : ℝ)^exponent e chi m (prefix3 (actualPrimeTupleLog N p)) := by
    unfold frozenLevel
    rw [hh]
    exact hraw
  rw [frozenLevel_eq_rpow_seed] at hr
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  exact le_antisymm ((Real.rpow_le_rpow_left_iff hNr).mp hr.le)
    ((Real.rpow_le_rpow_left_iff hNr).mp hr.ge)

/-- On every original prefix trim, the literal rank-four admitted tuple
has exactly the fourth producer level used in the archived Suzuki kernel. -/
theorem exists_first1500_original_fourth_prime_source (δ : ℝ) (hδ : 0 < δ)
    (e : ℝ) (he : 0 < e) (he0 : e < commonE0 δ)
    (chi : ℝ) (hchi : 0 < chi) (hchie : chi ≤ e / 20) (mMin qMin : ℕ) :
    ∃ q₀ : ℕ, qMin ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      mMin ≤ refinedMesh q ∧ ∀ raw ∈ originalFourthWireRows.take 1500,
      ∀ (N cap : ℕ), 1 < N → (N : ℝ)^(19 / 96 : ℝ) ≤ cap →
      ∀ omega : ℝ, omega ≤ 3 / 200 → ∀ p : Fin 4 → ℕ,
        p ∈ actualPrimeBoxTuples N (fun _ => (0 : ℝ)) (fun _ => (19 / 96 : ℝ)) →
        actualPrimeTupleLog N p ∈ trimmedBox raw.toProducerRow δ →
        let m := refinedMesh q
        let t := actualPrimeTupleLog N p
        let seed := exponent e chi m (prefix3 t)
        p ∈ firstExitAdmittedTuples 4 (policy e chi m omega (N : ℝ))
          (roughPrimeUniverse N cap 0 ((N : ℝ)^(19 / 96 : ℝ))) ∧
        seedExponent e chi m omega (N : ℝ) (history4 p) = seed ∧
        producerLevel4 e chi m omega (N : ℝ) originalRows4 originalAdmission4 (history4 p) =
          (N : ℝ)^producerProfile4 e originalRows4 originalAdmission4 seed t := by
  obtain ⟨q₀, hqmin, hq⟩ := exists_first1500_actual_refined_third_policy δ hδ e he he0
    chi hchi hchie mMin qMin
  refine ⟨q₀, hqmin, fun q hqq => ⟨(hq q hqq).1, ?_⟩⟩
  intro raw hraw N cap hN hcap omega hω p hPrimeBox ht
  let m := refinedMesh q
  let t := actualPrimeTupleLog N p
  let seed := exponent e chi m (prefix3 t)
  have hp := mem_actualPrimeBoxTuples_iff.mp hPrimeBox
  have hPrime (i : Fin 4) : Nat.Prime (p i) := (hp i).1
  have hpos (i : Fin 4) : 0 < p i := (hPrime i).pos
  obtain ⟨_, hStop, hRaw, hThird⟩ := (hq q hqq).2 raw hraw N hN omega hω p hPrime ht
  have hg := originalAdmission4_geometry _ (P1OriginalFourthManifestDirectGeometry.firstManifest_prefix_admitted.2 raw hraw)
  have hBox := trimmedBox_subset _ hδ.le ht
  have hTop : t 0 ≤ (39 / 200 : ℝ) := by
    have hcast : (raw.toProducerRow.upper 0 : ℝ) ≤ ((39 / 200 : ℚ) : ℝ) :=
      (Rat.cast_le (K := ℝ)).mpr hg.2.2.2.2.2.1
    exact (hBox.2 0).trans (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hcast)
  have htStrict : StrictAnti t := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    linarith [trimmed_adjacent raw.toProducerRow hg δ t ht i]
  have hpStrict := (actualPrimeTupleLog_strictAnti_iff hN p hpos).mp htStrict
  have hOld : 3 * t 0 < initial e := by
    have hSmall := (commonE0_bounds he0).2.2.2
    dsimp only [initial, extendedDistributionCap]
    linarith
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hPc : (N : ℝ)^(3 * t 0) = (p 0 : ℝ)^3 := by
    rw [mul_comm, Real.rpow_mul (zero_lt_one.trans hNr).le,
      show (N : ℝ)^(t 0) = (p 0 : ℝ) from actualPrimeTupleLog_rpow hN p hpos 0]
    norm_num
  have hOldPow : (p 0 : ℝ)^3 < (N : ℝ)^initial e := by
    rw [← hPc]
    exact (Real.rpow_lt_rpow_left_iff hNr).mpr hOld
  have hThirdCube := (policy_third_iff e chi m omega (N : ℝ)
    (p 0) (p 1) (p 2) (hpos 2) (hpStrict (by decide : (1 : Fin 4) < 2))
    (hpStrict (by decide : (0 : Fin 4) < 1))).mp hThird
  have hHist : history3 p = [p 2, p 1, p 0] := rfl
  have hv : FirstExitValidSelection (policy e chi m omega (N : ℝ)) [] true (List.ofFn p) := by
    apply (valid_fourth_iff e chi m omega (N : ℝ) p hpos hpStrict).mpr
    rw [hHist]
    exact ⟨hOldPow, hStop, hThirdCube⟩
  have hAdm : p ∈ firstExitAdmittedTuples 4 (policy e chi m omega (N : ℝ))
      (roughPrimeUniverse N cap 0 ((N : ℝ)^(19 / 96 : ℝ))) := by
    apply (mem_actualPrimeAdmittedTuples_iff_of_cutoff_le_cap 4 _ N cap 0
      ((N : ℝ)^(19 / 96 : ℝ)) hcap p).mpr
    exact ⟨hpStrict, fun i => ⟨(hp i).1, (hp i).2.1, Nat.cast_nonneg _, (hp i).2.2.2⟩, hv⟩
  have hs := actual_historical_fourth_seed e chi m omega N hN p hRaw
  refine ⟨hAdm, hs, ?_⟩
  unfold producerLevel4 level4 P1OriginalVariableFourthContinuation.exponent4
  dsimp only [m] at hs
  simp only [if_pos (show (history4 p).length = 4 by rfl), hs, history4_log, producerProfile4]

end
end ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh
