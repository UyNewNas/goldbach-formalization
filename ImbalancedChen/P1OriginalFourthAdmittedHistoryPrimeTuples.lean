import ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh

/-!
On the trimmed original physical rows, the inherited Gamma selected by
the mesh is exactly the rough-activated level used by the original
chronological third test. The genuine first stop and both strict
arithmetic cubes are preserved for the same primes.
-/
namespace ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh

noncomputable section
open Set HistoricalThirdCoarse
open scoped Classical
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalFifthGrid400RefinedFullBoxCover (refinedMesh)

private theorem third_history_log (N : ℕ) (p : Fin 4 → ℕ) :
    primeHistoryLogCoordinates (N : ℝ) 3 [p 2, p 1, p 0] = prefix3 (actualPrimeTupleLog N p) := by
  funext i
  fin_cases i <;> simp [prefix3, actualPrimeTupleLog, primeHistoryLogCoordinates, primeHistoryTuple]

/-- This is the original policy at the original tuple, including the
strict third test and the half-open first-label stop. -/
theorem exists_first1500_actual_refined_third_policy (δ : ℝ) (hδ : 0 < δ)
    (e : ℝ) (he : 0 < e) (he0 : e < commonE0 δ)
    (chi : ℝ) (hchi : 0 < chi) (hchie : chi ≤ e / 20) (mMin qMin : ℕ) :
    ∃ q₀ : ℕ, qMin ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      mMin ≤ refinedMesh q ∧ ∀ raw ∈ originalFourthWireRows.take 1500,
      ∀ (N : ℕ), 1 < N → ∀ omega : ℝ, omega ≤ 3 / 200 →
      ∀ p : Fin 4 → ℕ, (∀ i, Nat.Prime (p i)) →
      actualPrimeTupleLog N p ∈ trimmedBox raw.toProducerRow δ →
        let m := refinedMesh q
        let t := actualPrimeTupleLog N p
        let pre := [p 2, p 1, p 0]
        active omega (N : ℝ) pre ∧
          firstStop e m (N : ℝ) [p 0] ∧
          rawLevel e chi m omega (N : ℝ) pre = (N : ℝ)^exponent e chi m (prefix3 t) ∧
          policy e chi m omega (N : ℝ) false pre = true := by
  obtain ⟨q₀, hqₘ, hq⟩ := exists_first1500_actual_refined_mesh δ hδ e he he0 chi hchi hchie mMin qMin
  refine ⟨q₀, hqₘ, fun q hq' => ⟨(hq q hq').1, ?_⟩⟩
  intro raw hraw N hN omega hω p hp ht
  let t := actualPrimeTupleLog N p
  let m := refinedMesh q
  let pre := [p 2, p 1, p 0]
  let cap := exponent e chi m (prefix3 t)
  obtain ⟨j, hj, hcell, hFirst, hThird, _, _, _⟩ := (hq q hq').2 raw hraw t ht
  have hHist := third_history_log N p
  have hCell : primeHistoryLogCoordinates (N : ℝ) 3 pre ∈ logPrimeMeshCell 0 (19 / 96) m j := by
    rw [hHist]
    exact hcell
  have ha := P1OriginalFourthManifestDirectGeometry.firstManifest_prefix_admitted.2 raw hraw
  have hg := originalAdmission4_geometry _ ha
  have hb := trimmedBox_subset _ hδ.le ht
  have hOrder := raw.toProducerRow.ordered hg t hb
  have ht3 : (3 / 200 : ℝ) ≤ t 3 := by
    apply le_trans _ (hb.1 3)
    have hcast : ((3 / 200 : ℚ) : ℝ) ≤ (raw.toProducerRow.lower 3 : ℝ) :=
      (Rat.cast_le (K := ℝ)).mpr hg.2.2.2.2.1
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hcast
  have hpos : ∀ i, 0 < p i := fun i => (hp i).pos
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hNr
  have hPow (i : Fin 4) : (N : ℝ)^t i = (p i : ℝ) :=
    actualPrimeTupleLog_rpow hN p hpos i
  have hRough : (N : ℝ)^omega ≤ (p 2 : ℝ) := by
    rw [← hPow 2]
    exact Real.rpow_le_rpow_of_exponent_le hNr.le (hω.trans (ht3.trans hOrder.2.2))
  have hAct : active omega (N : ℝ) pre := (active_triple _ _ _ _ _).mpr hRough
  have hLvl : rawLevel e chi m omega (N : ℝ) pre = (N : ℝ)^cap := by
    unfold rawLevel cap
    rw [if_pos hAct, hHist]
  have htStrict : StrictAnti t := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    linarith [trimmed_adjacent raw.toProducerRow hg δ t ht i]
  have hpStrict : StrictAnti p := (actualPrimeTupleLog_strictAnti_iff hN p hpos).mp htStrict
  have hCube (i : Fin 4) : (N : ℝ)^(3 * t i) = (p i : ℝ)^3 := by
    rw [mul_comm, Real.rpow_mul hN0.le, hPow]
    norm_num
  have hProduct : (N : ℝ)^(oldCube.eval t) = (p 0 : ℝ) * p 1 * (p 2 : ℝ)^3 := by
    rw [oldCube_eval, Real.rpow_add hN0, Real.rpow_add hN0, hPow, hPow, hCube]
  refine ⟨hAct, firstStop_of_triple_cell _ _ _ _ _ _ _ _ hj hCell, hLvl, ?_⟩
  apply (policy_third_iff e chi m omega (N : ℝ) (p 0) (p 1) (p 2) (hpos 2)
    (hpStrict (by decide : (1 : Fin 4) < 2)) (hpStrict (by decide : (0 : Fin 4) < 1))).mpr
  rw [hLvl, ← hCube 0, ← hProduct]
  exact ⟨(Real.rpow_lt_rpow_left_iff hNr).mpr hFirst, (Real.rpow_lt_rpow_left_iff hNr).mpr hThird⟩

end
end ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh
