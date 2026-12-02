import ImbalancedChen.P5OriginalSourceBankRestoredSupport
import ImbalancedChen.P5OriginalRestorePickWalls
import ImbalancedChen.P5OriginalRestoredTraceStability

/-! F075: actual rounding loss for the literal source-bank restored policy.
The finite walls combine the existing compact trace, the actual m800
source selection, and all frozen ordinary Rosser product/cube gates.
All wall and raw-support premises are discharged for that same policy.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical BigOperators List
open P2PhysicalIncomingPrefixCells P2LowerCapPlanIntegerRetention
open P2LowerFiniteCellRounding P2LowerCanonicalRetainedTrace
open P2OriginalLowerCompactStartCapConstructor P2OriginalLowerWholeBoxBranchSelect
open P2OriginalLowerSelectedCapConstructor (BranchTable)
open P5OriginalStartsCommonBetaCount

/-- A finite witness that the fourth ancestor exists. The type is empty
below rank four, so no artificial source-selection wall is added there. -/
private abbrev FourthRankIndex (r : ℕ) := {i : Fin (r + 1) // i.val = 4}

private theorem fourthRankIndex_ge {r : ℕ} (i : FourthRankIndex r) : 4 ≤ r := by
  have hi := i.1.isLt
  have he := i.2
  omega

private abbrev SourceBankRoundingWallIndex (r m : ℕ) :=
  Fin (compactPolicyWallCount r m) ⊕
    ((FourthRankIndex r × Fin (Fintype.card SourcePickWallIndex)) ⊕
      Fin (Fintype.card (RestoredRosserWallIndex r sourceBankCaps)))

private def sourceBankRoundingWallEnum (r m : ℕ) :=
  Fintype.equivFin (SourceBankRoundingWallIndex r m)

private def sourceBankWallLinear {r m : ℕ} :
    SourceBankRoundingWallIndex r m → (Fin r → ℝ) →L[ℝ] ℝ
  | .inl j => compactPolicyWallForms r m j
  | .inr (.inl (i, j)) => sourcePickForms (fourthRankIndex_ge i) j
  | .inr (.inr j) => restoredRosserForms r sourceBankCaps j

private def sourceBankWallHeight {r m : ℕ} (P : CapPlan 5 m) (a b seed : ℝ) :
    SourceBankRoundingWallIndex r m → ℝ
  | .inl j => compactPolicyWallHeights P a b seed j
  | .inr (.inl (_, j)) => sourcePickHeights j
  | .inr (.inr j) => restoredRosserHeights r sourceBankCaps j

/-- The entire finite family is fixed before the target integer. -/
abbrev sourceBankRoundingWallCount (r m : ℕ) : ℕ :=
  Fintype.card (SourceBankRoundingWallIndex r m)

def sourceBankRoundingForms (r m : ℕ) :
    Fin (sourceBankRoundingWallCount r m) → (Fin r → ℝ) →L[ℝ] ℝ :=
  fun j => sourceBankWallLinear ((sourceBankRoundingWallEnum r m).symm j)

def sourceBankRoundingHeightsOfTable {m : ℕ} (S : CompactStart) (table : BranchTable m) (rho : ℝ) (r : ℕ) : Fin (sourceBankRoundingWallCount r m) → ℝ :=
  fun j => sourceBankWallHeight (compactPlan S table rho)
    (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho)
    ((sourceBankRoundingWallEnum r m).symm j)

def sourceBankRoundingHeights {m : ℕ} (S : CompactStart) (bank : CandidateBank m)
    (buffer : ℚ) (rho : ℝ) (r : ℕ) : Fin (sourceBankRoundingWallCount r m) → ℝ :=
  fun j => sourceBankWallHeight (boxedPlan S (select S bank buffer) buffer rho)
    (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho)
    ((sourceBankRoundingWallEnum r m).symm j)

theorem sourceBankRoundingForms_ne_zero (r m : ℕ)
    (j : Fin (sourceBankRoundingWallCount r m)) : sourceBankRoundingForms r m j ≠ 0 := by
  have h (i : SourceBankRoundingWallIndex r m) : sourceBankWallLinear i ≠ 0 := by
    rcases i with i | i
    · exact compactPolicyWallForms_ne_zero i
    · rcases i with ⟨i, j⟩ | j
      · exact sourcePickForms_ne_zero (fourthRankIndex_ge i) j
      · exact restoredRosserForms_ne_zero r sourceBankCaps j
  exact h ((sourceBankRoundingWallEnum r m).symm j)

private theorem sourceBank_wall_avoidance {r m : ℕ}
    (S : CompactStart) (table : BranchTable m) (rho delta : ℝ)
    (x : Fin r → ℝ)
    (haway : x ∉ primeAffineWallStrip (sourceBankRoundingForms r m)
      (sourceBankRoundingHeightsOfTable S table rho r) delta) :
    (x ∉ primeAffineWallStrip (compactPolicyWallForms r m)
      (compactPolicyWallHeights (compactPlan S table rho)
        (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho)) delta) ∧
    (∀ hr : 4 ≤ r,
      x ∉ primeAffineWallStrip (sourcePickForms hr) sourcePickHeights delta) ∧
    (x ∉ primeAffineWallStrip (restoredRosserForms r sourceBankCaps)
      (restoredRosserHeights r sourceBankCaps) delta) := by
  have hn (i : SourceBankRoundingWallIndex r m) :
      ¬ |sourceBankWallLinear i x -
        sourceBankWallHeight (compactPlan S table rho)
          (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) i| ≤ delta := by
    intro hi
    apply haway
    refine ⟨sourceBankRoundingWallEnum r m i, ?_⟩
    simpa only [sourceBankRoundingForms, sourceBankRoundingHeightsOfTable,
      Equiv.symm_apply_apply] using hi
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    exact hn (.inl j) hj
  · intro hr
    rintro ⟨j, hj⟩
    let i : FourthRankIndex r := ⟨⟨4, Nat.lt_succ_of_le hr⟩, rfl⟩
    exact hn (.inr (.inl (i, j))) hj
  · rintro ⟨j, hj⟩
    exact hn (.inr (.inr j)) hj

private theorem rounding_tuple_log_eq_history (N r d : ℕ) :
    actualPrimeTupleLog N (roundingDivisorTuple r d) =
      primeHistoryLogCoordinates (N : ℝ) r d.primeFactorsList := rfl

private theorem rounding_tuple_log_word {N r d : ℕ}
    (hr : roundingDivisorRank d = r) :
    List.ofFn (actualPrimeTupleLog N (roundingDivisorTuple r d)) =
      physicalWord N d.primeFactorsList := by
  change List.ofFn ((coordinate N) ∘ roundingDivisorTuple r d) = _
  rw [← List.map_ofFn, roundingDivisorTuple_word hr]
  rfl

/-- A changed rounded coefficient for the actual restored policy lies
on one of its fixed walls. There is no residual policy-stability premise. -/
theorem sourceBank_rounding_difference_in_wall_of_table {r m N cap d : ℕ}
    (S : CompactStart) (table : BranchTable m)
    (rho alpha tau delta : ℝ) (hrMax : rho ≤ 1 / 2500)
    (hN : 2 ≤ N) (ht : 0 < tau) (hwidth : ((r : ℝ) + 6) * tau ≤ delta)
    (hd : d ∈ «universe» N cap ((N : ℝ) ^ alpha) (cutoffH N))
    (hrd : roundingDivisorRank d = r)
    (hbad : coefficient (sourceBankRestoredPolicyFromTable S table rho N)
      N cap ((N : ℝ) ^ alpha) (cutoffH N) tau d ≠
        raw (sourceBankRestoredPolicyFromTable S table rho N)
          N cap ((N : ℝ) ^ alpha) (cutoffH N) d) :
    actualPrimeTupleLog N (roundingDivisorTuple r d) ∈
      primeAffineWallStrip (sourceBankRoundingForms r m)
        (sourceBankRoundingHeightsOfTable S table rho r) delta := by
  obtain ⟨e, he, hl, hopp⟩ :=
    rounding_difference_has_mixed_witness _ N cap _ _ tau hd hbad
  have hre : roundingDivisorRank e = r := (rounding_label_rank_eq hl).symm.trans hrd
  have hlenD : d.primeFactorsList.length = r := by
    change d.primeFactorsList.reverse.length = r at hrd
    simpa only [List.length_reverse] using hrd
  have hlenE : e.primeFactorsList.length = r := by
    change e.primeFactorsList.reverse.length = r at hre
    simpa only [List.length_reverse] using hre
  let x : Fin r → ℝ := actualPrimeTupleLog N (roundingDivisorTuple r d)
  let y : Fin r → ℝ := actualPrimeTupleLog N (roundingDivisorTuple r e)
  have hclose : ∀ i, |x i - y i| ≤ tau :=
    fun i => rounding_same_label_close ht hrd hre hl i
  have hNr : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hmargin : 2 * (19 / 125 : ℝ) < baselineCap rho := by
    norm_num [baselineCap]
    linarith
  have hfx : ∀ i, 2 * x i < baselineCap rho := fun i =>
    P2LowerIntegerRetainedSupport.actual_prime_initial_square hNr _ (19 / 125)
      (baselineCap rho) hmargin (roundingDivisorTuple_mem_carrier _ _ hd hrd i)
  have hfy : ∀ i, 2 * y i < baselineCap rho := fun i =>
    P2LowerIntegerRetainedSupport.actual_prime_initial_square hNr _ (19 / 125)
      (baselineCap rho) hmargin (roundingDivisorTuple_mem_carrier _ _ he hre i)
  by_contra hwall
  obtain ⟨hcompact, hpickAway, hrosser⟩ :=
    sourceBank_wall_avoidance S table rho delta x hwall
  let P := compactPlan S table rho
  let old := retainEven P (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
  let pick := restoreFamilyPick sourceBank
    (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))
  let Q := restoreFamilyLevel sourceBank
    (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))
    (fun box (_ : List ℕ) => (N : ℝ) ^ (qCap box (winningCode box) : ℝ))
  have hOld : ∀ k, k ≤ r →
      old (d.primeFactorsList.drop k) = old (e.primeFactorsList.drop k) := by
    intro k hk
    have hh := compact_prefix_acceptance_stable P (S.epsilon : ℝ)
      (startCutoff S.start : ℝ) (baselineCap rho) tau delta
      (Rat.cast_lt.mpr S.epsilon_lt_start) ht x y hclose hfx hfy hwidth hcompact
      (r - k) (Nat.sub_le r k)
    have hdx : List.ofFn x = physicalWord N d.primeFactorsList := rounding_tuple_log_word hrd
    have hey : List.ofFn y = physicalWord N e.primeFactorsList := rounding_tuple_log_word hre
    rw [hdx, hey] at hh
    simpa only [old, retainEven, integerTrace, physicalWord,
      List.reverse_drop, List.map_take, hlenD, hlenE] using hh
  have hwidthPick : 6 * tau ≤ delta := by
    have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hr0 ht.le]
  have hwidthRosser : ((r : ℝ) + 3) * tau ≤ delta := by
    nlinarith
  have hpq (hr : 4 ≤ r) :
      pick (rosserAncestor 4 d.primeFactorsList) = pick (rosserAncestor 4 e.primeFactorsList) ∧
      Q (rosserAncestor 4 d.primeFactorsList) = Q (rosserAncestor 4 e.primeFactorsList) := by
    exact sourceBank_ancestor_pick_level_stable hr N d.primeFactorsList e.primeFactorsList
      hlenD hlenE tau delta ht.le hclose hwidthPick (hpickAway hr)
  apply hopp
  exact restored_raw_support_stable_of_finite_walls hNr old pick Q sourceBankCaps
    ((N : ℝ) ^ alpha) (cutoffH N) tau delta ht.le hwidthRosser hd he hlenD hlenE
    hclose hOld (fun hr => (hpq hr).1) (fun hr => (hpq hr).2)
    (fun _ hf => sourceBank_level_range_of_restoreFlag N old
      (rosserAncestor 4 d.primeFactorsList) hf) hrosser

/-- The actual source-bank restored rounding loss is arbitrarily small.
The mesh is chosen before the target, uniformly over enumeration caps. -/
theorem exists_sourceBank_restored_roundingLoss_lt_of_table {m : ℕ}
    (S : CompactStart) (table : BranchTable m)
    (rho alpha eta : ℝ) (hr : 0 ≤ rho) (hrMax : rho ≤ 1 / 2500)
    (ha : 0 < alpha) (haw : alpha < 19 / 125) (heta : 0 < eta) :
    ∃ tau0 : ℝ, 0 < tau0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N → ∀ cap : ℕ, ∀ tau : ℝ, 0 < tau → tau ≤ tau0 →
        roundingLoss (sourceBankRestoredPolicyFromTable S table rho N)
          N cap ((N : ℝ) ^ alpha) (cutoffH N) tau < eta := by
  apply exists_policy_roundingLoss_lt_of_affine_walls
    (sourceBankRestoredPolicyFromTable S table rho) alpha (19 / 125) eta
    (fun r => sourceBankRoundingWallCount r m) (fun r => sourceBankRoundingForms r m)
    (sourceBankRoundingHeightsOfTable S table rho) ha haw heta
    (fun r j => sourceBankRoundingForms_ne_zero r m j)
  · intro N hN cap d hd
    have hNr : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    exact sourceBank_restored_raw_modulus_le_topCap_of_table S table rho hr hrMax hNr cap _ hd
  · intro r N cap tau delta d hN ht hw hd hrd hbad
    exact sourceBank_rounding_difference_in_wall_of_table S table rho alpha tau delta
      hrMax hN ht hw hd hrd hbad

/-- The same actual restored loss is paid at the original singular-series
scale. No numerical replay or separate stability hypothesis is used. -/
theorem exists_sourceBank_restored_roundingLoss_paid_of_table {m : ℕ}
    (S : CompactStart) (table : BranchTable m)
    (rho alpha delta : ℝ) (hr : 0 ≤ rho) (hrMax : rho ≤ 1 / 2500)
    (ha : 0 < alpha) (haw : alpha < 19 / 125) (hd : 0 < delta) :
    ∃ tau0 : ℝ, 0 < tau0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N → Even N → ∀ cap : ℕ, (N : ℝ) ^ alpha ≤ (cap : ℝ) →
        ∀ tau : ℝ, 0 < tau → tau ≤ tau0 →
          actualSmallEulerProduct N cap ((N : ℝ) ^ alpha) *
            roundingLoss (sourceBankRestoredPolicyFromTable S table rho N)
              N cap ((N : ℝ) ^ alpha) (cutoffH N) tau ≤
            delta * singularSeries N / Real.log (N : ℝ) := by
  apply exists_policy_roundingLoss_paid_of_affine_walls
    (sourceBankRestoredPolicyFromTable S table rho) alpha (19 / 125) delta
    (fun r => sourceBankRoundingWallCount r m) (fun r => sourceBankRoundingForms r m)
    (sourceBankRoundingHeightsOfTable S table rho) ha haw hd
    (fun r j => sourceBankRoundingForms_ne_zero r m j)
  · intro N hN cap d hd
    have hNr : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    exact sourceBank_restored_raw_modulus_le_topCap_of_table S table rho hr hrMax hNr cap _ hd
  · intro r N cap tau width d hN ht hw hd hrd hbad
    exact sourceBank_rounding_difference_in_wall_of_table S table rho alpha tau width
      hrMax hN ht hw hd hrd hbad


/-- Compatibility with the existing boxed tent selection. -/
theorem sourceBank_rounding_difference_in_wall {r m N cap d : ℕ}
    (S : CompactStart) (bank : CandidateBank m) (buffer : ℚ)
    (rho alpha tau delta : ℝ) (hrMax : rho ≤ 1 / 2500)
    (hN : 2 ≤ N) (ht : 0 < tau) (hwidth : ((r : ℝ) + 6) * tau ≤ delta)
    (hd : d ∈ «universe» N cap ((N : ℝ) ^ alpha) (cutoffH N))
    (hrd : roundingDivisorRank d = r)
    (hbad : coefficient (sourceBankRestoredPolicy S bank buffer rho N)
      N cap ((N : ℝ) ^ alpha) (cutoffH N) tau d ≠
        raw (sourceBankRestoredPolicy S bank buffer rho N)
          N cap ((N : ℝ) ^ alpha) (cutoffH N) d) :
    actualPrimeTupleLog N (roundingDivisorTuple r d) ∈
      primeAffineWallStrip (sourceBankRoundingForms r m)
        (sourceBankRoundingHeights S bank buffer rho r) delta := by
  exact sourceBank_rounding_difference_in_wall_of_table S (boxedTable S (select S bank buffer) buffer) rho alpha tau delta hrMax hN ht hwidth hd hrd hbad


/-- Compatibility with the existing boxed tent selection. -/
theorem exists_sourceBank_restored_roundingLoss_lt {m : ℕ}
    (S : CompactStart) (bank : CandidateBank m) (buffer : ℚ)
    (rho alpha eta : ℝ) (hr : 0 ≤ rho) (hrMax : rho ≤ 1 / 2500)
    (ha : 0 < alpha) (haw : alpha < 19 / 125) (heta : 0 < eta) :
    ∃ tau0 : ℝ, 0 < tau0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N → ∀ cap : ℕ, ∀ tau : ℝ, 0 < tau → tau ≤ tau0 →
        roundingLoss (sourceBankRestoredPolicy S bank buffer rho N)
          N cap ((N : ℝ) ^ alpha) (cutoffH N) tau < eta := by
  exact exists_sourceBank_restored_roundingLoss_lt_of_table S (boxedTable S (select S bank buffer) buffer) rho alpha eta hr hrMax ha haw heta


/-- Compatibility with the existing boxed tent selection. -/
theorem exists_sourceBank_restored_roundingLoss_paid {m : ℕ}
    (S : CompactStart) (bank : CandidateBank m) (buffer : ℚ)
    (rho alpha delta : ℝ) (hr : 0 ≤ rho) (hrMax : rho ≤ 1 / 2500)
    (ha : 0 < alpha) (haw : alpha < 19 / 125) (hd : 0 < delta) :
    ∃ tau0 : ℝ, 0 < tau0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N → Even N → ∀ cap : ℕ, (N : ℝ) ^ alpha ≤ (cap : ℝ) →
        ∀ tau : ℝ, 0 < tau → tau ≤ tau0 →
          actualSmallEulerProduct N cap ((N : ℝ) ^ alpha) *
            roundingLoss (sourceBankRestoredPolicy S bank buffer rho N)
              N cap ((N : ℝ) ^ alpha) (cutoffH N) tau ≤
            delta * singularSeries N / Real.log (N : ℝ) := by
  exact exists_sourceBank_restored_roundingLoss_paid_of_table S (boxedTable S (select S bank buffer) buffer) rho alpha delta hr hrMax ha haw hd

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
