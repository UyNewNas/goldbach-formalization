import ImbalancedChen.P1Full87ActualTaggedCoefficient
import ImbalancedChen.P3BHistoricalThirdFallbackWitness

/-! Bind the historical fallback witness to the literal byte-bound Full87
coefficient. The saved, eleven-cell and later maxima are used only to
preserve the inherited fifth cap. -/
namespace ImbalancedChen.P3BOriginalFull87FallbackWitness

noncomputable section
open Classical Finset Set Part3 VariableEnvelope
open scoped BigOperators List
open P5OriginalCommonRefinedConstructor (OriginalData originalSeed old3)
open P1OriginalVariableFourthContinuation (finiteMax_seed_le)
open P1HistoricalFifthChangedParentFallbackReduction (oldFive original_seed_le_old_five)
open P1HistoricalFifthFiniteFallbackLateLedger (policy5 fifthExponent)
open P1HistoricalFifthFiniteFallbackArchivePreservation
  (firstCoord base_below_eq_old fifth_below_eq_old)
open P1HistoricalFifthFiniteFallbackLaterPreservation
  (parent5 savedCap complete6 afterLater applyLater splice6 splice6_through)
open P1SavedSixthFirstKeyBinding (actualSaved)
open P1Full87ActualFiniteEighth (policy parent6 selectedCap)
open P5Z.ActualCompactFallback (mediumSupport)
open P3BHistoricalThirdFallbackWitness (historical_word_outside_medium)
open P4AUpperTaggedParityCompiler
open private valid_of_prefix_tests from ImbalancedChen.P3BActualCompactFallbackMedium

private theorem keeps_cluster_prefix
    (delta : ℝ) (hdelta : 0 < delta) (n m N : ℕ) (d : OriginalData)
    (hN : (1:ℝ) ≤ N) (xs : List ℕ)
    (hPre : ∀ pre : List ℕ, pre ⊆ xs → pre.length ≤ xs.length →
      ordinaryRosserPrefixAdmissible false ((N:ℝ)^HistoricalThirdCoarse.initial d.e) pre ∧
      (pre.length = 1 → HistoricalThirdCoarse.firstStop d.e d.m N pre) ∧
      (0 < pre.length → firstCoord N pre ≤ mu) ∧
      (3 ≤ pre.length → ∀ j ∈ HistoricalThirdCoarse.cells d.e d.chi d.m,
        primeHistoryLogCoordinates (N:ℝ) 3 (rosserAncestor 3 pre) ∉
          logPrimeMeshCell 0 (19/96:ℝ) d.m j) ∧
      (P1HistoricalFifthFiniteFallbackPolicy.point N 8 pre 2 ≤ 1/100) ∧
      ∀ b, old3 d N b pre = true) :
    FirstExitValidSelection (policy delta n d m N true) [] true xs := by
  have hSeed (pre : List ℕ) (hmem : pre ⊆ xs) (hle : pre.length ≤ xs.length)
      (h3 : 3 ≤ pre.length) :
      originalSeed d N pre = HistoricalThirdCoarse.initial d.e := by
    have h := (hPre pre hmem hle).2.2.2.1 h3
    unfold originalSeed P1OriginalVariableFourthContinuation.seedExponent
      P1CoarseFirstCubeFallbackMargin.effectiveExponent
    exact if_neg (fun hs => by
      obtain ⟨j,hj,ht⟩ := hs.2
      exact h j hj ht)
  have hAnc (pre : List ℕ) (hmem : pre ⊆ xs) (hLen : pre.length ≤ xs.length) (j : ℕ) :
      rosserAncestor j pre ⊆ xs ∧ (rosserAncestor j pre).length ≤ xs.length := by
    refine ⟨fun p hp => hmem ((List.drop_sublist _ _).subset hp),?_⟩
    exact (List.drop_sublist _ _).length_le.trans hLen
  have hFifth (pre : List ℕ) (hmem : pre ⊆ xs) (hLen : pre.length ≤ xs.length)
      (h5 : pre.length = 5) :
      HistoricalThirdCoarse.initial d.e ≤ fifthExponent d m N true pre := by
    have ha : (rosserAncestor 4 pre).length = 4 := by rw [rosserAncestor_length,h5]; decide
    obtain ⟨hSub,hLe⟩ := hAnc pre hmem hLen 4
    have hSeed' := hSeed (rosserAncestor 4 pre) hSub hLe (by omega)
    have hx := (hPre pre hmem hLen).2.2.1 (by omega)
    rw [fifth_below_eq_old d m N true pre h5 hx,←hSeed']
    exact original_seed_le_old_five d N pre
  have hSixth (pre : List ℕ) (hmem : pre ⊆ xs) (hLen : pre.length ≤ xs.length)
      (h6 : pre.length = 6) :
      HistoricalThirdCoarse.initial d.e ≤ complete6 actualSaved d m N true pre := by
    have ha : (rosserAncestor 5 pre).length = 5 := by rw [rosserAncestor_length,h6]; decide
    obtain ⟨hSub,hLe⟩ := hAnc pre hmem hLen 5
    have hf : HistoricalThirdCoarse.initial d.e ≤ parent5 d m N true pre :=
      hFifth (rosserAncestor 5 pre) hSub hLe ha
    have hs : parent5 d m N true pre ≤ savedCap actualSaved d m N true pre :=
      finiteMax_seed_le _ _ _ _
    have h0 : savedCap actualSaved d m N true pre ≤ afterLater actualSaved d m N true pre 0 :=
      finiteMax_seed_le _ _ _ _
    have hMon (k : ℕ) : afterLater actualSaved d m N true pre 0 ≤
        afterLater actualSaved d m N true pre k := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        exact ih.trans (show _ ≤ applyLater k N _ pre from finiteMax_seed_le _ _ _ _)
    exact hf.trans (hs.trans (h0.trans (hMon 8)))
  apply valid_of_prefix_tests
  intro pre hmem hLen b
  cases b
  · obtain ⟨hAdm,_,hFirst,_,hSmall,hOld⟩ := hPre pre hmem hLen
    have hNone : selectedCap delta n N pre = none := by
      cases hs : selectedCap delta n (N:ℝ) pre with
      | none => rfl
      | some a =>
        obtain ⟨c,_,ht,_⟩ := P1Full87ActualFiniteEighth.selectedCap_some_spec hs
        have hc := P4AOriginalFull87StrictActionTrim.trim_subset_source c hdelta ht
        exact ((not_lt_of_ge hSmall) (P4AOriginalFull87SourceDictionary.source_basic hc).2.1).elim
    rw [P1Full87ActualFiniteEighth.no_action_inherits delta n d m N true false pre hNone]
    change splice6 d m N true (complete6 actualSaved d m N true) false pre = true
    by_cases h6 : pre.length ≤ 6
    · rw [splice6_through d m N true _ false pre h6]
      by_cases h4 : pre.length ≤ 4
      · have hb : P1HistoricalFifthFiniteFallbackSignedTree.base d m N true false pre = true := by
          by_cases ht : pre.length ≤ 2
          · rw [P1HistoricalFifthFiniteFallbackSignedTree.base_through_two d m N true false pre ht]
            exact hOld false
          · rw [base_below_eq_old d m N hN true false pre (hFirst (by omega))]
            exact hOld false
        simpa only [policy5,firstExitDepthSplicePolicy,if_pos h4,
          P1HistoricalFifthFiniteFallbackLateLedger.parent] using hb
      · let a := rosserAncestor 5 pre
        have ha : a.length = 5 := by
          rw [rosserAncestor_length,min_eq_left (show 5 ≤ pre.length by omega)]
        obtain ⟨hSub,hLe⟩ := hAnc pre hmem hLen 5
        have h := ordinaryRosserPrefixAdmissible_mono false pre
          (Real.rpow_le_rpow_of_exponent_le hN (hFifth a hSub hLe ha)) hAdm
        simp only [policy5,firstExitDepthSplicePolicy,if_neg h4,frozenParityRosserPolicy,ancestorFrozenPolicy]
        change ordinaryParityRosserPolicy false ((N:ℝ)^fifthExponent d m N true a) false pre = true
        change decide _ = true
        exact decide_eq_true h
    · let a := rosserAncestor 6 pre
      have ha : a.length = 6 := by
        rw [rosserAncestor_length,min_eq_left (show 6 ≤ pre.length by omega)]
      obtain ⟨hSub,hLe⟩ := hAnc pre hmem hLen 6
      have h := ordinaryRosserPrefixAdmissible_mono false pre
        (Real.rpow_le_rpow_of_exponent_le hN (hSixth a hSub hLe ha)) hAdm
      simp only [splice6,firstExitDepthSplicePolicy,if_neg h6,frozenParityRosserPolicy,ancestorFrozenPolicy]
      change ordinaryParityRosserPolicy false ((N:ℝ)^complete6 actualSaved d m N true a) false pre = true
      change decide _ = true
      exact decide_eq_true h
  · exact P1Full87ActualFiniteEighth.policy_even delta n d m N true pre

/-- The actual tagged Full87 coefficient retains a positive modulus
outside the frozen Medium support at arbitrarily large even targets.
The small-prime exponent range includes `ν β²` when `ν β < 1/1000`
and `β ≤ 1/64`. The actual tag and the chosen rounding width are used
without any hypothesis on their values at the witness. -/
theorem actual_full87_outside_medium
    (delta : ℝ) (hdelta : 0 < delta) (n m : ℕ) (d : OriginalData)
    (hm : 1 ≤ d.m) (he : (d.e:ℝ) ≤ 1/10000)
    (ω ell tau C : ℝ) (hω : ω ≤ 1/60000) (hell : 0 < ell) (hC : 0 < C)
    (D₀ : ℕ) :
    ∃ D : ℕ, D₀ < D ∧
      let N : ℕ := 2^D
      let w := (N:ℝ)^ω
      let z := (N:ℝ)^(19/96:ℝ)
      let L := (N:ℝ)^ell
      ∃ q ∈ P4AUpperTaggedBetaAttachment.support N N w z,
        q.primeFactorsList.length = 32768 ∧ (N:ℝ)^(5977/10000:ℝ) < (q:ℝ) ∧
        P1Full87ActualTaggedCoefficient.rho delta n d m N N w z tau L q = 1 ∧
        ¬mediumSupport C N q := by
  obtain ⟨D,hD,xs,hSub,hLen,hSize,hOut,hPre⟩ := historical_word_outside_medium
    d.e d.chi d.omega ω C he hω hC d.m hm D₀
  let N : ℕ := 2^D
  let w := (N:ℝ)^ω
  let z := (N:ℝ)^(19/96:ℝ)
  let L := (N:ℝ)^ell
  let keep := P1Full87ActualCompilerReads.keep delta n d m N
  let tag := P1Full87ActualCompilerReads.tag delta n d m N
  have hN : 1 < N := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : D ≠ 0)
  have hNR : (1:ℝ) < N := by exact_mod_cast hN
  have hKeep := keeps_cluster_prefix delta hdelta n m N d hNR.le xs hPre
  have hRaw : xs.prod ∈ rawSupport keep N N w z := by
    change xs.prod ∈ firstExitRetainedModuli (oddFirstExitPolicy keep) (roughPrimeUniverse N N w z)
    have hpol : oddFirstExitPolicy keep = policy delta n d m N true := by
      funext b pre
      cases b
      · rfl
      · exact (P1Full87ActualFiniteEighth.policy_even delta n d m N true pre).symm
    rw [hpol]
    exact (mem_firstExitRetainedModuli_iff_validSelection _ _ _).mpr ⟨xs,hSub,hKeep,rfl⟩
  have hLen' : xs.length = 32768 := hLen
  have hEven : Even xs.length := by rw [hLen']; decide
  obtain ⟨hCar,hLenQ,hVal⟩ := P3BHistoricalThirdFallbackWitness.rho_one_of_even_raw_word
    N N w z tau L (Real.one_lt_rpow hNR hell) keep tag xs hSub hEven hRaw
  exact ⟨D,hD,xs.prod,hCar,hLenQ.trans hLen',hSize,hVal,hOut⟩

end
end ImbalancedChen.P3BOriginalFull87FallbackWitness
