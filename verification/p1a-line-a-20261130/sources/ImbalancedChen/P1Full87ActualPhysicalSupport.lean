import ImbalancedChen.P1Full87ActualFiniteEighth
import ImbalancedChen.P5ActualCommonRefinedRange

/-!
Support for the same actual Full87 policy with finite eighth caps used by
P1Full87ActualPhysicalGain.exists_positive_presieve_source_gain.
The saved, eleven-cell and later sixth actions retain their original
eligibility guards. Both the ideal and the finite above-mu parent flags
are covered; the eighth cap read is finite in both cases.

Frozen manuscript: b09e5791235ea2249ebc100db9d728251b276efa,
coefficient-appendix.tex (complete carrier and theta-star), and
sieve-appendix.tex, sv:finite-realization, especially the support
inflation paragraph. This proves the raw 299/500 ceiling and the signed
small/rough attachment's 599/1000 ceiling. It does not identify that
attachment with a further box-compiled coefficient or prove signed PP.
-/
namespace ImbalancedChen.P1Full87ActualPhysicalSupport
noncomputable section
open scoped Classical BigOperators
open P5OriginalCommonRefinedConstructor (OriginalData)
open P1HistoricalFifthFiniteFallbackPolicy
  (finiteFive_le_ideal finitePolicy5_implies_ideal_common)
open P1HistoricalFifthFiniteFallbackLateLedger
  (fifthExponent policy5 finite_policy5_exact ideal_policy5_exact)
open P1HistoricalFifthFiniteFallbackLaterPreservation
  (parent5 savedCap elevenCap afterLater complete6 applyLater splice6 completePolicy6)
open P1SavedSixthFirstKeyBinding (actualSaved)
open P1Full87ActualFiniteEighth (parent6 policy selectedCap)
open P1OriginalVariableFourthContinuation (finiteMax_le)

/-- All actual sixth candidates fit the original root ceiling.
The length condition is used only to bind the real fifth ancestor. -/
private theorem complete6_le_theta (d : OriginalData) (he : 0 ≤ d.e)
    (m : ℕ) (N : ℝ) (finite : Bool) (pre : List ℕ)
    (hlen : 5 ≤ pre.length) :
    complete6 actualSaved d m N finite pre ≤ (299/500 : ℝ) := by
  have hp : parent5 d m N finite pre ≤ (299/500 : ℝ) := by
    have ha : 5 ≤ (rosserAncestor 5 pre).length := by
      simp only [rosserAncestor_length]
      omega
    cases finite with
    | false =>
        exact P5Z.ActualCommonRefinedRange.exponent5_le_theta d he N _
    | true =>
        exact (finiteFive_le_ideal d m N _ ha).trans
          (P5Z.ActualCommonRefinedRange.exponent5_le_theta d he N _)
  have hs : savedCap actualSaved d m N finite pre ≤ (299/500 : ℝ) := by
    unfold savedCap
    apply finiteMax_le _ _ _ _ _ hp
    intro i _ _
    change P4AOriginalSavedSixthArchive.endpoint i
      (primeHistoryLogCoordinates N 6 pre) ≤ (299/500 : ℝ)
    exact (VariableEnvelope.v_le_cap _).trans (by norm_num [VariableEnvelope.cap])
  have hzero : afterLater actualSaved d m N finite pre 0 ≤ (299/500 : ℝ) := by
    change elevenCap d m N finite pre (savedCap actualSaved d m N finite pre) ≤ _
    unfold elevenCap
    apply finiteMax_le _ _ _ _ _ hs
    intro c _ hc
    exact (P5Z.ActualCommonRefinedRange.eleven_newCap_lt_envelope hc.2.1).le.trans
      (by norm_num)
  have hall : ∀ k : ℕ,
      afterLater actualSaved d m N finite pre k ≤ (299/500 : ℝ) := by
    intro k
    induction k with
    | zero => exact hzero
    | succ k ih =>
        change applyLater k N _ pre ≤ (299/500 : ℝ)
        unfold applyLater
        apply finiteMax_le _ _ _ _ _ ih
        intro c _ hc
        exact ((P4AOriginalSixthLaterSemantics.source_endpoint_lt_selected_tent c _
          hc.2.2.1).le.trans (VariableEnvelope.v_le_cap _)).trans
          (by norm_num [VariableEnvelope.cap])
  exact hall 8

private theorem parent6_implies_root (d : OriginalData) (he : 0 ≤ d.e)
    (m N : ℕ) (hN : 1 ≤ (N : ℝ)) (finite positive : Bool) (pre : List ℕ)
    (hp : parent6 d m N finite positive pre = true) :
    ordinaryParityRosserPolicy false ((N : ℝ)^(299/500 : ℝ)) positive pre = true := by
  have hfifth (h : policy5 d m N finite positive pre = true) :
      ordinaryParityRosserPolicy false ((N : ℝ)^(299/500 : ℝ)) positive pre = true := by
    cases finite with
    | false =>
        rw [ideal_policy5_exact] at h
        exact P5Z.ActualCommonRefinedRange.actualPolicy5_implies_root
          d he N hN positive pre h
    | true =>
        rw [finite_policy5_exact] at h
        exact P5Z.ActualCommonRefinedRange.actualPolicy5_implies_root
          d he N hN positive pre
          (finitePolicy5_implies_ideal_common d m N hN true positive pre h)
  by_cases h6 : pre.length ≤ 6
  · apply hfifth
    simpa only [parent6, completePolicy6, splice6, firstExitDepthSplicePolicy,
      if_pos h6] using hp
  · cases positive with
    | true => exact ordinaryParityRosserPolicy_upper_even _ _
    | false =>
        have hi : ordinaryRosserPrefixAdmissible false
            ((N : ℝ)^complete6 actualSaved d m N finite (rosserAncestor 6 pre)) pre := by
          simpa [parent6, completePolicy6, splice6, firstExitDepthSplicePolicy, h6,
            frozenParityRosserPolicy, ancestorFrozenPolicy, ordinaryParityRosserPolicy,
            oddFirstExitPolicy] using hp
        have hlen : 5 ≤ (rosserAncestor 6 pre).length := by
          simp only [rosserAncestor_length]
          omega
        have hcap := complete6_le_theta d he m N finite (rosserAncestor 6 pre) hlen
        have hi' := ordinaryRosserPrefixAdmissible_mono false pre
          (Real.rpow_le_rpow_of_exponent_le hN hcap) hi
        simpa [ordinaryParityRosserPolicy, oddFirstExitPolicy] using hi'

/-- Pointwise domination for the actual saved-sixth/finite-eighth policy.
No trim-positivity or mesh-resolution premise is needed for the ceiling:
any selected cap already has a genuine original source owner. -/
theorem policy_implies_root (delta : ℝ) (n : ℕ) (d : OriginalData)
    (he : 0 ≤ d.e) (m N : ℕ) (hN : 1 ≤ (N : ℝ))
    (finite positive : Bool) (pre : List ℕ)
    (hp : policy delta n d m N finite positive pre = true) :
    ordinaryParityRosserPolicy false ((N : ℝ)^(299/500 : ℝ)) positive pre = true := by
  by_cases h8 : pre.length ≤ 8
  · apply parent6_implies_root d he m N hN finite positive pre
    simpa only [policy, firstExitDepthSplicePolicy, if_pos h8] using hp
  · cases hread : selectedCap delta n N pre with
    | none =>
        apply parent6_implies_root d he m N hN finite positive pre
        simpa only [policy, firstExitDepthSplicePolicy, if_neg h8, hread] using hp
    | some a =>
        obtain ⟨c, ho, _, ha⟩ := P1Full87ActualFiniteEighth.selectedCap_some_spec hread
        have hs := (P1Full87ActualFiniteEighth.ownerAtPrefix_sound ho).2
        have hcap : (a : ℝ) ≤ (299/500 : ℝ) := by
          rw [ha]
          exact (P4AOriginalFull87FiniteEighthCap.finiteCap_upper n hs).1.le.trans
            (by norm_num)
        cases positive with
        | true => exact ordinaryParityRosserPolicy_upper_even _ _
        | false =>
            have hi : ordinaryRosserPrefixAdmissible false ((N : ℝ)^(a : ℝ)) pre := by
              simpa [policy, firstExitDepthSplicePolicy, h8, hread,
                ordinaryParityRosserPolicy, oddFirstExitPolicy] using hp
            have hi' := ordinaryRosserPrefixAdmissible_mono false pre
              (Real.rpow_le_rpow_of_exponent_le hN hcap) hi
            simpa [ordinaryParityRosserPolicy, oddFirstExitPolicy] using hi'

/-- The exact retained rough support of the actual saved-sixth/finite-eighth policy,
uniform in the enumeration cutoff and both presieve endpoints. -/
theorem actualRoughSupport_lt_theta (delta : ℝ) (n : ℕ) (d : OriginalData)
    (he : 0 ≤ d.e) (m N cap : ℕ) (finite : Bool) (w z : ℝ) (hN : 2 ≤ N)
    {b : ℕ}
    (hb : b ∈ fixedRoughSupport (policy delta n d m N finite false) N cap w z) :
    (b : ℝ) < (N : ℝ)^(299/500 : ℝ) := by
  let P := policy delta n d m N finite
  let R := (N : ℝ)^(299/500 : ℝ)
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hR : 1 < R := Real.one_lt_rpow hNr (by norm_num)
  rw [UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
    P (P1Full87ActualFiniteEighth.policy_even delta n d m N finite) N cap w z] at hb
  obtain ⟨chosen, hsub, hvalid, hprod⟩ :=
    (mem_firstExitRetainedModuli_iff_validSelection P _ b).mp hb
  have hv := P5Z.OriginalFifthPhysicalRange.validSelection_mono
    P (ordinaryParityRosserPolicy false R)
    (policy_implies_root delta n d he m N hNr.le finite) [] chosen true hvalid
  have hroot : b ∈ firstExitRetainedModuli (ordinaryParityRosserPolicy false R)
      (roughPrimeUniverse N cap w z) :=
    (mem_firstExitRetainedModuli_iff_validSelection _ _ b).mpr ⟨chosen, hsub, hv, hprod⟩
  rw [ordinaryParityRosserRetainedModuli_eq false R hR _
    (roughPrimeUniverse_pairwise_gt N cap w z)
    (fun _ hp => mem_roughPrimeUniverse_prime hp) (by simp)] at hroot
  exact ((mem_ordinaryRosserRetainedModuli_iff false R hR _
    (roughPrimeUniverse_pairwise_gt N cap w z)
    (fun _ hp => mem_roughPrimeUniverse_prime hp) b).mp hroot).2.1

/-- The same signed attachment used in the actual Full87 physical gain
spends only its actual small-factor exponent. This leaves the remaining
support reserve explicit for any subsequent endpoint enlargement. -/
theorem actualRho_lt_theta_add (delta : ℝ) (n : ℕ) (d : OriginalData)
    (he : 0 ≤ d.e) (m N cap : ℕ) (finite : Bool) (w z epsilon L : ℝ)
    (hN : 2 ≤ N) (hL : L ≤ (N : ℝ)^epsilon)
    {q : ℕ}
    (hq : actualSmallRoughRho (policy delta n d m N finite false) N cap w z L q ≠ 0) :
    (q : ℝ) < (N : ℝ)^(epsilon + 299/500 : ℝ) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hNr
  obtain ⟨a, _, b, hb, hprod, haL, _⟩ := actualSmallRoughRho_ne_zero_factors
    (policy delta n d m N finite false) N cap w z L hq
  have hbR := actualRoughSupport_lt_theta delta n d he m N cap finite w z hN hb
  calc
    (q : ℝ) = (a : ℝ)*(b : ℝ) := by rw [hprod, Nat.cast_mul]
    _ ≤ (N : ℝ)^epsilon*(b : ℝ) :=
      mul_le_mul_of_nonneg_right (haL.le.trans hL) (Nat.cast_nonneg _)
    _ < (N : ℝ)^epsilon*(N : ℝ)^(299/500 : ℝ) :=
      mul_lt_mul_of_pos_left hbR (Real.rpow_pos_of_pos hN0 _)
    _ = _ := (Real.rpow_add hN0 _ _).symm

/-- The signed small/rough attachment has the manuscript's strict
599/1000 ceiling when its small-factor exponent is at most 1/1000. -/
theorem actualRho_lt_inflatedTheta (delta : ℝ) (n : ℕ) (d : OriginalData)
    (he : 0 ≤ d.e) (m N cap : ℕ) (finite : Bool) (w z epsilon L : ℝ)
    (hN : 2 ≤ N) (hepsilon : epsilon ≤ 1/1000) (hL : L ≤ (N : ℝ)^epsilon)
    {q : ℕ}
    (hq : actualSmallRoughRho (policy delta n d m N finite false) N cap w z L q ≠ 0) :
    (q : ℝ) < (N : ℝ)^(599/1000 : ℝ) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact (actualRho_lt_theta_add delta n d he m N cap finite w z epsilon L hN hL hq).trans_le
    (Real.rpow_le_rpow_of_exponent_le hNr (by linarith))

end
end ImbalancedChen.P1Full87ActualPhysicalSupport
