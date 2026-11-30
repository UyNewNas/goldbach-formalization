import ImbalancedChen.P1HistoricalFifthChangedParentFullSquares
import ImbalancedChen.P5OriginalCommonRefinedPreservation

/-! Actual changed-parent support: the same fourth/fifth candidate banks
cancel under a change of the inherited seed. In particular the currently
used *ideal* fallback must not be mistaken for the manuscript's buffered
finite approximation when invoking the native selected-mask PP licence. -/
namespace ImbalancedChen.P1HistoricalFifthChangedParentFallbackReduction
noncomputable section
open scoped Classical BigOperators List
open P1HistoricalFifthCommonSourceData
open P1HistoricalFifthChangedParentCoefficientSupport
open P1HistoricalFifthChangedParentRoughSupport
open P1HistoricalFifthCommonExponentAdmission
open P1HistoricalFifthParentExcessControl
open P1OriginalVariableFourthContinuation
open P2OriginalFourthCapProducerInterface
open P5OriginalCommonRefinedConstructor (OriginalData)
open P5OriginalAboveMuThirdLowerPhysicalCoefficient (secondGuard thirdGuard)
open VariableEnvelope

attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

/-- Enlarging the inherited seed by an extra candidate commutes with the
entire finite maximum over the unchanged row bank. -/
private theorem finiteMax_max_seed {ι : Type*} (rows : Finset ι)
    (ok : ι → Prop) (f : ι → ℝ) (a b : ℝ) :
    finiteMax rows ok f (max a b) = max (finiteMax rows ok f a) b := by
  apply le_antisymm
  · apply finiteMax_le
    · exact max_le ((finiteMax_seed_le rows ok f a).trans (le_max_left _ _))
        (le_max_right _ _)
    · intro r hr he
      exact (finiteMax_row_le rows ok f a r hr he).trans (le_max_left _ _)
  · apply max_le
    · apply finiteMax_le
      · exact (le_max_left a b).trans (finiteMax_seed_le rows ok f (max a b))
      · intro r hr he
        exact finiteMax_row_le rows ok f (max a b) r hr he
    · exact (le_max_right a b).trans (finiteMax_seed_le rows ok f (max a b))

abbrev oldFour (d : OriginalData) (N : ℝ) (pre : List ℕ) :=
  P1OriginalVariableFourthContinuation.exponent4 (d.e : ℝ) d.chi d.m d.omega N
    d.rows4 (producerEligible d.licensed4) (fun r => r.bufferedCandidate (d.e : ℝ)) pre

abbrev oldFive (d : OriginalData) (N : ℝ) (pre : List ℕ) :=
  P1OriginalVariableFifthContinuation.exponent5 d.e d.chi d.m d.omega N
    d.rows4 d.licensed4 d.J5 d.rows5 pre

abbrev fallbackFour (d : OriginalData) (N : ℝ) (pre : List ℕ) :=
  P5OriginalCommonRefinedConstructor.fallbackSeed d N (rosserAncestor 4 pre)

/-- Exact fourth-level cancellation; no row needs to be enumerated again. -/
theorem common_four_eq_max_fallback (d : OriginalData) (N : ℝ) (pre : List ℕ) :
    P5OriginalCommonRefinedConstructor.exponent4 d N pre =
      max (oldFour d N pre) (P5OriginalCommonRefinedConstructor.fallbackSeed d N pre) := by
  unfold oldFour P5OriginalCommonRefinedConstructor.exponent4
    P1OriginalVariableFourthContinuation.exponent4
    P5OriginalCommonRefinedConstructor.lambda3 P5OriginalCommonRefinedConstructor.originalSeed
  split_ifs
  · exact finiteMax_max_seed _ _ _ _ _
  · rfl

/-- Both row banks are literally unchanged. The only additional candidate
in the final fifth maximum is the ideal fallback on its actual ancestor. -/
theorem common_five_eq_max_fallback (d : OriginalData) (N : ℝ) (pre : List ℕ) :
    P5OriginalCommonRefinedConstructor.exponent5 d N pre =
      max (oldFive d N pre) (fallbackFour d N pre) := by
  unfold oldFive P5OriginalCommonRefinedConstructor.exponent5
    P1OriginalVariableFifthContinuation.exponent5
    P1OriginalVariableFifthContinuation.inherited4 fallbackFour
  rw [common_four_eq_max_fallback]
  split_ifs
  · exact finiteMax_max_seed _ _ _ _ _
  · rfl

/-- The actual old fifth cap already contains the old third seed. -/
theorem original_seed_le_old_five (d : OriginalData) (N : ℝ) (pre : List ℕ) :
    P5OriginalCommonRefinedConstructor.originalSeed d N (rosserAncestor 4 pre) ≤
      oldFive d N pre := by
  have hseed : P5OriginalCommonRefinedConstructor.originalSeed d N (rosserAncestor 4 pre) ≤
      oldFour d N (rosserAncestor 4 pre) := by
    exact seedExponent_le_exponent4 _ _ _ _ _ _ _ _ _
  have hfour : oldFour d N (rosserAncestor 4 pre) ≤ oldFive d N pre := by
    unfold oldFive P1OriginalVariableFifthContinuation.exponent5
      P1OriginalVariableFifthContinuation.inherited4
    split_ifs
    · exact finiteMax_seed_le _ _ _ _
    · exact le_rfl
  exact hseed.trans hfour

/-- A real increase can only be an active corrected second or third
fallback. An attained common fourth/fifth row is not an independent source
of the changed-parent increase. -/
theorem strict_fifth_change_iff_fallback (d : OriginalData) (N : ℝ) (pre : List ℕ) :
    oldFive d N pre < P5OriginalCommonRefinedConstructor.exponent5 d N pre ↔
      oldFive d N pre < fallbackFour d N pre := by
  rw [common_five_eq_max_fallback]
  constructor
  · intro h
    by_contra hn
    rw [max_eq_left (le_of_not_gt hn)] at h
    exact (lt_irrefl _) h
  · exact fun h => h.trans_le (le_max_right _ _)

theorem strict_fifth_change_native_mask (d : OriginalData) (N : ℝ) (pre : List ℕ)
    (h : oldFive d N pre < P5OriginalCommonRefinedConstructor.exponent5 d N pre) :
    let a := rosserAncestor 4 pre
    (thirdGuard N a ∧
      P5OriginalCommonRefinedConstructor.exponent5 d N pre =
        v (primeHistoryLogCoordinates N 3 (rosserAncestor 3 a) 1 +
          primeHistoryLogCoordinates N 3 (rosserAncestor 3 a) 2)) ∨
    (¬thirdGuard N a ∧ secondGuard N a ∧
      P5OriginalCommonRefinedConstructor.exponent5 d N pre =
        v (primeHistoryLogCoordinates N 2 (rosserAncestor 2 a) 1)) := by
  have hf := (strict_fifth_change_iff_fallback d N pre).mp h
  have heq := common_five_eq_max_fallback d N pre
  rw [max_eq_right hf.le] at heq
  dsimp only [fallbackFour, P5OriginalCommonRefinedConstructor.fallbackSeed] at hf heq
  dsimp only
  by_cases h3 : thirdGuard N (rosserAncestor 4 pre)
  · exact Or.inl ⟨h3, by simpa only [if_pos h3] using heq⟩
  · by_cases h2 : secondGuard N (rosserAncestor 4 pre)
    · exact Or.inr ⟨h3,h2,by simpa only [if_neg h3,if_pos h2] using heq⟩
    · rw [if_neg h3, if_neg h2] at hf
      exact False.elim ((not_lt_of_ge (original_seed_le_old_five d N pre)) hf)

/-- The actual old/common test disagreement forces strict increase at
the literal fifth ancestor, independently of how a first disagreement
was found. -/
theorem different_test_strict_fifth_change
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega N : ℝ)
    (positive : Bool) (history : List ℕ)
    (hd : oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega N positive history ≠
      P5OriginalCommonRefinedConstructor.policy5
        (sourceData rows4 licensed4 e q chi omega) N positive history) :
    5 ≤ history.length ∧
    oldFive (sourceData rows4 licensed4 e q chi omega) N (rosserAncestor 5 history) <
      P5OriginalCommonRefinedConstructor.exponent5
        (sourceData rows4 licensed4 e q chi omega) N (rosserAncestor 5 history) := by
  have hlen : ¬history.length ≤ 4 := by
    intro h4
    apply hd
    simp only [oldParentOnCommonBasePolicy,P5OriginalCommonRefinedConstructor.policy5,
      firstExitDepthSplicePolicy,if_pos h4]
  let d := sourceData rows4 licensed4 e q chi omega
  have hne : oldFive d N (rosserAncestor 5 history) ≠
      P5OriginalCommonRefinedConstructor.exponent5 d N (rosserAncestor 5 history) := by
    intro h
    apply hd
    simp only [oldParentOnCommonBasePolicy,P5OriginalCommonRefinedConstructor.policy5,
      firstExitDepthSplicePolicy,if_neg hlen,frozenParityRosserPolicy,ancestorFrozenPolicy,
      oldParentFifthLevel,P5OriginalCommonRefinedConstructor.level5]
    exact congrArg (fun r : ℝ => ordinaryParityRosserPolicy false (N^r) positive history) h
  exact ⟨by omega, lt_of_le_of_ne
    (P5OriginalCommonRefinedPreservation.original_exponent5_le_common d N _) hne⟩

/-- Nonzero original rough coefficient difference is supported on an
actual first disagreement with the strictly raised ideal fallback mask. -/
theorem actual_difference_native_fallback
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) (m : ℕ)
    (hd : changedParentRoughCoefficientDifference rows4 licensed4 e q chi omega N cap w z m ≠ 0) :
    let d := sourceData rows4 licensed4 e q chi omega
    ∃ history ∈ p1PrimeFactorHistoryCarrier (roughPrimeUniverse N cap w z) m,
      5 ≤ history.length ∧
      let pre := rosserAncestor 5 history
      let a := rosserAncestor 4 pre
      oldFive d (N:ℝ) pre < P5OriginalCommonRefinedConstructor.exponent5 d (N:ℝ) pre ∧
      ((thirdGuard (N:ℝ) a ∧
        P5OriginalCommonRefinedConstructor.exponent5 d (N:ℝ) pre =
          v (primeHistoryLogCoordinates (N:ℝ) 3 (rosserAncestor 3 a) 1 +
            primeHistoryLogCoordinates (N:ℝ) 3 (rosserAncestor 3 a) 2)) ∨
       (¬thirdGuard (N:ℝ) a ∧ secondGuard (N:ℝ) a ∧
        P5OriginalCommonRefinedConstructor.exponent5 d (N:ℝ) pre =
          v (primeHistoryLogCoordinates (N:ℝ) 2 (rosserAncestor 2 a) 1))) := by
  obtain ⟨state,_,hneq,_,hfactor⟩ :=
    changedParentRoughCoefficientDifference_support rows4 licensed4 e q chi omega N cap w z m hd
  have ⟨hlen,hstrict⟩ := different_test_strict_fifth_change rows4 licensed4 e q chi omega
    (N:ℝ) state.positive state.selectedPrefix hneq
  exact ⟨state.selectedPrefix,hfactor,hlen,hstrict,
    strict_fifth_change_native_mask _ _ _ hstrict⟩

/-- Both necessary analytic lines of the manuscript's selected interval
force theta_cov <= q0*v(s) whenever alpha0 >= q0 >= 1.  In particular
the unbuffered ideal endpoint itself cannot pay a strictly larger cover
with this native selected mask. The other line can only restrict it further. -/
theorem native_mask_cover_le_endpoint {s q0 alpha0 thetaCov : ℝ}
    (hq : 1 ≤ q0) (ha : q0 ≤ alpha0)
    (hl : 2*thetaCov-1 ≤ q0*s)
    (hu : q0*s ≤ (2-2*thetaCov-alpha0*(7/32))/3) :
    thetaCov ≤ q0*v s := by
  rw [v_eq_min, mul_min_of_nonneg _ _ (by linarith : 0 ≤ q0)]
  apply le_min
  · unfold A
    nlinarith only [hq,hl]
  · unfold C
    nlinarith only [hq,ha,hu]

theorem unbuffered_native_mask_no_positive_cover {s q0 alpha0 ell zeta : ℝ}
    (hq : 1 ≤ q0) (ha : q0 ≤ alpha0) (he : v s ≤ ell) (hz : 0 < zeta) :
    ¬(2*(q0*ell+2*zeta)-1 ≤ q0*s ∧
       q0*s ≤ (2-2*(q0*ell+2*zeta)-alpha0*(7/32))/3) := by
  rintro ⟨hl,hu⟩
  have h := native_mask_cover_le_endpoint hq ha hl hu
  have hb := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ q0)
  linarith

/-- A single positive reserve of a finite buffered fallback row pays ALL
three selected-interval lines, including the first upper line.  The
complete-local rescaling, residue parameter, auxiliary cover, zeta and
selected endpoint enlargement are allowed to vary simultaneously in
explicit positive intervals.  No ideal-endpoint licence is asserted. -/
theorem buffered_native_mask_interval
    {s lam sigma q0 alpha0 ell zeta bI : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1/2)
    (hlam0 : 1/2 ≤ lam) (hlam1 : lam ≤ 299/500)
    (hsigma : 0 < sigma) (hsigma1 : sigma ≤ 1/1000)
    (hbuffer : lam + sigma ≤ v s)
    (hq : 1 ≤ q0) (hqa : q0 ≤ alpha0)
    (ha : alpha0 ≤ 1 + sigma/16)
    (he0 : lam ≤ ell) (he1 : ell ≤ lam+sigma/8)
    (hz0 : 0 < zeta) (hz1 : zeta ≤ sigma/16)
    (hb0 : q0*s ≤ bI) (hb1 : bI ≤ q0*s+sigma/8) :
    let thetaCov := q0*ell+2*zeta
    thetaCov < (3/5:ℝ) ∧
      2*thetaCov-1 < bI ∧
      bI < min ((2-(2+2*(7/32:ℝ))*thetaCov)/(3-4*(7/32:ℝ)))
        ((2-2*thetaCov-alpha0*(7/32:ℝ))/3) := by
  dsimp only
  have hq1 : q0 ≤ 1+sigma/16 := hqa.trans ha
  have hel0 : 0 ≤ ell := by linarith
  have hel1 : ell ≤ 1 := by linarith
  have hqell : q0*ell ≤ ell+sigma/16 := by
    have h1 := mul_le_mul_of_nonneg_right hq1 hel0
    have h2 := mul_le_mul_of_nonneg_left hel1 (show 0 ≤ sigma/16 by linarith)
    nlinarith only [h1,h2]
  have htheta : q0*ell+2*zeta ≤ lam+sigma/2 := by linarith
  have htheta1 : q0*ell+2*zeta < (3/5:ℝ) := by linarith
  have hsle : s ≤ q0*s := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq hs0
  have hqsel : q0*s ≤ s+sigma/16 := by
    have h1 := mul_le_mul_of_nonneg_right hq1 hs0
    have h2 := mul_le_mul_of_nonneg_left (show s ≤ 1 by linarith) (show 0 ≤ sigma/16 by linarith)
    nlinarith only [h1,h2]
  have hbupper : bI ≤ s+sigma/4 := by linarith
  have hA : lam+sigma ≤ A s := hbuffer.trans (by rw [v_eq_min]; exact min_le_left _ _)
  have hC : lam+sigma ≤ C s := hbuffer.trans (by rw [v_eq_min]; exact min_le_right _ _)
  unfold A at hA
  unfold C at hC
  have hlo : 2*(q0*ell+2*zeta)-1 < bI := by
    linarith only [hA,htheta,hsigma,hsle,hb0]
  have hhi2 : bI < (2-2*(q0*ell+2*zeta)-alpha0*(7/32))/3 := by
    linarith only [hC,htheta,hbupper,ha,hsigma]
  have hdom : (2-2*(q0*ell+2*zeta)-alpha0*(7/32))/3 ≤
      (2-(2+2*(7/32:ℝ))*(q0*ell+2*zeta))/(3-4*(7/32:ℝ)) := by
    let t := q0*ell+2*zeta
    have ht : t < (3/5:ℝ) := htheta1
    have ha0 : 1 ≤ alpha0 := hq.trans hqa
    change (2-2*t-alpha0*(7/32))/3 ≤ (2-(2+2*(7/32:ℝ))*t)/(3-4*(7/32:ℝ))
    norm_num
    linarith only [ht,ha0]
  exact ⟨htheta1,hlo,lt_min (hhi2.trans_le hdom) hhi2⟩

end
end ImbalancedChen.P1HistoricalFifthChangedParentFallbackReduction
