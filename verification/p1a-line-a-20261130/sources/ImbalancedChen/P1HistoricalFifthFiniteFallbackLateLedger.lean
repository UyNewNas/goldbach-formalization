import ImbalancedChen.P1HistoricalFifthFiniteFallbackSignedTree
import ImbalancedChen.P1OriginalFourthFifthTotalTupleSource

/-! The actual finite and ideal fourth/fifth refinements retain the
literal common-third chronology.  Fourth parents are licensed at their
actual attained level; both original row banks are unchanged. -/
namespace ImbalancedChen.P1HistoricalFifthFiniteFallbackLateLedger
noncomputable section
open scoped Classical BigOperators
open VariableEnvelope
open P5OriginalCommonRefinedConstructor (OriginalData originalSeed common3)
open P1HistoricalFifthFiniteFallbackPolicy
open P1HistoricalFifthFiniteFallbackSignedTree
open P1HistoricalFifthChangedParentFallbackReduction (oldFour oldFive)
open P1OriginalVariableFourthContinuation (seedExponent_le_exponent4 finiteMax_seed_le)
open P2OriginalFourthCapProducerInterface
open P1HistoricalFifthFiniteFallbackGuardPayment (retainedCap)
open P5OriginalAboveMuThirdLowerPhysicalCoefficient (thirdGuard secondGuard)
open P1OriginalCoarseFourthResidual (literalTupleResidualDifference)
open P1CorrectedFifthCausalTupleDictionary (literalTupleDifference)

def fourthExponent (d : OriginalData) (m : ℕ) (N : ℝ) (finite : Bool)
    (pre : List ℕ) : ℝ :=
  if finite then max (oldFour d N pre) (finiteSeed d m N pre)
  else P5OriginalCommonRefinedConstructor.exponent4 d N pre

def fifthExponent (d : OriginalData) (m : ℕ) (N : ℝ) (finite : Bool)
    (pre : List ℕ) : ℝ :=
  if finite then finiteFive d m N pre
  else P5OriginalCommonRefinedConstructor.exponent5 d N pre

abbrev Q3 (d : OriginalData) (m N : ℕ) (finite : Bool) (pre : List ℕ) :=
  (N:ℝ)^cap3 d m N finite pre
abbrev Q4 (d : OriginalData) (m N : ℕ) (finite : Bool) (pre : List ℕ) :=
  (N:ℝ)^fourthExponent d m N finite pre
abbrev Q5 (d : OriginalData) (m N : ℕ) (finite : Bool) (pre : List ℕ) :=
  (N:ℝ)^fifthExponent d m N finite pre

def parent (d : OriginalData) (m N : ℕ) (finite : Bool) :=
  base d m N finite

def policy4 (d : OriginalData) (m N : ℕ) (finite : Bool) :=
  firstExitDepthSplicePolicy 4 (parent d m N finite)
    (frozenParityRosserPolicy false 4 (Q4 d m N finite))

def policy5 (d : OriginalData) (m N : ℕ) (finite : Bool) :=
  firstExitDepthSplicePolicy 4 (parent d m N finite)
    (frozenParityRosserPolicy false 5 (Q5 d m N finite))

theorem finite_policy5_exact (d : OriginalData) (m N : ℕ) :
    policy5 d m N true = finitePolicy5 d m N true := by
  funext b pre
  simp [policy5,parent,base,Q5,fifthExponent,finitePolicy5]
  rfl

theorem ideal_policy5_exact (d : OriginalData) (m N : ℕ) :
    policy5 d m N false = P5OriginalCommonRefinedConstructor.policy5 d N := by
  funext b pre
  simp [policy5,parent,base,Q5,fifthExponent,
    P5OriginalCommonRefinedConstructor.policy5,P5OriginalCommonRefinedConstructor.level5]
  rfl

theorem fourth_seed_le (d : OriginalData) (m : ℕ) (N : ℝ) (finite : Bool)
    (pre : List ℕ) (hlen : pre.length = 4) :
    cap3 d m N finite pre ≤ fourthExponent d m N finite pre := by
  cases finite
  · change cap3 d m N false pre ≤ P5OriginalCommonRefinedConstructor.exponent4 d N pre
    have h : cap3 d m N false pre = P5OriginalCommonRefinedConstructor.lambda3 d N pre := by
      simp only [cap3,cap2,P5OriginalCommonRefinedConstructor.lambda3,
        P5OriginalCommonRefinedConstructor.fallbackSeed,Bool.false_eq_true,if_false,point]
      split_ifs <;> simp
    rw [h]
    exact P5OriginalCommonRefinedPreservation.lambda3_le_exponent4 d N pre
  · have hs : originalSeed d N pre ≤ oldFour d N pre :=
      seedExponent_le_exponent4 _ _ _ _ _ _ _ _ _
    have h3 : ¬pre.length ≤ 3 := by omega
    have h2 : ¬pre.length ≤ 2 := by omega
    simp only [cap3,cap2,fourthExponent,finiteSeed,finiteRead,if_true,if_neg h2,if_neg h3]
    by_cases hg : thirdGuard N pre
    · simp only [if_pos hg,retainedCap]
      cases hr : thirdRead m N pre with
      | none => simp only [hr]; exact le_max_right _ _
      | some c => simp only [hr]; exact max_le (hs.trans (le_max_left _ _)) (le_max_right _ _)
    · simp only [if_neg hg,retainedCap]
      cases hr : secondRead m N pre with
      | none => simp only [hr]; exact le_max_right _ _
      | some c => simp only [hr]; exact max_le (hs.trans (le_max_left _ _)) (le_max_right _ _)

theorem fourth_le_fifth (d : OriginalData) (m : ℕ) (N : ℝ) (finite : Bool)
    (pre : List ℕ) :
    fourthExponent d m N finite (rosserAncestor 4 pre) ≤ fifthExponent d m N finite pre := by
  cases finite
  · exact P5OriginalCommonRefinedPreservation.inherited4_le_exponent5 d N pre
  · have h : oldFour d N (rosserAncestor 4 pre) ≤ oldFive d N pre := by
      unfold oldFive P1OriginalVariableFifthContinuation.exponent5
        P1OriginalVariableFifthContinuation.inherited4
      split_ifs
      · exact finiteMax_seed_le _ _ _ _
      · exact le_rfl
    exact max_le_max h le_rfl

/-- Actual rank-four inherited validity, with the real third-test level
and the possibly different descendant level. -/
theorem rankFour_valid (d : OriginalData) (m N cap : ℕ) (finite : Bool)
    (hN : 1 ≤ (N:ℝ)) (z : ℝ) (s : FirstExitDepthState ℕ)
    (hs : s ∈ firstExitDepthFrontier 4 (parent d m N finite) weight [] true 1
      (roughPrimeUniverse N cap 0 z)) :
    ordinaryRosserPrefixAdmissible false (Q3 d m N finite s.selectedPrefix) s.selectedPrefix := by
  obtain ⟨hlen,hsort,_,_,_,_,_⟩ := actualPrimeFrontier_geometry 4 (by omega)
    (parent d m N finite) N cap z s hs
  let p := primeHistoryTuple 4 s.selectedPrefix
  have hpre : s.selectedPrefix = [p 3,p 2,p 1,p 0] := by
    simpa [p,List.ofFn_succ] using (primeHistoryTuple_reverse_ofFn hlen).symm
  have ht : p ∈ firstExitAdmittedTuples 4 (parent d m N finite)
      (roughPrimeUniverse N cap 0 z) := by
    apply List.mem_toFinset.mpr
    apply (firstExitRootFrontier_admitted_tuple_perm 4 (parent d m N finite) weight
      (roughPrimeUniverse N cap 0 z)).mem_iff.mp
    exact List.mem_map.mpr ⟨s,hs,rfl⟩
  obtain ⟨_,hcarrier,hvalid⟩ := (mem_firstExitAdmittedTuples_iff_of_decreasing 4
    (parent d m N finite) _ (roughPrimeUniverse_pairwise_gt _ _ _ _) p).mp ht
  have htest : base d m N finite false [p 2,p 1,p 0] = true := by
    simp [List.ofFn_succ,FirstExitValidSelection,parent] at hvalid
    exact hvalid.2.2.1
  have ha : ordinaryRosserPrefixAdmissible false
      ((N:ℝ)^cap2 d m N finite [p 2,p 1,p 0]) [p 2,p 1,p 0] := by
    rw [base_rank_three d m N hN finite false _ (by simp)] at htest
    simpa [ordinaryParityRosserPolicy,oddFirstExitPolicy] using htest
  have ha' := ordinaryRosserPrefixAdmissible_mono false [p 2,p 1,p 0]
    (Real.rpow_le_rpow_of_exponent_le hN (cap2_le_cap3 d m N finite _ (by simp))) ha
  have hsort' : ([p 3,p 2,p 1,p 0] : List ℕ).Pairwise (· < ·) := hpre ▸ hsort
  have hstep := ordinaryParityRosserPolicy_eq_full_on_valid_prefix false
    ((N:ℝ)^cap3 d m N finite [p 2,p 1,p 0]) [p 2,p 1,p 0] false (p 3)
    ha' (by rfl) (mem_roughPrimeUniverse_prime (hcarrier 3)) (by simp) hsort'
  have H : ordinaryRosserPrefixAdmissible false
    ((N:ℝ)^cap3 d m N finite [p 2,p 1,p 0]) [p 3,p 2,p 1,p 0] := by
    simpa [ordinaryParityRosserPolicy,oddFirstExitPolicy,ordinaryRosserRetainedPolicy] using hstep.symm
  rw [hpre]
  change ordinaryRosserPrefixAdmissible false ((N:ℝ)^cap3 d m N finite (p 3::[p 2,p 1,p 0])) _
  rw [cap3_cons d m N finite _ _ (by simp)]
  exact H

theorem rankFour_valid_raised (d : OriginalData) (m N cap : ℕ) (finite : Bool)
    (hN : 1 ≤ (N:ℝ)) (z : ℝ) (s : FirstExitDepthState ℕ)
    (hs : s ∈ firstExitDepthFrontier 4 (parent d m N finite) weight [] true 1
      (roughPrimeUniverse N cap 0 z)) :
    ordinaryRosserPrefixAdmissible false (Q4 d m N finite s.selectedPrefix) s.selectedPrefix := by
  have hlen := (actualPrimeFrontier_geometry 4 (by omega) (parent d m N finite)
    N cap z s hs).1
  exact ordinaryRosserPrefixAdmissible_mono false _ (Real.rpow_le_rpow_of_exponent_le hN
    (fourth_seed_le d m N finite _ hlen)) (rankFour_valid d m N cap finite hN z s hs)

theorem cap3_ancestor (d : OriginalData) (m : ℕ) (N : ℝ) (finite : Bool)
    (k : ℕ) (hk : 3 ≤ k) (pre : List ℕ) :
    cap3 d m N finite (rosserAncestor k pre) = cap3 d m N finite pre := by
  unfold cap3 cap2 originalSeed P1OriginalVariableFourthContinuation.seedExponent
    secondRead thirdRead secondGuard thirdGuard point
  rw [rosserAncestor_nested 2 k (by omega),rosserAncestor_nested 3 k hk]

theorem refreeze_parent (d : OriginalData) (m N : ℕ) (finite : Bool)
    (hN : 1 ≤ (N:ℝ)) :
    firstExitDepthSplicePolicy 4 (parent d m N finite)
      (frozenParityRosserPolicy false 4 (Q3 d m N finite)) = parent d m N finite := by
  funext b pre
  by_cases h4 : pre.length ≤ 4
  · simp [firstExitDepthSplicePolicy,h4]
  · change firstExitDepthSplicePolicy 4 (base d m N finite)
      (frozenParityRosserPolicy false 4 (Q3 d m N finite)) b pre = base d m N finite b pre
    rw [base_after_three d m N hN finite b pre (by omega)]
    simp only [firstExitDepthSplicePolicy,if_neg h4,frozenParityRosserPolicy,ancestorFrozenPolicy,Q3,
      cap3_ancestor d m (N:ℝ) finite 4 (by omega)]

abbrev carrier (N cap : ℕ) (z : ℝ) := roughPrimeUniverse N cap 0 z
abbrev frontier4 (d : OriginalData) (m N cap : ℕ) (finite : Bool) (z : ℝ) :=
  firstExitDepthFrontier 4 (parent d m N finite) weight [] true 1 (carrier N cap z)
abbrev tuples4 (d : OriginalData) (m N cap : ℕ) (finite : Bool) (z : ℝ) :=
  firstExitAdmittedTuples 4 (parent d m N finite) (carrier N cap z)
abbrev tuples5 (d : OriginalData) (m N cap : ℕ) (finite : Bool) (z : ℝ) :=
  firstExitFrontierTuples 4 (parent d m N finite) (carrier N cap z)
abbrev poly (P : Bool → List ℕ → Bool) (N cap : ℕ) (z : ℝ) :=
  firstExitRetainedPolynomial P weight [] true 1 (carrier N cap z)

def charge4 (d : OriginalData) (m N cap : ℕ) (finite : Bool) (z : ℝ) : ℝ :=
  ∑ p ∈ tuples4 d m N cap finite z, (∏ i,weight (p i)) *
    literalTupleResidualDifference (Q3 d m N finite) (Q4 d m N finite) N cap p

def charge5 (d : OriginalData) (m N cap : ℕ) (finite : Bool) (z : ℝ) : ℝ :=
  ∑ p ∈ tuples5 d m N cap finite z, (∏ i,weight (p i)) *
    literalTupleDifference (Q4 d m N finite) (Q5 d m N finite) N cap p

/-- Fourth gain on the true retained fourth frontier. No sign claim
on the finite PLUS residual difference is used. -/
theorem fourth_density_identity (d : OriginalData) (m N cap : ℕ) (finite : Bool)
    (hN : 1 ≤ (N:ℝ)) (z : ℝ) :
    (poly (parent d m N finite) N cap z - poly (policy4 d m N finite) N cap z) *
      Real.log (N:ℝ) / singularSeries N = charge4 d m N cap finite z := by
  have H := firstExitRetainedPolynomial_frozenParity_splice_sub_eq_density_sum
    false 4 (by omega) (parent d m N finite) (Q4 d m N finite) (Q3 d m N finite) N cap z
    (fun s hs => rankFour_valid_raised d m N cap finite hN z s hs)
    (fun s hs => rankFour_valid d m N cap finite hN z s hs)
  rw [refreeze_parent d m N finite hN] at H
  change poly (parent d m N finite) N cap z - poly (policy4 d m N finite) N cap z =
    ((frontier4 d m N cap finite z).map (fun s =>
      actualFrozenFrontierDensityTerm false N cap (Q3 d m N finite) s.selectedPrefix -
      actualFrozenFrontierDensityTerm false N cap (Q4 d m N finite) s.selectedPrefix)).sum at H
  rw [H]
  let f := fun s : FirstExitDepthState ℕ =>
    actualFrozenFrontierDensityTerm false N cap (Q3 d m N finite) s.selectedPrefix -
    actualFrozenFrontierDensityTerm false N cap (Q4 d m N finite) s.selectedPrefix
  change ((frontier4 d m N cap finite z).map f).sum * Real.log (N:ℝ)/singularSeries N = _
  have hn (L : List (FirstExitDepthState ℕ)) :
      (L.map f).sum*Real.log (N:ℝ)/singularSeries N =
      (L.map (fun s => f s*Real.log (N:ℝ)/singularSeries N)).sum := by
    induction L with
    | nil => simp
    | cons s L ih =>
      simp only [List.map_cons,List.sum_cons,←ih]
      ring
  rw [hn]
  have heq : ((frontier4 d m N cap finite z).map (fun s =>
      f s*Real.log (N:ℝ)/singularSeries N)).sum =
      ((frontier4 d m N cap finite z).map (fun s =>
        (s.selectedPrefix.map weight).prod *
          literalTupleResidualDifference (Q3 d m N finite) (Q4 d m N finite) N cap
            (primeHistoryTuple 4 s.selectedPrefix))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs
    have hlen := (actualPrimeFrontier_geometry 4 (by omega) (parent d m N finite) N cap z s hs).1
    dsimp only [f]
    rw [actualFrozenFrontierDensityTerm_four_eq_plusP1 N cap _ _ hlen,
      actualFrozenFrontierDensityTerm_four_eq_plusP1 N cap _ _ hlen,
      P1OriginalCoarseFourthResidual.literalTupleResidualDifference_history _ _ _ _ _ hlen]
    simp only [Q3,cap3_ancestor d m (N:ℝ) finite 3 (by omega)]
    ring
  rw [heq]
  exact firstExitRootFrontier_weighted_sum_eq_admitted_tuple_sum 4
    (parent d m N finite) weight _ (roughPrimeUniverse_nodup _ _ _ _)
    (literalTupleResidualDifference (Q3 d m N finite) (Q4 d m N finite) N cap)

theorem fifth_density_identity (d : OriginalData) (m N cap : ℕ) (finite : Bool)
    (hN : 1 ≤ (N:ℝ)) (z : ℝ) :
    (poly (policy4 d m N finite) N cap z - poly (policy5 d m N finite) N cap z) *
      Real.log (N:ℝ) / singularSeries N = charge5 d m N cap finite z := by
  have h45 : ∀ s ∈ frontier4 d m N cap finite z,
      ∀ c ∈ firstExitNextSelectionCandidates weight s.selectedPrefix s.positive s.mass s.remaining,
        Q4 d m N finite s.selectedPrefix ≤ Q5 d m N finite c.selectedPrefix := by
    intro s hs c hc
    obtain ⟨b,q,a,_,rfl⟩ := (mem_firstExitNextSelectionCandidates_iff _ _ _ _ _ _).mp hc
    have hlen := (actualPrimeFrontier_geometry 4 (by omega) (parent d m N finite) N cap z s hs).1
    have ha : rosserAncestor 4 (q::s.selectedPrefix) = s.selectedPrefix := by
      rw [rosserAncestor_cons 4 q _ hlen.ge,rosserAncestor_self_of_length 4 _ hlen]
    apply Real.rpow_le_rpow_of_exponent_le hN
    have H := fourth_le_fifth d m (N:ℝ) finite (q::s.selectedPrefix)
    rw [ha] at H
    exact H
  have H := actual_frozen_upper_five_ownCube_saving (parent d m N finite)
    (Q4 d m N finite) (Q5 d m N finite) N cap z
    (fun s hs => rankFour_valid_raised d m N cap finite hN z s hs) h45
  let states := frontier4 d m N cap finite z
  let candidates (s : FirstExitDepthState ℕ) :=
    firstExitNextSelectionCandidates weight s.selectedPrefix s.positive s.mass s.remaining
  let residual (pre : List ℕ) :=
    actualOwnCubeGatedMinusDensity N cap (Q5 d m N finite) pre -
      actualOwnCubeGatedMinusDensity N cap (fun q => Q4 d m N finite (rosserAncestor 4 q)) pre
  change poly (policy4 d m N finite) N cap z - poly (policy5 d m N finite) N cap z =
    (states.map (fun s => ((candidates s).map (fun c =>
      (c.selectedPrefix.map weight).prod * residual c.selectedPrefix)).sum)).sum at H
  rw [H]
  have hn : (states.map (fun s => ((candidates s).map (fun c =>
      (c.selectedPrefix.map weight).prod * residual c.selectedPrefix)).sum)).sum *
      Real.log (N:ℝ)/singularSeries N =
      (states.map (fun s => ((candidates s).map (fun c =>
        (c.selectedPrefix.map weight).prod * residual c.selectedPrefix *
          (Real.log (N:ℝ)/singularSeries N))).sum)).sum := by
    simp only [List.sum_map_mul_right]
    ring
  rw [hn]
  have heq : (states.map (fun s => ((candidates s).map (fun c =>
      (c.selectedPrefix.map weight).prod * residual c.selectedPrefix *
        (Real.log (N:ℝ)/singularSeries N))).sum)).sum =
      (states.map (fun s => ((candidates s).map (fun c =>
        (c.selectedPrefix.map weight).prod *
          literalTupleDifference (Q4 d m N finite) (Q5 d m N finite) N cap
            (primeHistoryTuple 5 c.selectedPrefix))).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    have hlen := (actualPrimeNextSelection_geometry 4 (parent d m N finite) N cap z s hs c hc).1
    rw [P1CorrectedFifthCausalTupleDictionary.literalTupleDifference_history _ _ _ _ _ hlen]
    dsimp [residual]
    ring
  rw [heq]
  exact actualPrimeFrontier_candidates_weighted_sum_eq_tuple_sum 4 (parent d m N finite)
    weight N cap 0 z (literalTupleDifference (Q4 d m N finite) (Q5 d m N finite) N cap)

/-- Same physical fourth and fifth row banks, with their true finite or
ideal common ancestor. The intermediate fourth polynomial cancels. -/
theorem late_density_telescope (d : OriginalData) (m N cap : ℕ) (finite : Bool)
    (hN : 1 ≤ (N:ℝ)) (z : ℝ) :
    (poly (parent d m N finite) N cap z - poly (policy5 d m N finite) N cap z) *
      Real.log (N:ℝ) / singularSeries N =
      charge4 d m N cap finite z + charge5 d m N cap finite z := by
  rw [←fourth_density_identity d m N cap finite hN z,←fifth_density_identity d m N cap finite hN z]
  ring

end
end ImbalancedChen.P1HistoricalFifthFiniteFallbackLateLedger
