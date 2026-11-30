import ImbalancedChen.P1HistoricalFifthFiniteFallbackUntruncatedPayment
import ImbalancedChen.ActualOwnCubeTupleDictionary
import ImbalancedChen.FirstExitAdmittedFrontierTuples
import ImbalancedChen.P5OriginalCommonRefinedPreservation

/-! Actual finite/ideal common-third chronology.  Rank-three admission
uses the second cap, whereas descendants use the third cap.  A rejected
old third node in the third fallback region remains rejected. -/
namespace ImbalancedChen.P1HistoricalFifthFiniteFallbackSignedTree
noncomputable section
open scoped Classical BigOperators
open VariableEnvelope
open P5OriginalCommonRefinedConstructor (OriginalData old3 common3 fallback23 originalSeed fallbackSeed lambda3)
open P5OriginalCommonRefinedPreservation
open P5OriginalAboveMuThirdLowerPhysicalCoefficient
open P1HistoricalFifthFiniteFallbackPolicy
open P1HistoricalFifthFiniteFallbackGuardPayment
open P1HistoricalFifthFiniteFallbackPayment (history)
open P1HistoricalFifthFiniteFallbackBoundaryPayment (actual_history_points guarded2 guarded3 cube)
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

abbrev weight (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)

def base (d : OriginalData) (m : ℕ) (N : ℝ) (finite : Bool) : Bool → List ℕ → Bool :=
  if finite then finiteBase d m N else common3 d N

def cap2 (d : OriginalData) (m : ℕ) (N : ℝ) (finite : Bool) (pre : List ℕ) : ℝ :=
  if finite then retainedCap (originalSeed d N pre) (secondRead m N pre)
  else if secondGuard N pre then max (originalSeed d N pre) (v (point N 2 pre 1))
  else originalSeed d N pre

def cap3 (d : OriginalData) (m : ℕ) (N : ℝ) (finite : Bool) (pre : List ℕ) : ℝ :=
  if thirdGuard N pre then
    if finite then retainedCap (originalSeed d N pre) (thirdRead m N pre)
    else max (originalSeed d N pre) (v (point N 3 pre 1+point N 3 pre 2))
  else cap2 d m N finite pre

private theorem upper_or_eq_max (N a b : ℝ) (hN : 1 ≤ N)
    (pos : Bool) (pre : List ℕ) :
    (ordinaryParityRosserPolicy false (N^a) pos pre ||
      ordinaryParityRosserPolicy false (N^b) pos pre) =
    ordinaryParityRosserPolicy false (N^(max a b)) pos pre := by
  have h (Q R : ℝ) (hQR : Q ≤ R) :
      (ordinaryParityRosserPolicy false Q pos pre ||
        ordinaryParityRosserPolicy false R pos pre) =
        ordinaryParityRosserPolicy false R pos pre := by
    cases pos
    · by_cases hq : ordinaryRosserPrefixAdmissible false Q pre
      · have hr := ordinaryRosserPrefixAdmissible_mono false pre hQR hq
        simp [ordinaryParityRosserPolicy,oddFirstExitPolicy,hq,hr]
      · simp [ordinaryParityRosserPolicy,oddFirstExitPolicy,hq]
    · simp [ordinaryParityRosserPolicy,oddFirstExitPolicy]
  by_cases hab : a ≤ b
  · rw [max_eq_right hab]
    exact h _ _ (Real.rpow_le_rpow_of_exponent_le hN hab)
  · rw [max_eq_left (le_of_not_ge hab),Bool.or_comm]
    exact h _ _ (Real.rpow_le_rpow_of_exponent_le hN (le_of_not_ge hab))

private theorem upper_or_read (N a : ℝ) (hN : 1 ≤ N) (o : Option ℚ)
    (pos : Bool) (pre : List ℕ) :
    (ordinaryParityRosserPolicy false (N^a) pos pre ||
      match o with
      | some c => ordinaryParityRosserPolicy false (N^(c:ℝ)) pos pre
      | none => false) =
      ordinaryParityRosserPolicy false (N^retainedCap a o) pos pre := by
  cases o with
  | none => simp [retainedCap]
  | some c => exact upper_or_eq_max N a (c:ℝ) hN pos pre

theorem base_through_two (d : OriginalData) (m : ℕ) (N : ℝ) (finite pos : Bool)
    (pre : List ℕ) (hlen : pre.length ≤ 2) :
    base d m N finite pos pre = old3 d N pos pre := by
  cases finite
  · exact common3_through_two d N pos pre hlen
  · simp [base,finiteBase,finiteRead,hlen]

theorem base_even (d : OriginalData) (m : ℕ) (N : ℝ) (finite : Bool) (pre : List ℕ) :
    base d m N finite true pre = true := by
  have ho : old3 d N true pre = true := HistoricalThirdCoarse.policy_even _ _ _ _ _ _
  cases finite <;> simp [base,common3,finiteBase,ho]

theorem base_rank_three (d : OriginalData) (m : ℕ) (N : ℝ) (hN : 1 ≤ N)
    (finite pos : Bool) (pre : List ℕ) (hlen : pre.length = 3) :
    base d m N finite pos pre =
      ordinaryParityRosserPolicy false (N^cap2 d m N finite pre) pos pre := by
  have h2 : ¬pre.length ≤ 2 := by omega
  have h3 : pre.length ≤ 3 := hlen.le
  cases finite
  · change (old3 d N pos pre || fallback23 d N pos pre) = _
    rw [old3_after_two d N pos pre (by omega)]
    by_cases hg : secondGuard N pre
    · simp only [cap2,Bool.false_eq_true,if_false,if_pos hg,fallback23,
        finalPolicy,firstExitDepthSplicePolicy,if_pos h3,secondPolicy,if_neg h2,
        secondReplacement,point]
      exact upper_or_eq_max N _ _ hN pos pre
    · simp only [cap2,Bool.false_eq_true,if_false,if_neg hg,fallback23,
        finalPolicy,firstExitDepthSplicePolicy,if_pos h3,secondPolicy,if_neg h2,
        secondReplacement,oldPolicy]
      change (ordinaryParityRosserPolicy false (N^originalSeed d N pre) pos pre ||
        old3 d N pos pre) = _
      rw [old3_after_two d N pos pre (by omega),Bool.or_self]
  · unfold base finiteBase finiteRead cap2
    simp only [if_true,if_neg h2,if_pos h3]
    rw [old3_after_two d N pos pre (by omega)]
    exact upper_or_read N _ hN _ pos pre

theorem base_after_three (d : OriginalData) (m : ℕ) (N : ℝ) (hN : 1 ≤ N)
    (finite pos : Bool) (pre : List ℕ) (hlen : 3 < pre.length) :
    base d m N finite pos pre =
      ordinaryParityRosserPolicy false (N^cap3 d m N finite pre) pos pre := by
  have h2 : ¬pre.length ≤ 2 := by omega
  have h3 : ¬pre.length ≤ 3 := by omega
  cases finite
  · change common3 d N pos pre = _
    rw [common3_after_three d N hN pos pre hlen]
    simp only [cap3,cap2,lambda3,fallbackSeed,Bool.false_eq_true,if_false,point]
    split_ifs <;> simp
  · unfold base finiteBase finiteRead cap3 cap2
    simp only [if_true,if_neg h2,if_neg h3]
    rw [old3_after_two d N pos pre (by omega)]
    by_cases hg : thirdGuard N pre
    · simp only [if_pos hg]
      exact upper_or_read N _ hN _ pos pre
    · simp only [if_neg hg]
      exact upper_or_read N _ hN _ pos pre

theorem second_third_disjoint (N : ℝ) (pre : List ℕ) (hlen : 3 ≤ pre.length)
    (h2 : secondGuard N pre) (h3 : thirdGuard N pre) : False := by
  let t := point N 3 pre
  have hlen3 : (rosserAncestor 3 pre).length = 3 := by simp [hlen]
  have he (i : Fin 2) : point N 2 pre i = t (i.castLE (by decide : 2≤3)) := by
    have h := primeHistoryLogCoordinates_ancestor N hlen3 (by decide : 2≤3) i
    rw [rosserAncestor_nested 2 3 (by decide)] at h
    exact h
  change SecondRegion (point N 2 pre 0) (point N 2 pre 1) at h2
  rw [he 0,he 1] at h2
  change SecondRegion (t 0) (t 1) at h2
  exact above_mu_regions_disjoint h2 h3

theorem cap2_of_third (d : OriginalData) (m : ℕ) (N : ℝ)
    (finite : Bool) (pre : List ℕ) (hlen : 3 ≤ pre.length)
    (hg : thirdGuard N pre) : cap2 d m N finite pre = originalSeed d N pre := by
  have hs : ¬secondGuard N pre := fun h => second_third_disjoint N pre hlen h hg
  cases finite
  · simp [cap2,hs]
  · have hr : secondRead m N pre = none := by
      cases h : secondRead m N pre with
      | none => rfl
      | some c => exact False.elim (hs (secondRead_license h).1)
    simp [cap2,hr,retainedCap]

theorem cap2_le_cap3 (d : OriginalData) (m : ℕ) (N : ℝ)
    (finite : Bool) (pre : List ℕ) (hlen : 3 ≤ pre.length) :
    cap2 d m N finite pre ≤ cap3 d m N finite pre := by
  unfold cap3
  by_cases hg : thirdGuard N pre
  · rw [if_pos hg,cap2_of_third d m N finite pre hlen hg]
    cases finite
    · exact le_max_left _ _
    · simp only [if_true,retainedCap]
      split
      · exact le_rfl
      · exact le_max_left _ _
  · rw [if_neg hg]

theorem cap3_cons (d : OriginalData) (m : ℕ) (N : ℝ)
    (finite : Bool) (q : ℕ) (pre : List ℕ) (hlen : 3 ≤ pre.length) :
    cap3 d m N finite (q::pre) = cap3 d m N finite pre := by
  have h2 : rosserAncestor 2 (q::pre) = rosserAncestor 2 pre :=
    rosserAncestor_cons 2 q pre (by omega)
  have h3 : rosserAncestor 3 (q::pre) = rosserAncestor 3 pre :=
    rosserAncestor_cons 3 q pre hlen
  unfold cap3 cap2 originalSeed P1OriginalVariableFourthContinuation.seedExponent
    secondRead thirdRead secondGuard thirdGuard point
  rw [h2,h3]

theorem base_continuation (d : OriginalData) (m : ℕ) (N : ℝ)
    (hN : 1 ≤ N) (finite : Bool) (pre : List ℕ) (hlen : 3 ≤ pre.length)
    (pos : Bool) (mass : ℝ) (remaining : List ℕ) :
    firstExitRetainedPolynomial (base d m N finite) weight pre pos mass remaining =
      firstExitRetainedPolynomial
        (ordinaryParityRosserPolicy false (N^cap3 d m N finite pre))
        weight pre pos mass remaining := by
  induction remaining generalizing pre pos mass with
  | nil => rfl
  | cons p ps ih =>
    have hp : 3 < (p::pre).length := by simp; omega
    have h := base_after_three d m N hN finite (!pos) (p::pre) hp
    rw [cap3_cons d m N finite p pre hlen] at h
    simp only [firstExitRetainedPolynomial,h,ih pre hlen pos mass,
      ih (p::pre) hp.le (!pos) (mass*weight p),cap3_cons d m N finite p pre hlen]

private theorem p1_upper_three_iff (Q : ℝ) (p1 p2 p3 : ℕ)
    (h3 : 0 < p3) (h32 : p3 < p2) (h21 : p2 < p1) :
    ordinaryRosserPrefixAdmissible false Q [p3, p2, p1] ↔
      (p1 : ℝ) ^ 3 < Q ∧ (p1 : ℝ) * p2 * p3 ^ 3 < Q := by
  have h31 := h32.trans h21
  let S : Finset ℕ := {p3, p2, p1}
  have hf1 : S.filter (fun p => p1 ≤ p) = {p1} := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hf2 : S.filter (fun p => p2 ≤ p) = {p2, p1} := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hf3 : S.filter (fun p => p3 ≤ p) = S := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hu : UpperAdmissibleSet Q [p3, p2, p1].toFinset ↔
      (p1 : ℝ) ^ 3 < Q ∧ (p1 : ℝ) * p2 * p3 ^ 3 < Q := by
    simp only [List.toFinset_cons, List.toFinset_nil]
    change UpperAdmissibleSet Q S ↔ _
    simp only [UpperAdmissibleSet, S, Finset.forall_mem_insert,
      Finset.mem_singleton, forall_eq]
    rw [hf1, hf2, hf3]
    norm_num [S, h32.ne, h21.ne, h31.ne, Nat.cast_mul,
      pow_succ, mul_comm, mul_left_comm, mul_assoc, and_comm]
  have hs : (1 : ℝ) ≤ (p3 : ℝ) ^ 2 := by
    have h : (1 : ℝ) ≤ p3 := by exact_mod_cast h3
    nlinarith
  have hp : (([p3, p2, p1].prod : ℕ) : ℝ) ≤
      (p1 : ℝ) * p2 * p3 ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hs
      (by positivity : (0 : ℝ) ≤ (p1 : ℝ) * p2 * p3)
    simp only [List.prod_cons, List.prod_nil, Nat.cast_mul, mul_one]
    nlinarith only [h]
  simp only [ordinaryRosserPrefixAdmissible, Bool.false_eq_true, if_false, hu]
  exact ⟨fun h => h.2, fun h => ⟨hp.trans_lt h.2, h⟩⟩


/-- The unchanged first cube of every real candidate triple is paid by
the original coarse cell or by the original initial cap. -/
theorem originalSeed_first_cube (d : OriginalData) (N : ℝ)
    (he : 0 < (d.e:ℝ)) (hes : (d.e:ℝ) < (3/256:ℝ)/100)
    (hchi : d.chi < (d.e:ℝ)/10) (hN : 1 < N)
    (pre : List ℕ) (hlen : pre.length = 3)
    (hpos : ∀ p ∈ pre, 0 < p)
    (hx : primeHistoryLogCoordinates N 3 pre 0 < 19/96) :
    (primeHistoryTuple 3 pre 0:ℝ)^3 < N^originalSeed d N pre := by
  have hmargin : 3*primeHistoryLogCoordinates N 3 pre 0 < originalSeed d N pre := by
    unfold originalSeed P1OriginalVariableFourthContinuation.seedExponent
    rw [rosserAncestor_self_of_length 3 pre hlen]
    unfold P1CoarseFirstCubeFallbackMargin.effectiveExponent
    split_ifs with hs
    · obtain ⟨j,hj,ht⟩ := hs.2
      exact P1CoarseFirstCubeFallbackMargin.selected_first_exponent_strict
        (d.e:ℝ) d.chi he hes hchi d.m N pre j hj ht
    · unfold HistoricalThirdCoarse.initial extendedDistributionCap
      linarith
  exact first_cube_lt_level_of_exponent _ hN
    (rpow_primeHistoryLogCoordinates N hN hlen hpos (0:Fin 3)).ge hmargin

theorem seed_le_cap2 (d : OriginalData) (m : ℕ) (N : ℝ)
    (finite : Bool) (pre : List ℕ) :
    originalSeed d N pre ≤ cap2 d m N finite pre := by
  unfold cap2
  cases finite
  · simp only [Bool.false_eq_true,if_false]
    split
    · exact le_max_left _ _
    · exact le_rfl
  · simp only [if_true,retainedCap]
    split
    · exact le_rfl
    · exact le_max_left _ _

/-- Both policies can be evaluated on the SAME unrestricted before-third
candidate list. The original second-level frontier is unchanged. -/
def beforeThirdPolicy (parent : Bool → List ℕ → Bool) : Bool → List ℕ → Bool :=
  firstExitDepthSplicePolicy 2 parent (fun _ _ => true)

def admittedNode (P : Bool → List ℕ → Bool) (s : FirstExitDepthState ℕ) : ℝ :=
  if P s.positive s.selectedPrefix = true then
    firstExitRetainedPolynomial P weight s.selectedPrefix s.positive s.mass s.remaining
  else 0

def candidates (d : OriginalData) (N : ℕ) :=
  firstExitDepthFrontier 3 (beforeThirdPolicy (old3 d N)) weight [] true 1
    (roughPrimeUniverse N N 0 ((N:ℝ)^(19/96:ℝ)))

def candidateTuples (d : OriginalData) (N : ℕ) :=
  firstExitAdmittedTuples 3 (beforeThirdPolicy (old3 d N))
    (roughPrimeUniverse N N 0 ((N:ℝ)^(19/96:ℝ)))

def raw (d : OriginalData) (m N : ℕ) (finite : Bool) : ℝ :=
  reciprocalTotientDensity
    (fixedRoughSupport (base d m N finite false) N N 0 ((N:ℝ)^(19/96:ℝ)))
    (fixedRoughCoefficient (base d m N finite false) N N 0 ((N:ℝ)^(19/96:ℝ)))

theorem raw_eq_polynomial (d : OriginalData) (m N : ℕ) (finite : Bool) :
    raw d m N finite =
      firstExitRetainedPolynomial (base d m N finite) weight [] true 1
        (roughPrimeUniverse N N 0 ((N:ℝ)^(19/96:ℝ))) :=
  (UpperPolicyFiniteBridge.firstExitRetainedPolynomial_eq_fixedRoughDensity_of_even_retained
    _ (base_even d m N finite) _ _ _ _).symm

/-- Original before-admission identity, specialized to the two actual
common-third policies and the literal reciprocal-prime polynomial. -/
private theorem difference_before_third (d : OriginalData) (m : ℕ) (N : ℝ)
    (pre : List ℕ) (hlen : pre.length ≤ 2)
    (positive : Bool) (mass : ℝ) (remaining : List ℕ) :
    firstExitRetainedPolynomial (base d m N false) weight pre positive mass remaining -
      firstExitRetainedPolynomial (base d m N true) weight pre positive mass remaining =
      ((firstExitDepthFrontier 3 (beforeThirdPolicy (old3 d N)) weight pre positive mass remaining).map
        (fun s => admittedNode (base d m N false) s-admittedNode (base d m N true) s)).sum := by
  induction remaining generalizing pre positive mass with
  | nil =>
      have hb : ¬3 ≤ pre.length := by omega
      simp [firstExitRetainedPolynomial,firstExitDepthFrontier,hb]
  | cons p ps ih =>
      have hb : ¬3 ≤ pre.length := by omega
      have hs := ih pre hlen positive mass
      by_cases hh : pre.length = 2
      · have hc : beforeThirdPolicy (old3 d N) (!positive) (p::pre) = true := by
          simp [beforeThirdPolicy,firstExitDepthSplicePolicy,hh]
        have hf : firstExitDepthFrontier 3 (beforeThirdPolicy (old3 d N)) weight
            (p::pre) (!positive) (mass*weight p) ps =
            [⟨p::pre,!positive,mass*weight p,ps⟩] := by
          cases ps <;> simp [firstExitDepthFrontier,hh]
        simp only [firstExitRetainedPolynomial,firstExitDepthFrontier,if_neg hb,if_pos hc,hf,
          List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        dsimp only [admittedNode] at hs ⊢
        linarith only [hs]
      · have hnext : (p::pre).length ≤ 2 := by simp only [List.length_cons]; omega
        have ho := base_through_two d m N true (!positive) (p::pre) hnext
        have hn := base_through_two d m N false (!positive) (p::pre) hnext
        have hpc : beforeThirdPolicy (old3 d N) (!positive) (p::pre) =
            old3 d N (!positive) (p::pre) := by
          simp only [beforeThirdPolicy,firstExitDepthSplicePolicy,if_pos hnext]
        by_cases hp : old3 d N (!positive) (p::pre) = true
        · have ht := ih (p::pre) hnext (!positive) (mass*weight p)
          simp only [firstExitRetainedPolynomial,ho,hn,if_pos hp,firstExitDepthFrontier,
            if_neg hb,hpc,List.map_append,List.sum_append]
          linarith only [hs,ht]
        · simpa only [firstExitRetainedPolynomial,ho,hn,if_neg hp,add_zero,
            firstExitDepthFrontier,if_neg hb,hpc,List.append_nil] using hs

theorem raw_difference_eq_candidates (d : OriginalData) (m N : ℕ) :
    raw d m N false-raw d m N true =
      ((candidates d N).map (fun s =>
        admittedNode (base d m N false) s-admittedNode (base d m N true) s)).sum := by
  rw [raw_eq_polynomial,raw_eq_polynomial]
  exact difference_before_third d m N [] (by simp) true 1 _

theorem candidate_mem_cube (d : OriginalData) (N : ℕ) (hN : 1 < N)
    {p : Fin 3 → ℕ} (hp : p ∈ candidateTuples d N) :
    p ∈ cube 0 N := by
  have hm := (mem_firstExitAdmittedTuples_iff_of_decreasing 3
    (beforeThirdPolicy (old3 d N)) (roughPrimeUniverse N N 0 ((N:ℝ)^(19/96:ℝ)))
    (roughPrimeUniverse_pairwise_gt _ _ _ _) p).mp hp
  apply mem_actualPrimeBoxTuples_iff.mpr
  intro i
  have hi := mem_roughPrimeUniverse.mp (hm.2.1 i)
  refine ⟨hi.2.1,hi.2.2.1,?_,hi.2.2.2.2⟩
  rw [Real.rpow_zero]
  exact_mod_cast hi.2.1.one_lt.le

theorem candidate_tuple_mem (d : OriginalData) (N : ℕ)
    (s : FirstExitDepthState ℕ) (hs : s ∈ candidates d N) :
    primeHistoryTuple 3 s.selectedPrefix ∈ candidateTuples d N := by
  have H := firstExitRootFrontier_admitted_tuple_perm 3
    (beforeThirdPolicy (old3 d N)) weight
    (roughPrimeUniverse N N 0 ((N:ℝ)^(19/96:ℝ)))
  change _ ∈ ((firstExitAdmittedChoices 3 (beforeThirdPolicy (old3 d N))
    [] true (roughPrimeUniverse N N 0 ((N:ℝ)^(19/96:ℝ)))).map
      (fun p => primeHistoryTuple 3 p.reverse)).toFinset
  apply List.mem_toFinset.mpr
  apply H.mem_iff.mp
  exact List.mem_map.mpr ⟨s,hs,rfl⟩

/-- Chronological third candidate: a third-guard hit keeps the old
admission test. Every other hit evaluates its own cube at the actual
post-level. No previously rejected third node is removed from the list. -/
def nodeResidual (d : OriginalData) (m N : ℕ) (finite : Bool) (pre : List ℕ) : ℝ :=
  if thirdGuard (N:ℝ) pre ∧ old3 d N false pre = false then 0
  else actualOwnCubeGatedMinusDensity N N (fun p => (N:ℝ)^cap3 d m N finite p) pre

theorem admittedNode_eq_minus_residual (d : OriginalData) (m N : ℕ)
    (he : 0 < (d.e:ℝ)) (hes : (d.e:ℝ) < (3/256:ℝ)/100)
    (hchi : d.chi < (d.e:ℝ)/10) (hN : 1 < N)
    (finite : Bool) (s : FirstExitDepthState ℕ) (hs : s ∈ candidates d N) :
    admittedNode (base d m N finite) s =
      -s.mass * nodeResidual d m N finite s.selectedPrefix := by
  obtain ⟨hlen,hsort,hprod,hcut,hrem,hsign,hmass⟩ :=
    actualPrimeFrontier_geometry 3 (by omega) (beforeThirdPolicy (old3 d N))
      N N ((N:ℝ)^(19/96:ℝ)) s hs
  let p := primeHistoryTuple 3 s.selectedPrefix
  have hp : p ∈ candidateTuples d N := candidate_tuple_mem d N s hs
  have hbox := candidate_mem_cube d N hN hp
  have hpi := mem_actualPrimeBoxTuples_iff.mp hbox
  have hlogs := ((mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hbox).2
  have hpos : ∀ q ∈ s.selectedPrefix, 0 < q := by
    intro q hq
    have heq := primeHistoryTuple_ofFn hlen
    have hmem : q ∈ List.ofFn p := by
      rw [heq]
      exact List.mem_reverse.mpr hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hmem
    exact (hpi i).1.pos
  have hpre : s.selectedPrefix = [p 2,p 1,p 0] := by
    simpa [p,List.ofFn_succ] using (primeHistoryTuple_reverse_ofFn hlen).symm
  have hord : StrictAnti p := ((mem_firstExitAdmittedTuples_iff_of_decreasing 3
    (beforeThirdPolicy (old3 d N)) (roughPrimeUniverse N N 0 ((N:ℝ)^(19/96:ℝ)))
    (roughPrimeUniverse_pairwise_gt _ _ _ _) p).mp hp).1
  have hNr : (1:ℝ) < N := by exact_mod_cast hN
  have hx : primeHistoryLogCoordinates (N:ℝ) 3 s.selectedPrefix 0 < 19/96 :=
    (mem_logPrimeBox.mp hlogs 0).2
  have hf := originalSeed_first_cube d N he hes hchi hNr s.selectedPrefix hlen hpos hx
  have hfirst : (p 0:ℝ)^3 < (N:ℝ)^cap2 d m N finite s.selectedPrefix :=
    hf.trans_le (Real.rpow_le_rpow_of_exponent_le hNr.le (seed_le_cap2 d m N finite _))
  have hlevel : (N:ℝ)^cap2 d m N finite s.selectedPrefix ≤
      (N:ℝ)^cap3 d m N finite s.selectedPrefix :=
    Real.rpow_le_rpow_of_exponent_le hNr.le (cap2_le_cap3 d m N finite _ hlen.ge)
  have hfalse : s.positive = false := by
    have hpar := signedTreeCoefficient_evenListLength_eq_negOnePow s.selectedPrefix (1:ℝ)
    cases hb : evenListLength s.selectedPrefix with
    | false => exact hsign.trans hb
    | true =>
      rw [hb,hlen] at hpar
      norm_num [signedTreeCoefficient] at hpar
  have hcube (Q : ℝ) (hf : (p 0:ℝ)^3 < Q) :
      ordinaryRosserPrefixAdmissible false Q s.selectedPrefix ↔
        (s.selectedPrefix.prod:ℝ)*(s.selectedPrefix.headD 0:ℝ)^2 < Q := by
    rw [hpre,p1_upper_three_iff Q (p 0) (p 1) (p 2) (hpi 2).1.pos
      (hord (by decide : (1:Fin 3)<2)) (hord (by decide : (0:Fin 3)<1))]
    have heq : (([p 2,p 1,p 0].prod:ℕ):ℝ)*
        ([p 2,p 1,p 0].headD 0:ℝ)^2 = (p 0:ℝ)*p 1*(p 2:ℝ)^3 := by
      simp only [List.prod_cons,List.prod_nil,List.headD_cons,Nat.cast_mul,mul_one]
      ring
    rw [heq]
    exact and_iff_right hf
  let Q := (N:ℝ)^cap2 d m N finite s.selectedPrefix
  let Q' := (N:ℝ)^cap3 d m N finite s.selectedPrefix
  have htest : base d m N finite s.positive s.selectedPrefix = true ↔
      ordinaryRosserPrefixAdmissible false Q s.selectedPrefix := by
    rw [hfalse,base_rank_three d m N hNr.le finite false _ hlen]
    simp [ordinaryParityRosserPolicy,oddFirstExitPolicy,Q]
  have hthirdtest (hg : thirdGuard (N:ℝ) s.selectedPrefix) :
      base d m N finite s.positive s.selectedPrefix = old3 d N false s.selectedPrefix := by
    rw [hfalse,base_rank_three d m N hNr.le finite false _ hlen,
      cap2_of_third d m N finite _ hlen.ge hg,old3_after_two d N false _ (by omega)]
  by_cases ha : base d m N finite s.positive s.selectedPrefix = true
  · have hadm := htest.mp ha
    have hadm' := ordinaryRosserPrefixAdmissible_mono false _ hlevel hadm
    have hg := (hcube Q' (hfirst.trans_le hlevel)).mp hadm'
    have hmask : ¬(thirdGuard (N:ℝ) s.selectedPrefix ∧ old3 d N false s.selectedPrefix = false) := by
      rintro ⟨ht,ho⟩
      rw [hthirdtest ht,ho] at ha
      contradiction
    rw [admittedNode,if_pos ha,
      base_continuation d m N hNr.le finite _ hlen.ge]
    change firstExitRetainedPolynomial (ordinaryParityRosserPolicy false Q') weight
      s.selectedPrefix s.positive s.mass s.remaining = _
    rw [hrem,firstExitRetainedPolynomial_ordinaryParityRosser_continuation_actualDensity
      false N N _ Q' _ hadm' hsort hprod (by intro h; rw [h] at hlen; contradiction)
      hcut _ _ hsign]
    simp only [nodeResidual,if_neg hmask,actualOwnCubeGatedMinusDensity,
      hlen,ordinaryRosserResidualLower,show ¬Even (3:ℕ) by decide,if_true,if_false,
      Bool.false_eq_true,hfalse,signedTreeCoefficient]
    change -s.mass * actualSmallRosserMinusDensity N N _ (Q' / _) =
      -s.mass * (if (s.selectedPrefix.prod:ℝ)*(s.selectedPrefix.headD 0:ℝ)^2<Q'
        then actualSmallRosserMinusDensity N N _ (Q' / _) else 0)
    rw [if_pos hg]
  · rw [admittedNode,if_neg ha]
    by_cases ht : thirdGuard (N:ℝ) s.selectedPrefix
    · have ho : old3 d N false s.selectedPrefix = false := by
        rw [hthirdtest ht] at ha
        cases h : old3 d N false s.selectedPrefix <;> simp_all
      simp [nodeResidual,ht,ho]
    · have hfail : ¬(s.selectedPrefix.prod:ℝ)*(s.selectedPrefix.headD 0:ℝ)^2<Q := by
        intro hg
        exact ha (htest.mpr ((hcube Q hfirst).mpr hg))
      simp only [nodeResidual,ht,false_and,if_false,actualOwnCubeGatedMinusDensity,cap3,if_neg ht]
      change 0 = -s.mass * (if (s.selectedPrefix.prod:ℝ)*(s.selectedPrefix.headD 0:ℝ)^2<Q
        then _ else 0)
      rw [if_neg hfail,mul_zero]

/-- The tuple formula keeps the old rank-three test on the third
guard, and its own (possibly restored) test on the second guard. -/
def normalizedRow (d : OriginalData) (m N : ℕ) (p : Fin 3 → ℕ) : ℝ :=
  if thirdGuard (N:ℝ) (history p) then
    if old3 d N false (history p) = true then
      actualPrimeTupleOwnCubeMinus N N (finiteCap d true m N p) p -
        actualPrimeTupleOwnCubeMinus N N (idealCap d true N p) p
    else 0
  else if secondGuard (N:ℝ) (history p) then
    actualPrimeTupleOwnCubeMinus N N (finiteCap d false m N p) p -
      actualPrimeTupleOwnCubeMinus N N (idealCap d false N p) p
  else 0

theorem cap3_eq_actual_caps (d : OriginalData) (m N : ℕ) (p : Fin 3 → ℕ) :
    (thirdGuard (N:ℝ) (history p) →
      cap3 d m N true (history p) = finiteCap d true m N p ∧
      cap3 d m N false (history p) = idealCap d true N p) ∧
    (¬thirdGuard (N:ℝ) (history p) → secondGuard (N:ℝ) (history p) →
      cap3 d m N true (history p) = finiteCap d false m N p ∧
      cap3 d m N false (history p) = idealCap d false N p) ∧
    (¬thirdGuard (N:ℝ) (history p) → ¬secondGuard (N:ℝ) (history p) →
      cap3 d m N true (history p) = cap3 d m N false (history p)) := by
  refine ⟨?_,?_,?_⟩
  · intro ht
    simp [cap3,ht,finiteCap,idealCap,readAt,idealAt]
  · intro ht hs
    simp [cap3,cap2,ht,hs,finiteCap,idealCap,readAt,idealAt]
  · intro ht hs
    have hr : secondRead m (N:ℝ) (history p) = none := by
      cases h : secondRead m (N:ℝ) (history p) with
      | none => rfl
      | some c => exact False.elim (hs (secondRead_license h).1)
    simp [cap3,cap2,ht,hs,hr,retainedCap]

theorem normalized_node_difference (d : OriginalData) (m N : ℕ)
    (he : 0 < (d.e:ℝ)) (hes : (d.e:ℝ) < (3/256:ℝ)/100)
    (hchi : d.chi < (d.e:ℝ)/10) (hN : 1 < N)
    (s : FirstExitDepthState ℕ) (hs : s ∈ candidates d N) :
    (admittedNode (base d m N false) s-admittedNode (base d m N true) s)*
        Real.log (N:ℝ)/singularSeries N =
      (s.selectedPrefix.map weight).prod *
        normalizedRow d m N (primeHistoryTuple 3 s.selectedPrefix) := by
  obtain ⟨hlen,_,_,_,_,_,hmass⟩ :=
    actualPrimeFrontier_geometry 3 (by omega) (beforeThirdPolicy (old3 d N))
      N N ((N:ℝ)^(19/96:ℝ)) s hs
  let p := primeHistoryTuple 3 s.selectedPrefix
  have hpre : history p = s.selectedPrefix := by
    simpa [p,history,List.ofFn_succ] using (primeHistoryTuple_reverse_ofFn hlen)
  have H := cap3_eq_actual_caps d m N p
  rw [hpre] at H
  rw [admittedNode_eq_minus_residual d m N he hes hchi hN false s hs,
    admittedNode_eq_minus_residual d m N he hes hchi hN true s hs,←hmass]
  have hres (finite : Bool) :
      actualOwnCubeGatedMinusDensity N N
        (fun q => (N:ℝ)^cap3 d m N finite q) s.selectedPrefix *
        Real.log (N:ℝ)/singularSeries N =
      actualPrimeTupleOwnCubeMinus N N (cap3 d m N finite s.selectedPrefix) p := by
    exact (actualPrimeTupleOwnCubeMinus_primeHistoryTuple N N _ hlen).symm
  change _ = s.mass * normalizedRow d m N p
  unfold normalizedRow nodeResidual
  rw [hpre]
  by_cases ht : thirdGuard (N:ℝ) s.selectedPrefix
  · obtain ⟨hfin,hideal⟩ := H.1 ht
    by_cases ho : old3 d N false s.selectedPrefix = true
    · have hmask : ¬(thirdGuard (N:ℝ) s.selectedPrefix ∧ old3 d N false s.selectedPrefix = false) := by
        simp [ht,ho]
      rw [if_neg hmask,if_neg hmask,if_pos ht,if_pos ho]
      rw [←hfin,←hideal,←hres true,←hres false]
      ring
    · have hf : old3 d N false s.selectedPrefix = false := by
        cases h : old3 d N false s.selectedPrefix <;> simp_all
      simp [ht,hf]
  · have hmask : ¬(thirdGuard (N:ℝ) s.selectedPrefix ∧ old3 d N false s.selectedPrefix = false) :=
      fun h => ht h.1
    rw [if_neg hmask,if_neg hmask,if_neg ht]
    by_cases hg : secondGuard (N:ℝ) s.selectedPrefix
    · obtain ⟨hfin,hideal⟩ := H.2.1 ht hg
      rw [if_pos hg,←hfin,←hideal,←hres true,←hres false]
      ring
    · rw [if_neg hg]
      have heq := H.2.2 ht hg
      have hh : actualOwnCubeGatedMinusDensity N N
          (fun q => (N:ℝ)^cap3 d m N true q) s.selectedPrefix =
          actualOwnCubeGatedMinusDensity N N
          (fun q => (N:ℝ)^cap3 d m N false q) s.selectedPrefix := by
        simp only [actualOwnCubeGatedMinusDensity,heq]
      rw [hh]
      ring

theorem normalized_raw_difference_eq_tuple_sum (d : OriginalData) (m N : ℕ)
    (he : 0 < (d.e:ℝ)) (hes : (d.e:ℝ) < (3/256:ℝ)/100)
    (hchi : d.chi < (d.e:ℝ)/10) (hN : 1 < N) :
    (raw d m N false-raw d m N true)*Real.log (N:ℝ)/singularSeries N =
      ∑ p ∈ candidateTuples d N, (∏ i,weight (p i))*normalizedRow d m N p := by
  rw [raw_difference_eq_candidates]
  let f := fun s : FirstExitDepthState ℕ =>
    admittedNode (base d m N false) s-admittedNode (base d m N true) s
  have hnorm (L : List (FirstExitDepthState ℕ)) :
      (L.map f).sum*Real.log (N:ℝ)/singularSeries N =
        (L.map (fun s => f s*Real.log (N:ℝ)/singularSeries N)).sum := by
    induction L with
    | nil => simp
    | cons s L ih =>
      simp only [List.map_cons,List.sum_cons,←ih]
      ring
  rw [hnorm]
  have heq : ((candidates d N).map (fun s => f s*Real.log (N:ℝ)/singularSeries N)).sum =
      ((candidates d N).map (fun s =>
        (s.selectedPrefix.map weight).prod*normalizedRow d m N (primeHistoryTuple 3 s.selectedPrefix))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs
    exact normalized_node_difference d m N he hes hchi hN s hs
  rw [heq]
  exact firstExitRootFrontier_weighted_sum_eq_admitted_tuple_sum 3
    (beforeThirdPolicy (old3 d N)) weight _ (roughPrimeUniverse_nodup _ _ _ _)
    (normalizedRow d m N)

/-- Both real guarded residual defects dominate the signed candidate row.
The old-admission mask may only remove a third-sector term. -/
theorem abs_normalizedRow_le (d : OriginalData) (m N : ℕ) (p : Fin 3 → ℕ) :
    |normalizedRow d m N p| ≤
      (if secondGuard (N:ℝ) (history p) then
        |actualPrimeTupleOwnCubeMinus N N (finiteCap d false m N p) p -
          actualPrimeTupleOwnCubeMinus N N (idealCap d false N p) p| else 0) +
      (if thirdGuard (N:ℝ) (history p) then
        |actualPrimeTupleOwnCubeMinus N N (finiteCap d true m N p) p -
          actualPrimeTupleOwnCubeMinus N N (idealCap d true N p) p| else 0) := by
  unfold normalizedRow
  split_ifs <;> (try simp only [abs_zero,zero_add,add_zero]) <;> linarith [abs_nonneg
    (actualPrimeTupleOwnCubeMinus N N (finiteCap d false m N p) p -
      actualPrimeTupleOwnCubeMinus N N (idealCap d false N p) p),
    abs_nonneg (actualPrimeTupleOwnCubeMinus N N (finiteCap d true m N p) p -
      actualPrimeTupleOwnCubeMinus N N (idealCap d true N p) p)]

theorem abs_normalized_raw_difference_le_guardedDefect
    (d : OriginalData) (m N : ℕ)
    (he : 0 < (d.e:ℝ)) (hes : (d.e:ℝ) < (3/256:ℝ)/100)
    (hchi : d.chi < (d.e:ℝ)/10) (hN : 1 < N) :
    |(raw d m N false-raw d m N true)*Real.log (N:ℝ)/singularSeries N| ≤
      guardedDefect d false 0 m N N + guardedDefect d true 0 m N N := by
  rw [normalized_raw_difference_eq_tuple_sum d m N he hes hchi hN]
  let F (third : Bool) (p : Fin 3 → ℕ) : ℝ :=
    |actualPrimeTupleOwnCubeMinus N N (finiteCap d third m N p) p -
      actualPrimeTupleOwnCubeMinus N N (idealCap d third N p) p|
  let G (p : Fin 3 → ℕ) : ℝ :=
    (∏ i, weight (p i)) *
      ((if secondGuard (N:ℝ) (history p) then F false p else 0) +
      (if thirdGuard (N:ℝ) (history p) then F true p else 0))
  have hG (p : Fin 3 → ℕ) (hp : p ∈ cube 0 N) : 0 ≤ G p := by
    apply mul_nonneg (actualPrimeBoxWeight_nonneg hp)
    apply add_nonneg <;> split <;> first | exact abs_nonneg _ | exact le_rfl
  calc
    _ ≤ ∑ p ∈ candidateTuples d N, |(∏ i,weight (p i))*normalizedRow d m N p| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ candidateTuples d N, G p := by
      apply Finset.sum_le_sum
      intro p hp
      have hw := actualPrimeBoxWeight_nonneg (candidate_mem_cube d N hN hp)
      rw [abs_mul,abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (abs_normalizedRow_le d m N p) hw
    _ ≤ ∑ p ∈ cube 0 N,G p :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => candidate_mem_cube d N hN hp)
        (fun p hp _ => hG p hp)
    _ = guardedDefect d false 0 m N N + guardedDefect d true 0 m N N := by
      unfold guardedDefect P4AActualOwnCubeCapPayment.capDefect
      simp only [guarded,Bool.false_eq_true,if_false,if_true,guarded2,guarded3,
        Finset.sum_filter,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h2 : secondGuard (N:ℝ) (history p) <;>
        by_cases h3 : thirdGuard (N:ℝ) (history p) <;> simp [G,F,h2,h3,mul_add]

/-- The same actual zero-cutoff finite bank now pays the real signed
raw common-third density difference, not just a comparison of scalar
residuals. Later rank-five changes and presieve attachment remain separate. -/
theorem exists_actual_commonThird_raw_density_payment
    (d : OriginalData) (he : 0 < (d.e:ℝ))
    (hes : (d.e:ℝ) < (3/256:ℝ)/100) (hchi : d.chi < (d.e:ℝ)/10)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ m N0 : ℕ, 2 ≤ m ∧ 2 ≤ N0 ∧ ∀ N ≥ N0, Even N →
      |(raw d m N false-raw d m N true)*Real.log (N:ℝ)/singularSeries N| < eta := by
  have heq : 0 ≤ d.e := by exact_mod_cast he.le
  have hes' : (d.e:ℝ) ≤ 1/2048 := by linarith
  obtain ⟨m,N0,hm,hN0,H⟩ :=
    P1HistoricalFifthFiniteFallbackUntruncatedPayment.exists_joint_actual_untruncated_residual_payment
      d heq hes' eta heta
  exact ⟨m,N0,hm,hN0,fun N hN hEven =>
    (abs_normalized_raw_difference_le_guardedDefect d m N he hes hchi (by omega)).trans_lt
      (H N hN hEven)⟩

theorem exists_actual_commonThird_raw_density_eighth
    (d : OriginalData) (he : 0 < (d.e:ℝ))
    (hes : (d.e:ℝ) < (3/256:ℝ)/100) (hchi : d.chi < (d.e:ℝ)/10) :
    ∃ m N0 : ℕ, 2 ≤ m ∧ 2 ≤ N0 ∧ ∀ N ≥ N0, Even N →
      |(raw d m N false-raw d m N true)*Real.log (N:ℝ)/singularSeries N| <
        P4AAll22OriginalKLedger20261024zSourceOnly.densityReserve/8 :=
  exists_actual_commonThird_raw_density_payment d he hes hchi _
    (div_pos P4AAll22OriginalKLedger20261024zSourceOnly.densityReserve_pos (by norm_num))

end
end ImbalancedChen.P1HistoricalFifthFiniteFallbackSignedTree
