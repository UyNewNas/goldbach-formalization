import ImbalancedChen.P1HistoricalFifthFiniteFallbackLateLedger

/-! Exact separation of the original fourth/fifth archive from the
above-mu fallback.  Fifth geometry is derived from the actual indexed
archive, not assumed.  Fourth row geometry is the original admitted
producer-row licence. -/
namespace ImbalancedChen.P1HistoricalFifthFiniteFallbackArchivePreservation
noncomputable section
open scoped Classical BigOperators
open VariableEnvelope
open P5OriginalCommonRefinedConstructor (OriginalData originalSeed fallbackSeed)
open P5OriginalAboveMuThirdLowerPhysicalCoefficient
open P1HistoricalFifthFiniteFallbackPolicy
open P1HistoricalFifthFiniteFallbackSignedTree
open P1HistoricalFifthFiniteFallbackLateLedger
open P1HistoricalFifthChangedParentFallbackReduction (oldFour oldFive original_seed_le_old_five common_four_eq_max_fallback common_five_eq_max_fallback)
open P1HistoricalFifthFiniteFallbackGuardPayment (retainedCap)
open P1OriginalVariableFourthContinuation (producerEligible seedExponent_le_exponent4)
open P2OriginalFourthCapProducerInterface

abbrev firstCoord (N : ℝ) (pre : List ℕ) :=
  primeHistoryLogCoordinates N 1 (rosserAncestor 1 pre) 0

theorem firstCoord_ancestor (N : ℝ) (k : ℕ) (hk : 1 ≤ k) (pre : List ℕ) :
    firstCoord N (rosserAncestor k pre) = firstCoord N pre := by
  simp only [firstCoord,rosserAncestor_nested 1 k hk]

theorem firstCoord_eq (N : ℝ) (k : ℕ) (hk : 0 < k) (pre : List ℕ)
    (hlen : k ≤ pre.length) :
    point N k pre ⟨0,hk⟩ = firstCoord N pre := by
  have hl : (rosserAncestor k pre).length = k := by simp [hlen]
  have H := primeHistoryLogCoordinates_ancestor N hl (by omega : 1 ≤ k) (0 : Fin 1)
  have hi : (0 : Fin 1).castLE (by omega : 1 ≤ k) = ⟨0,hk⟩ := Fin.ext rfl
  rw [hi,rosserAncestor_nested 1 k (by omega)] at H
  exact H.symm

theorem guards_below (N : ℝ) (pre : List ℕ) (hlen : 3 ≤ pre.length)
    (hx : firstCoord N pre ≤ mu) : ¬secondGuard N pre ∧ ¬thirdGuard N pre := by
  constructor
  · intro hg
    have h : mu < point N 2 pre 0 := hg.1
    have H := firstCoord_eq N 2 (by decide) pre (by omega)
    change point N 2 pre 0 = firstCoord N pre at H
    rw [H] at h
    exact (not_lt_of_ge hx) h
  · intro hg
    have h : mu < point N 3 pre 0 := hg.1
    have H := firstCoord_eq N 3 (by decide) pre hlen
    change point N 3 pre 0 = firstCoord N pre at H
    rw [H] at h
    exact (not_lt_of_ge hx) h

theorem reads_below (m : ℕ) (N : ℝ) (pre : List ℕ) (hlen : 3 ≤ pre.length)
    (hx : firstCoord N pre ≤ mu) :
    secondRead m N pre = none ∧ thirdRead m N pre = none := by
  have hg := guards_below N pre hlen hx
  constructor
  · cases h : secondRead m N pre with
    | none => rfl
    | some c => exact False.elim (hg.1 (secondRead_license h).1)
  · cases h : thirdRead m N pre with
    | none => rfl
    | some c => exact False.elim (hg.2 (thirdRead_license h).1)

theorem caps_below (d : OriginalData) (m : ℕ) (N : ℝ) (pre : List ℕ)
    (hlen : 3 ≤ pre.length) (hx : firstCoord N pre ≤ mu) (finite : Bool) :
    cap2 d m N finite pre = originalSeed d N pre ∧
    cap3 d m N finite pre = originalSeed d N pre ∧
    finiteSeed d m N pre = originalSeed d N pre := by
  have hg := guards_below N pre hlen hx
  have hr := reads_below m N pre hlen hx
  have hseed : finiteSeed d m N pre = originalSeed d N pre := by
    unfold finiteSeed finiteRead
    by_cases h2 : pre.length ≤ 2
    · simp only [if_pos h2]
    · by_cases h3 : pre.length ≤ 3
      · simp only [if_neg h2,if_pos h3,hr.1]
      · simp only [if_neg h2,if_neg h3,if_neg hg.2,hr.1]
  cases finite <;> simp [cap2,cap3,retainedCap,hg.1,hg.2,hr.1,hseed]

theorem base_below_eq_old (d : OriginalData) (m : ℕ) (N : ℝ) (hN : 1 ≤ N)
    (finite pos : Bool) (pre : List ℕ) (hx : firstCoord N pre ≤ mu) :
    base d m N finite pos pre = P5OriginalCommonRefinedConstructor.old3 d N pos pre := by
  by_cases h2 : pre.length ≤ 2
  · exact base_through_two d m N finite pos pre h2
  · have H := caps_below d m N pre (by omega) hx finite
    rw [P5OriginalCommonRefinedPreservation.old3_after_two d N pos pre (by omega)]
    by_cases h3 : pre.length = 3
    · rw [base_rank_three d m N hN finite pos pre h3,H.1]
    · rw [base_after_three d m N hN finite pos pre (by omega),H.2.1]

theorem fourth_below_eq_old (d : OriginalData) (m : ℕ) (N : ℝ)
    (finite : Bool) (pre : List ℕ) (hlen : pre.length = 4) (hx : firstCoord N pre ≤ mu) :
    fourthExponent d m N finite pre = oldFour d N pre := by
  have hg := guards_below N pre (by omega) hx
  have hs : originalSeed d N pre ≤ oldFour d N pre :=
    seedExponent_le_exponent4 _ _ _ _ _ _ _ _ _
  cases finite
  · change P5OriginalCommonRefinedConstructor.exponent4 d N pre = _
    rw [common_four_eq_max_fallback]
    simp [fallbackSeed,hg.1,hg.2,max_eq_left hs]
  · change max (oldFour d N pre) (finiteSeed d m N pre) = _
    rw [(caps_below d m N pre (by omega) hx true).2.2,max_eq_left hs]

theorem fifth_below_eq_old (d : OriginalData) (m : ℕ) (N : ℝ)
    (finite : Bool) (pre : List ℕ) (hlen : pre.length = 5) (hx : firstCoord N pre ≤ mu) :
    fifthExponent d m N finite pre = oldFive d N pre := by
  let a := rosserAncestor 4 pre
  have ha : a.length = 4 := by simp [a,hlen]
  have hx' : firstCoord N a ≤ mu := by
    rw [firstCoord_ancestor N 4 (by omega) pre]; exact hx
  have hg := guards_below N a (by omega) hx'
  have hs := original_seed_le_old_five d N pre
  cases finite
  · change P5OriginalCommonRefinedConstructor.exponent5 d N pre = _
    rw [common_five_eq_max_fallback]
    change max (oldFive d N pre) (fallbackSeed d N a) = _
    simp [fallbackSeed,hg.1,hg.2,max_eq_left hs,a]
  · change max (oldFive d N pre) (finiteSeed d m N a) = _
    rw [(caps_below d m N a (by omega) hx' true).2.2,max_eq_left hs]

theorem fourth_above_eq_seed (d : OriginalData) (m : ℕ) (N : ℝ)
    (hgeometry : ∀ r ∈ d.rows4, d.licensed4 r → r.Geometry)
    (finite : Bool) (pre : List ℕ) (hlen : pre.length = 4) (hx : mu < firstCoord N pre) :
    fourthExponent d m N finite pre = cap3 d m N finite pre := by
  have ht : primeHistoryLogCoordinates N 4 pre 0 = firstCoord N pre := by
    have H := firstCoord_eq N 4 (by decide) pre hlen.ge
    change point N 4 pre 0 = firstCoord N pre at H
    simpa only [point,rosserAncestor_self_of_length 4 pre hlen] using H
  have hout : ∀ r ∈ d.rows4, ¬producerEligible d.licensed4 r (primeHistoryLogCoordinates N 4 pre) := by
    intro r hr he
    have h := (r.ordered (hgeometry r hr he.1) _ he.2).1.2.2.2
    rw [ht] at h
    exact (not_le_of_gt hx) h
  have hold : oldFour d N pre = originalSeed d N pre :=
    P1OriginalVariableFourthContinuation.exponent4_outside _ _ _ _ _ _ _ _ _ hout
  have h2 : ¬pre.length ≤ 2 := by omega
  have h3 : ¬pre.length ≤ 3 := by omega
  cases finite
  · change P5OriginalCommonRefinedConstructor.exponent4 d N pre = _
    rw [common_four_eq_max_fallback,hold]
    simp only [cap3,cap2,fallbackSeed,Bool.false_eq_true,if_false,point]
    split_ifs <;> simp
  · change max (oldFour d N pre) (finiteSeed d m N pre) = _
    rw [hold]
    simp only [finiteSeed,finiteRead,cap3,cap2,if_neg h2,if_neg h3,if_true]
    split_ifs with hg
    · cases hr : thirdRead m N pre <;> simp [retainedCap,hr]
    · cases hr : secondRead m N pre <;> simp [retainedCap,hr]

theorem fifth_above_eq_inherited
    (d : OriginalData) (m : ℕ) (N : ℝ)
    (hgeometry : ∀ r ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega d.J5 r t →
        t 0 ≤ mu)
    (finite : Bool) (pre : List ℕ) (hlen : pre.length = 5) (hx : mu < firstCoord N pre) :
    fifthExponent d m N finite pre =
      fourthExponent d m N finite (rosserAncestor 4 pre) := by
  have ht : primeHistoryLogCoordinates N 5 pre 0 = firstCoord N pre := by
    have H := firstCoord_eq N 5 (by decide) pre hlen.ge
    change point N 5 pre 0 = firstCoord N pre at H
    simpa only [point,rosserAncestor_self_of_length 5 pre hlen] using H
  have hout : ∀ r ∈ d.rows5, ¬P1OriginalVariableFifthContinuation.eligible
      d.e d.chi d.m d.omega d.J5 r (primeHistoryLogCoordinates N 5 pre) := by
    intro r hr he
    have hh := hgeometry r hr _ he
    rw [ht] at hh
    exact (not_le_of_gt hx) hh
  have hold : oldFive d N pre = oldFour d N (rosserAncestor 4 pre) :=
    P1OriginalVariableFifthContinuation.exponent5_outside _ _ _ _ _ _ _ _ _ _ hout
  cases finite
  · change P5OriginalCommonRefinedConstructor.exponent5 d N pre =
      P5OriginalCommonRefinedConstructor.exponent4 d N (rosserAncestor 4 pre)
    unfold P5OriginalCommonRefinedConstructor.exponent5
    simp only [hlen,if_true]
    exact P1OriginalVariableFourthContinuation.finiteMax_eq_seed_of_outside _ _ _ _ hout
  · change max (oldFive d N pre) (finiteSeed d m N (rosserAncestor 4 pre)) =
      max (oldFour d N (rosserAncestor 4 pre)) (finiteSeed d m N (rosserAncestor 4 pre))
    rw [hold]

theorem firstCoord_cons (N : ℝ) (p : ℕ) (pre : List ℕ)
    (hlen : 1 ≤ pre.length) :
    firstCoord N (p::pre) = firstCoord N pre := by
  simp only [firstCoord,rosserAncestor_cons 1 p pre hlen]

/-- The finite and ideal common ancestors have identical tests below mu,
and before the fourth splice all late policies use those actual tests. -/
theorem parent_below_agree (d : OriginalData) (m N : ℕ) (hN : 1 ≤ (N:ℝ))
    (pos : Bool) (pre : List ℕ) (hx : firstCoord N pre ≤ mu) :
    parent d m N false pos pre = parent d m N true pos pre := by
  exact (base_below_eq_old d m N hN false pos pre hx).trans
    (base_below_eq_old d m N hN true pos pre hx).symm

theorem policy4_below_agree (d : OriginalData) (m N : ℕ) (hN : 1 ≤ (N:ℝ))
    (pos : Bool) (pre : List ℕ) (hx : firstCoord N pre ≤ mu) :
    policy4 d m N false pos pre = policy4 d m N true pos pre := by
  by_cases h4 : pre.length ≤ 4
  · simp only [policy4,firstExitDepthSplicePolicy,if_pos h4]
    exact parent_below_agree d m N hN pos pre hx
  · let a := rosserAncestor 4 pre
    have ha : a.length = 4 := by
      simp only [a,rosserAncestor_length,min_eq_left (by omega : 4 ≤ pre.length)]
    have hx' : firstCoord N a ≤ mu := by
      rw [firstCoord_ancestor (N:ℝ) 4 (by omega) pre]
      exact hx
    have he : fourthExponent d m N false a = fourthExponent d m N true a :=
      (fourth_below_eq_old d m N false a ha hx').trans
        (fourth_below_eq_old d m N true a ha hx').symm
    change firstExitDepthSplicePolicy 4 (parent d m N false)
      (frozenParityRosserPolicy false 4 (Q4 d m N false)) pos pre = _
    simp only [policy4,firstExitDepthSplicePolicy,if_neg h4,frozenParityRosserPolicy,
      ancestorFrozenPolicy]
    change ordinaryParityRosserPolicy false ((N:ℝ)^fourthExponent d m N false a) pos pre =
      ordinaryParityRosserPolicy false ((N:ℝ)^fourthExponent d m N true a) pos pre
    rw [he]

theorem policy5_below_agree (d : OriginalData) (m N : ℕ) (hN : 1 ≤ (N:ℝ))
    (pos : Bool) (pre : List ℕ) (hx : firstCoord N pre ≤ mu) :
    policy5 d m N false pos pre = policy5 d m N true pos pre := by
  by_cases h4 : pre.length ≤ 4
  · simp only [policy5,firstExitDepthSplicePolicy,if_pos h4]
    exact parent_below_agree d m N hN pos pre hx
  · let a := rosserAncestor 5 pre
    have ha : a.length = 5 := by
      simp only [a,rosserAncestor_length,min_eq_left (by omega : 5 ≤ pre.length)]
    have hx' : firstCoord N a ≤ mu := by
      rw [firstCoord_ancestor (N:ℝ) 5 (by omega) pre]
      exact hx
    have he : fifthExponent d m N false a = fifthExponent d m N true a :=
      (fifth_below_eq_old d m N false a ha hx').trans
        (fifth_below_eq_old d m N true a ha hx').symm
    simp only [policy5,firstExitDepthSplicePolicy,if_neg h4,frozenParityRosserPolicy,
      ancestorFrozenPolicy]
    change ordinaryParityRosserPolicy false ((N:ℝ)^fifthExponent d m N false a) pos pre =
      ordinaryParityRosserPolicy false ((N:ℝ)^fifthExponent d m N true a) pos pre
    rw [he]

/-- No new fourth action can occur on an above-mu history: the same
finite (or ideal) parent level is inherited exactly. -/
theorem policy4_above_eq_parent (d : OriginalData) (m N : ℕ) (hN : 1 ≤ (N:ℝ))
    (hgeometry : ∀ r ∈ d.rows4, d.licensed4 r → r.Geometry)
    (finite pos : Bool) (pre : List ℕ) (hx : mu < firstCoord N pre) :
    policy4 d m N finite pos pre = parent d m N finite pos pre := by
  by_cases h4 : pre.length ≤ 4
  · simp only [policy4,firstExitDepthSplicePolicy,if_pos h4]
  · let a := rosserAncestor 4 pre
    have ha : a.length = 4 := by
      simp only [a,rosserAncestor_length,min_eq_left (by omega : 4 ≤ pre.length)]
    have hx' : mu < firstCoord N a := by
      rw [firstCoord_ancestor (N:ℝ) 4 (by omega) pre]
      exact hx
    have he := fourth_above_eq_seed d m N hgeometry finite a ha hx'
    change policy4 d m N finite pos pre = base d m N finite pos pre
    rw [base_after_three d m N hN finite pos pre (by omega)]
    simp only [policy4,firstExitDepthSplicePolicy,if_neg h4,frozenParityRosserPolicy,
      ancestorFrozenPolicy]
    change ordinaryParityRosserPolicy false ((N:ℝ)^fourthExponent d m N finite a) pos pre =
      ordinaryParityRosserPolicy false ((N:ℝ)^cap3 d m N finite pre) pos pre
    rw [he,cap3_ancestor d m N finite 4 (by omega) pre]

theorem policy5_above_eq_policy4 (d : OriginalData) (m N : ℕ)
    (hgeometry : ∀ r ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega d.J5 r t →
        t 0 ≤ mu)
    (finite pos : Bool) (pre : List ℕ) (hx : mu < firstCoord N pre) :
    policy5 d m N finite pos pre = policy4 d m N finite pos pre := by
  by_cases h4 : pre.length ≤ 4
  · simp only [policy5,policy4,firstExitDepthSplicePolicy,if_pos h4]
  · let a := rosserAncestor 5 pre
    have ha : a.length = 5 := by
      simp only [a,rosserAncestor_length,min_eq_left (by omega : 5 ≤ pre.length)]
    have hx' : mu < firstCoord N a := by
      rw [firstCoord_ancestor (N:ℝ) 5 (by omega) pre]
      exact hx
    have he := fifth_above_eq_inherited d m N hgeometry finite a ha hx'
    simp only [policy5,policy4,firstExitDepthSplicePolicy,if_neg h4,
      frozenParityRosserPolicy,ancestorFrozenPolicy]
    change ordinaryParityRosserPolicy false ((N:ℝ)^fifthExponent d m N finite a) pos pre =
      ordinaryParityRosserPolicy false
        ((N:ℝ)^fourthExponent d m N finite (rosserAncestor 4 pre)) pos pre
    rw [he]
    simp only [a,rosserAncestor_nested 4 5 (by omega)]

/-- Once a real first prime is chosen, its side of the original mu cut
never changes. Compare the literal signed continuation, not its absolute
mass or a surrogate density. -/
private theorem continuation_agree (N : ℝ)
    (P Q : Bool → List ℕ → Bool) (region : ℝ → Prop)
    (hpolicy : ∀ pos pre, region (firstCoord N pre) → P pos pre = Q pos pre)
    (pre : List ℕ) (hlen : 1 ≤ pre.length) (hx : region (firstCoord N pre))
    (pos : Bool) (mass : ℝ) (remaining : List ℕ) :
    firstExitRetainedPolynomial P weight pre pos mass remaining =
      firstExitRetainedPolynomial Q weight pre pos mass remaining := by
  induction remaining generalizing pre pos mass with
  | nil => rfl
  | cons q qs ih =>
      have hnext : region (firstCoord N (q::pre)) := by
        rw [firstCoord_cons N q pre hlen]
        exact hx
      simp only [firstExitRetainedPolynomial,hpolicy (!pos) (q::pre) hnext,
        ih pre hlen hx pos mass,
        ih (q::pre) (by simp) hnext (!pos) (mass*weight q)]

/-- The first-prime split of the real root polynomial. The common rank-one
admission is kept even when the two late policy pairs differ on descendants. -/
private theorem root_difference_agree
    (P Q P' Q' : Bool → List ℕ → Bool)
    (hroot : ∀ p, Q false [p] = P false [p] ∧
      P' false [p] = P false [p] ∧ Q' false [p] = P false [p])
    (hbranch : ∀ p (mass : ℝ) remaining,
      firstExitRetainedPolynomial P weight [p] false mass remaining -
      firstExitRetainedPolynomial Q weight [p] false mass remaining =
      firstExitRetainedPolynomial P' weight [p] false mass remaining -
      firstExitRetainedPolynomial Q' weight [p] false mass remaining)
    (remaining : List ℕ) :
    firstExitRetainedPolynomial P weight [] true 1 remaining -
      firstExitRetainedPolynomial Q weight [] true 1 remaining =
    firstExitRetainedPolynomial P' weight [] true 1 remaining -
      firstExitRetainedPolynomial Q' weight [] true 1 remaining := by
  induction remaining with
  | nil => simp [firstExitRetainedPolynomial]
  | cons p ps ih =>
      obtain ⟨hq,hp',hq'⟩ := hroot p
      simp only [firstExitRetainedPolynomial,Bool.not_true,hq,hp',hq',one_mul]
      by_cases h : P false [p] = true
      · simp only [if_pos h]
        linarith only [ih,hbranch p (weight p) ps]
      · simpa only [if_neg h,add_zero] using ih

theorem fourth_root_gain_agree (d : OriginalData) (m N cap : ℕ) (z : ℝ)
    (hN : 1 ≤ (N:ℝ))
    (hgeometry : ∀ r ∈ d.rows4, d.licensed4 r → r.Geometry) :
    poly (parent d m N false) N cap z - poly (policy4 d m N false) N cap z =
    poly (parent d m N true) N cap z - poly (policy4 d m N true) N cap z := by
  apply root_difference_agree
  · intro p
    have h0 := base_through_two d m N false false [p] (by simp)
    have h1 := base_through_two d m N true false [p] (by simp)
    simp only [policy4,firstExitDepthSplicePolicy,show ([p] : List ℕ).length ≤ 4 by simp,
      if_true,parent,h0,h1]
    exact ⟨trivial,trivial,trivial⟩
  · intro p mass rest
    by_cases hx : firstCoord N [p] ≤ mu
    · rw [continuation_agree N _ _ (fun t => t ≤ mu)
          (parent_below_agree d m N hN) [p] (by simp) hx false mass rest,
        continuation_agree N _ _ (fun t => t ≤ mu)
          (policy4_below_agree d m N hN) [p] (by simp) hx false mass rest]
    · have hx' := lt_of_not_ge hx
      rw [continuation_agree N _ _ (fun t => mu < t)
          (policy4_above_eq_parent d m N hN hgeometry false) [p] (by simp) hx' false mass rest,
        continuation_agree N _ _ (fun t => mu < t)
          (policy4_above_eq_parent d m N hN hgeometry true) [p] (by simp) hx' false mass rest]
      simp

theorem fifth_root_gain_agree (d : OriginalData) (m N cap : ℕ) (z : ℝ)
    (hN : 1 ≤ (N:ℝ))
    (hgeometry : ∀ r ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega d.J5 r t →
        t 0 ≤ mu) :
    poly (policy4 d m N false) N cap z - poly (policy5 d m N false) N cap z =
    poly (policy4 d m N true) N cap z - poly (policy5 d m N true) N cap z := by
  apply root_difference_agree
  · intro p
    have h0 := base_through_two d m N false false [p] (by simp)
    have h1 := base_through_two d m N true false [p] (by simp)
    simp only [policy4,policy5,firstExitDepthSplicePolicy,show ([p] : List ℕ).length ≤ 4 by simp,
      if_true,parent,h0,h1]
    exact ⟨trivial,trivial,trivial⟩
  · intro p mass rest
    by_cases hx : firstCoord N [p] ≤ mu
    · rw [continuation_agree N _ _ (fun t => t ≤ mu)
          (policy4_below_agree d m N hN) [p] (by simp) hx false mass rest,
        continuation_agree N _ _ (fun t => t ≤ mu)
          (policy5_below_agree d m N hN) [p] (by simp) hx false mass rest]
    · have hx' := lt_of_not_ge hx
      rw [continuation_agree N _ _ (fun t => mu < t)
          (policy5_above_eq_policy4 d m N hgeometry false) [p] (by simp) hx' false mass rest,
        continuation_agree N _ _ (fun t => mu < t)
          (policy5_above_eq_policy4 d m N hgeometry true) [p] (by simp) hx' false mass rest]
      simp

theorem fourth_gain_preserved (d : OriginalData) (m N cap : ℕ) (z : ℝ)
    (hN : 1 ≤ (N:ℝ)) (hgeometry : ∀ r ∈ d.rows4, d.licensed4 r → r.Geometry) :
    charge4 d m N cap false z = charge4 d m N cap true z := by
  rw [← fourth_density_identity d m N cap false hN z,
    ← fourth_density_identity d m N cap true hN z,
    fourth_root_gain_agree d m N cap z hN hgeometry]

theorem fifth_gain_preserved (d : OriginalData) (m N cap : ℕ) (z : ℝ)
    (hN : 1 ≤ (N:ℝ))
    (hgeometry : ∀ r ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega d.J5 r t →
        t 0 ≤ mu) :
    charge5 d m N cap false z = charge5 d m N cap true z := by
  rw [← fifth_density_identity d m N cap false hN z,
    ← fifth_density_identity d m N cap true hN z,
    fifth_root_gain_agree d m N cap z hN hgeometry]

/-- The finiteization cost is exactly the already paid third-layer cost.
No positivity of a signed fourth or fifth gain is used. -/
theorem fifth_difference_eq_third (d : OriginalData) (m N cap : ℕ) (z : ℝ)
    (hN : 1 ≤ (N:ℝ))
    (h4 : ∀ r ∈ d.rows4, d.licensed4 r → r.Geometry)
    (h5 : ∀ r ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega d.J5 r t →
        t 0 ≤ mu) :
    poly (policy5 d m N false) N cap z - poly (policy5 d m N true) N cap z =
      poly (parent d m N false) N cap z - poly (parent d m N true) N cap z := by
  linarith only [fourth_root_gain_agree d m N cap z hN h4,
    fifth_root_gain_agree d m N cap z hN h5]

def raw5 (d : OriginalData) (m N : ℕ) (finite : Bool) : ℝ :=
  reciprocalTotientDensity
    (fixedRoughSupport (policy5 d m N finite false) N N 0 ((N:ℝ)^(19/96:ℝ)))
    (fixedRoughCoefficient (policy5 d m N finite false) N N 0 ((N:ℝ)^(19/96:ℝ)))

theorem raw5_eq_poly (d : OriginalData) (m N : ℕ) (finite : Bool) :
    raw5 d m N finite = poly (policy5 d m N finite) N N ((N:ℝ)^(19/96:ℝ)) := by
  apply (UpperPolicyFiniteBridge.firstExitRetainedPolynomial_eq_fixedRoughDensity_of_even_retained
    _ _ _ _ _ _).symm
  intro pre
  unfold policy5
  apply UpperPolicyFiniteBridge.firstExitDepthSplicePolicy_even_retained
  · exact base_even d m N finite
  · intro q
    simp

theorem raw5_difference_eq_raw3 (d : OriginalData) (m N : ℕ) (hN : 1 ≤ (N:ℝ))
    (h4 : ∀ r ∈ d.rows4, d.licensed4 r → r.Geometry)
    (h5 : ∀ r ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega d.J5 r t →
        t 0 ≤ mu) :
    raw5 d m N false-raw5 d m N true = raw d m N false-raw d m N true := by
  rw [raw5_eq_poly,raw5_eq_poly,raw_eq_polynomial,raw_eq_polynomial]
  exact fifth_difference_eq_third d m N N _ hN h4 h5

theorem exists_fifth_raw_density_payment (d : OriginalData)
    (he : 0 < (d.e:ℝ)) (hes : (d.e:ℝ) < (3/256:ℝ)/100)
    (hchi : d.chi < (d.e:ℝ)/10)
    (h4 : ∀ r ∈ d.rows4, d.licensed4 r → r.Geometry)
    (h5 : ∀ r ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega d.J5 r t →
        t 0 ≤ mu)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ m N0 : ℕ, 2 ≤ m ∧ 2 ≤ N0 ∧ ∀ N ≥ N0, Even N →
      |(raw5 d m N false-raw5 d m N true)*Real.log (N:ℝ)/singularSeries N| < eta := by
  obtain ⟨m,N0,hm,hN0,H⟩ := exists_actual_commonThird_raw_density_payment d he hes hchi eta heta
  refine ⟨m,N0,hm,hN0,?_⟩
  intro N hN hEven
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rw [raw5_difference_eq_raw3 d m N hNr h4 h5]
  exact H N hN hEven

end
end ImbalancedChen.P1HistoricalFifthFiniteFallbackArchivePreservation
