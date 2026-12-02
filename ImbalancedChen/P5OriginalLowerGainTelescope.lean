import ImbalancedChen.P5OriginalLowerSourceRestore
import ImbalancedChen.ActualFrozenFrontierDensity

/-! F089: exact finite chronological lower-start density differences.
The stage restriction of the original generated compactPlan keeps the
actual checked choices, and only freezes later choices. In particular
the fourth own admission still uses the inherited third cap. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators
open P2PhysicalIncomingPrefixCells P2LowerCapPlanIntegerRetention
open P2OriginalLowerCompactStartCapConstructor
open P5OriginalStartsCommonBetaCount

/-- Use the exact original plan up to the requested rank, then inherit. -/
def lowerGainStagePlan {m : ℕ} (P : CapPlan 5 m) (k : ℕ) : CapPlan 5 m :=
  ⟨fun rank code => if rank.val ≤ k then P.choose rank code else .inherit 2⟩

private theorem lowerGainStage_choice {m : ℕ} (P : CapPlan 5 m) (k : ℕ) (a b : ℝ)
    (xs : List ℝ) :
    planChoice (lowerGainStagePlan P k) a b xs =
      if xs.length ≤ k then planChoice P a b xs else .inherit 2 := by
  unfold planChoice
  by_cases h : xs.length = 3 ∨ xs.length = 4 ∨ xs.length = 5
  · rw [if_pos h, if_pos h]
    have hlen : xs.length ≤ 5 := by omega
    simp only [incomingChoice, lowerGainStagePlan, Nat.min_eq_left hlen]
  · simp [h]

theorem lowerGainStage_trace_agree {m : ℕ} (P : CapPlan 5 m)
    (j k : ℕ) (a b seed : ℝ) (N : ℕ) (pre : List ℕ)
    (hj : pre.length ≤ j) (hk : pre.length ≤ k) :
    integerTrace (lowerGainStagePlan P j) a b seed N pre =
      integerTrace (lowerGainStagePlan P k) a b seed N pre := by
  induction pre with
  | nil => rfl
  | cons p pre ih =>
      rw [integerTrace_cons, integerTrace_cons, ih (by simpa using Nat.le_of_succ_le hj)
        (by simpa using Nat.le_of_succ_le hk)]
      simp only [step]
      have hlen : ((integerTrace (lowerGainStagePlan P k) a b seed N pre).word ++
          [coordinate N p]).length = (p :: pre).length := by simp [physicalWord]
      rw [lowerGainStage_choice, lowerGainStage_choice, if_pos (hlen ▸ hj), if_pos (hlen ▸ hk)]

/-- Updating a cap at the current rank cannot change that rank's own
admission. For stages r-1 and r all earlier tests agree. -/
theorem lowerGainStage_accept_agree {m : ℕ} (P : CapPlan 5 m) (k : ℕ)
    (a b seed : ℝ) (N : ℕ) (pre : List ℕ) (hk : pre.length ≤ k+1) :
    retainEven (lowerGainStagePlan P (k+1)) a b seed N pre =
      retainEven (lowerGainStagePlan P k) a b seed N pre := by
  cases pre with
  | nil => rfl
  | cons p pre =>
      have hp : pre.length ≤ k := by simp only [List.length_cons] at hk; omega
      unfold retainEven
      rw [integerTrace_cons, integerTrace_cons,
        lowerGainStage_trace_agree P (k+1) k a b seed N pre (by omega) hp]
      rfl

/-- At every step after stage k the actual cap remains frozen. -/
theorem lowerGainStage_cap_after {m : ℕ} (P : CapPlan 5 m) (k : ℕ)
    (a b seed : ℝ) (N p : ℕ) (pre : List ℕ) (hk : k ≤ pre.length) :
    (integerTrace (lowerGainStagePlan P k) a b seed N (p::pre)).cap =
      (integerTrace (lowerGainStagePlan P k) a b seed N pre).cap := by
  rw [integerTrace_cons]
  simp only [step]
  rw [lowerGainStage_choice, if_neg]
  · rfl
  · simp only [integerTrace_word, physicalWord, List.length_append, List.length_map,
      List.length_reverse, List.length_singleton]
    omega

/-- The same inherited cap survives every later chronological choice. -/
theorem lowerGainStage_cap_append {m : ℕ} (P : CapPlan 5 m) (k : ℕ)
    (a b seed : ℝ) (N : ℕ) (later pre : List ℕ) (hk : k ≤ pre.length) :
    (integerTrace (lowerGainStagePlan P k) a b seed N (later++pre)).cap =
      (integerTrace (lowerGainStagePlan P k) a b seed N pre).cap := by
  induction later with
  | nil => rfl
  | cons p rest ih =>
      rw [List.cons_append, lowerGainStage_cap_after P k a b seed N p (rest++pre)
        (by simp; omega), ih]

def lowerGainPolicy (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (k N : ℕ) : List ℕ → Bool :=
  retainEven (lowerGainStagePlan
    (compactPlan S (originalLowerSourceTable S m e rho) rho) k)
    (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N

theorem lowerGainStagePlan_five {m : ℕ} (P : CapPlan 5 m) :
    lowerGainStagePlan P 5 = P := by
  cases P with
  | mk choose =>
    unfold lowerGainStagePlan
    congr
    funext rank code
    simp only [if_pos (show rank.val ≤ 5 by omega)]

/-- Rank 5 is the actual old policy used in the accepted F073 limit. -/
theorem lowerGainPolicy_five (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) (N : ℕ) :
    lowerGainPolicy S m e rho 5 N =
      retainEven (compactPlan S (originalLowerSourceTable S m e rho) rho)
        (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N := by
  have h : lowerGainStagePlan (compactPlan S (originalLowerSourceTable S m e rho) rho) 5 =
      compactPlan S (originalLowerSourceTable S m e rho) rho := by
    cases hP : compactPlan S (originalLowerSourceTable S m e rho) rho with
    | mk choose =>
      unfold lowerGainStagePlan
      congr
      funext rank code
      simp only [if_pos (show rank.val ≤ 5 by omega)]
  simp only [lowerGainPolicy, h]

/-- The actual rank k+1 policy agrees through the own admission with
rank k. Only the ordinary continuation after the frontier can differ. -/
theorem lowerGainPolicy_splice (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (k N : ℕ) :
    firstExitDepthSplicePolicy (k+1)
      (evenFirstExitPolicy (lowerGainPolicy S m e rho k N))
      (evenFirstExitPolicy (lowerGainPolicy S m e rho (k+1) N)) =
        evenFirstExitPolicy (lowerGainPolicy S m e rho (k+1) N) := by
  funext positive pre
  unfold firstExitDepthSplicePolicy
  by_cases hp : pre.length ≤ k+1
  · rw [if_pos hp]
    unfold evenFirstExitPolicy
    rw [show lowerGainPolicy S m e rho (k+1) N pre =
        lowerGainPolicy S m e rho k N pre from
      lowerGainStage_accept_agree _ k _ _ _ N pre hp]
  · rw [if_neg hp]

/-- Literal raw density of the stage-truncated original policy. -/
def lowerGainDensity (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (k N : ℕ) (z : ℝ) : ℝ :=
  rawFullStart N z (lowerGainPolicy S m e rho k N)

/-- Exact finite sum of signed continuation differences on the same
actual parent frontier; the root and subtrees are the original
coefficients, not an arbitrary given density. -/
theorem lowerGainDensity_stage_difference (S : CompactStart) (m : ℕ)
    (e : ℚ) (rho : ℝ) (k N : ℕ) (z : ℝ) :
    let old := evenFirstExitPolicy (lowerGainPolicy S m e rho k N)
    let new := evenFirstExitPolicy (lowerGainPolicy S m e rho (k+1) N)
    let h : ℕ → ℝ := fun p => 1 / ((p : ℝ)-1)
    let carrier := roughPrimeUniverse N (commonCap N) 0 z
    lowerGainDensity S m e rho (k+1) N z - lowerGainDensity S m e rho k N z =
      ((firstExitDepthFrontier (k+1) old h [] true 1 carrier).map (fun state =>
        firstExitRetainedPolynomial new h state.selectedPrefix state.positive
          state.mass state.remaining -
        firstExitRetainedPolynomial old h state.selectedPrefix state.positive
          state.mass state.remaining)).sum := by
  dsimp only
  unfold lowerGainDensity rawFullStart
  rw [← evenFirstExitRetainedPolynomial_eq_fixedEvenRoughDensity,
      ← evenFirstExitRetainedPolynomial_eq_fixedEvenRoughDensity]
  unfold evenFirstExitRetainedPolynomial
  have h := firstExitRetainedPolynomial_depthSplice_root_sub_eq_frontier_sum
    (k+1) (evenFirstExitPolicy (lowerGainPolicy S m e rho k N))
    (evenFirstExitPolicy (lowerGainPolicy S m e rho (k+1) N))
    (fun p : ℕ => 1/((p:ℝ)-1)) (roughPrimeUniverse N (commonCap N) 0 z)
  rw [lowerGainPolicy_splice S m e rho k N] at h
  exact h

/-- No update is possible before rank 3. The stage-2 density is the
unchanged ordinary chronological start. -/
theorem lowerGainStagePlan_two_choice {m : ℕ} (P : CapPlan 5 m) (a b : ℝ) (xs : List ℝ) :
    planChoice (lowerGainStagePlan P 2) a b xs = CapChoice.inherit 2 := by
  rw [lowerGainStage_choice]
  split_ifs with h
  · unfold planChoice
    rw [if_neg (by omega)]
  · rfl

/-- F089 finite telescope with actual rank-3, rank-4, rank-5 parent
frontiers, all taken from the same original source-generated plan. -/
theorem lowerGainDensity_three_four_five (S : CompactStart) (m : ℕ)
    (e : ℚ) (rho : ℝ) (N : ℕ) (z : ℝ) :
    let h : ℕ → ℝ := fun p => 1/((p:ℝ)-1)
    let carrier := roughPrimeUniverse N (commonCap N) 0 z
    let policy := fun k => evenFirstExitPolicy (lowerGainPolicy S m e rho k N)
    let gain := fun k => ((firstExitDepthFrontier (k+1) (policy k) h [] true 1 carrier).map
      (fun state => firstExitRetainedPolynomial (policy (k+1)) h
        state.selectedPrefix state.positive state.mass state.remaining -
        firstExitRetainedPolynomial (policy k) h state.selectedPrefix state.positive
          state.mass state.remaining)).sum
    rawFullStart N z (retainEven (compactPlan S (originalLowerSourceTable S m e rho) rho)
        (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N) -
      lowerGainDensity S m e rho 2 N z = gain 2 + gain 3 + gain 4 := by
  dsimp only
  have h3 := lowerGainDensity_stage_difference S m e rho 2 N z
  have h4 := lowerGainDensity_stage_difference S m e rho 3 N z
  have h5 := lowerGainDensity_stage_difference S m e rho 4 N z
  dsimp only at h3 h4 h5
  rw [← lowerGainPolicy_five S m e rho N]
  change lowerGainDensity S m e rho 5 N z - lowerGainDensity S m e rho 2 N z = _
  linarith only [h3,h4,h5]

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
