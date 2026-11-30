import ImbalancedChen.P4AOriginalFull87Ownership
import ImbalancedChen.P1Full87ActualFiniteEighth

/-! Bind original source uniqueness to the actual eighth-ancestor cap
read. This is pointwise coverage of strict source points, not a finite
box covering or an integrated error estimate. -/
namespace ImbalancedChen.P1Full87ActualOwnerCoverage
noncomputable section
open scoped Classical BigOperators Topology
open Filter Set VariableEnvelope
open P4AOriginalFull87SourceDictionary
open P4AOriginalFull87Ownership (source_owner_unique)
open P4AOriginalFull87StrictActionTrim
open P4AOriginalFull87FiniteEighthCap
open P4AOriginalFull87HistoryCore (width width_pos width_tendsto)
open P5OriginalCommonRefinedConstructor (OriginalData)
open P1HistoricalFifthFiniteFallbackPolicy (point)
open P1HistoricalFifthFiniteFallbackLaterPreservation
open P1HistoricalFifthFiniteFallbackArchivePreservation (firstCoord raw5)
open P1HistoricalFifthFiniteFallbackLateLedger (poly policy5)
open P1SavedSixthFirstKeyBinding (actualSaved actualSaved_below)
open P1Full87ActualFiniteEighth
open private continuation_agree root_difference_agree from ImbalancedChen.P1HistoricalFifthFiniteFallbackArchivePreservation

theorem sourceOwner_eq_some_iff (c : Cell) (t : Point) :
    sourceOwner t = some c ↔ Source c t := by
  constructor
  · exact sourceOwner_sound
  · intro h
    unfold sourceOwner
    have he : ∃ a : Cell, Source a t := ⟨c,h⟩
    rw [dif_pos he]
    exact congrArg some (source_owner_unique (Classical.choose_spec he) h)

theorem ownerAtPrefix_eq_some_iff (N : ℝ) (pre : List ℕ) (c : Cell) :
    ownerAtPrefix N pre = some c ↔ 8 ≤ pre.length ∧ Source c (point N 8 pre) := by
  constructor
  · exact ownerAtPrefix_sound
  · rintro ⟨hl,hc⟩
    simp only [ownerAtPrefix,if_pos hl]
    exact (sourceOwner_eq_some_iff c _).mpr hc

theorem trim_pairwise_disjoint {c d : Cell} (hcd : c ≠ d) {delta eta : ℝ}
    (hd : 0 < delta) (he : 0 < eta) :
    Disjoint (trim c delta) (trim d eta) := by
  exact Set.disjoint_left.mpr (fun t hc hd' =>
    hcd (source_owner_unique (trim_subset_source c hd hc) (trim_subset_source d he hd')))

theorem read_on_trim (delta : ℝ) (hd : 0 < delta) (n : ℕ)
    (N : ℝ) (pre : List ℕ) (hl : 8 ≤ pre.length)
    (c : Cell) (ht : point N 8 pre ∈ trim c delta) :
    selectedCap delta n N pre = some (finiteCap n c (point N 8 pre)) := by
  have ho := (ownerAtPrefix_eq_some_iff N pre c).mpr ⟨hl,trim_subset_source c hd ht⟩
  simp only [selectedCap,ho,if_pos ht]

theorem read_some_iff (delta : ℝ) (hd : 0 < delta) (n : ℕ)
    (N : ℝ) (pre : List ℕ) (a : ℚ) :
    selectedCap delta n N pre = some a ↔
      8 ≤ pre.length ∧ ∃ c : Cell, point N 8 pre ∈ trim c delta ∧
        a = finiteCap n c (point N 8 pre) := by
  constructor
  · intro h
    obtain ⟨c,ho,ht,ha⟩ := selectedCap_some_spec h
    exact ⟨(ownerAtPrefix_sound ho).1,c,ht,ha⟩
  · rintro ⟨hl,c,ht,rfl⟩
    exact read_on_trim delta hd n N pre hl c ht

/-- Every strict source point is admitted by a fixed positive trim
and every sufficiently fine rounding parameter. No claim of a uniform
trim over the whole open source or a uniform-in-N density limit. -/
theorem actual_read_eventually (N : ℝ) (pre : List ℕ) (hl : 8 ≤ pre.length)
    (c : Cell) (hc : Source c (point N 8 pre)) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      4 * width n < width k ∧
      selectedCap (width k) n N pre = some (finiteCap n c (point N 8 pre)) := by
  obtain ⟨k,hk⟩ := (source_eventually_trimmed hc).exists
  refine ⟨k,?_⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, width n < width k/4 :=
    width_tendsto.eventually (gt_mem_nhds (div_pos (width_pos k) (by norm_num)))
  filter_upwards [hsmall] with n hn
  exact ⟨by linarith,read_on_trim (width k) (width_pos k) n N pre hl c hk⟩

theorem policy_above_eq_parent (delta : ℝ) (n : ℕ) (d : OriginalData)
    (m N : ℕ) (finite pos : Bool) (pre : List ℕ) (hx : mu < firstCoord N pre) :
    policy delta n d m N finite pos pre = parent6 d m N finite pos pre := by
  apply no_action_inherits
  simp only [selectedCap,ownerAtPrefix_above_none N pre hx]

theorem policy_below_agree (delta : ℝ) (n : ℕ) (d : OriginalData) (m N : ℕ)
    (hN : 1 ≤ (N:ℝ)) (pos : Bool) (pre : List ℕ) (hx : firstCoord N pre ≤ mu) :
    policy delta n d m N false pos pre = policy delta n d m N true pos pre := by
  have hp : parent6 d m N false pos pre = parent6 d m N true pos pre :=
    splice6_below_agree d m N hN (complete6 actualSaved d m N)
      (complete6_below_agree actualSaved d m N) pos pre hx
  by_cases h8 : pre.length ≤ 8
  · rw [through_eight delta n d m N false pos pre h8,
      through_eight delta n d m N true pos pre h8]
    exact hp
  · simp only [policy,firstExitDepthSplicePolicy,if_neg h8]
    cases ha : selectedCap delta n N pre <;> simp only [ha,hp]

private theorem parent6_singleton_agree (d : OriginalData) (m N p : ℕ) :
    parent6 d m N false false [p] = parent6 d m N true false [p] := by
  change splice6 d m N false (complete6 actualSaved d m N false) false [p] =
    splice6 d m N true (complete6 actualSaved d m N true) false [p]
  rw [splice6_through d m N false _ false [p] (by simp),
      splice6_through d m N true _ false [p] (by simp)]
  simp only [policy5,P1HistoricalFifthFiniteFallbackLateLedger.parent,
    firstExitDepthSplicePolicy,show ([p] : List ℕ).length ≤ 4 by simp,if_true,
    P1HistoricalFifthFiniteFallbackSignedTree.base_through_two d m N false false [p] (by simp),
    P1HistoricalFifthFiniteFallbackSignedTree.base_through_two d m N true false [p] (by simp)]

/-- At any fixed trim and rounding resolution, the true finite eighth
action has the same signed gain on both true finite and ideal sixth
parents. This compares the two parents, not rounded versus raw cap. -/
theorem finite_eighth_gain_preserved (delta : ℝ) (n : ℕ) (d : OriginalData)
    (m N cap : ℕ) (hN : 1 ≤ (N:ℝ)) (z : ℝ) :
    poly (parent6 d m N false) N cap z - poly (policy delta n d m N false) N cap z =
    poly (parent6 d m N true) N cap z - poly (policy delta n d m N true) N cap z := by
  apply root_difference_agree
  · intro p
    simp only [through_eight delta n d m N false false [p] (by simp),
      through_eight delta n d m N true false [p] (by simp),parent6_singleton_agree d m N p]
    exact ⟨trivial,trivial,trivial⟩
  · intro p mass rest
    by_cases hx : firstCoord N [p] ≤ mu
    · have hpar : ∀ pos pre, firstCoord N pre ≤ mu →
          parent6 d m N false pos pre = parent6 d m N true pos pre :=
        splice6_below_agree d m N hN (complete6 actualSaved d m N)
          (complete6_below_agree actualSaved d m N)
      rw [continuation_agree N _ _ (fun t => t ≤ mu)
        hpar [p] (by simp) hx false mass rest,
      continuation_agree N _ _ (fun t => t ≤ mu)
        (policy_below_agree delta n d m N hN) [p] (by simp) hx false mass rest]
    · have hx' := lt_of_not_ge hx
      rw [continuation_agree N _ _ (fun t => mu < t)
        (policy_above_eq_parent delta n d m N false) [p] (by simp) hx' false mass rest,
      continuation_agree N _ _ (fun t => mu < t)
        (policy_above_eq_parent delta n d m N true) [p] (by simp) hx' false mass rest]
      simp

theorem finite_eighth_difference_eq_fifth (delta : ℝ) (n : ℕ) (d : OriginalData)
    (m N cap : ℕ) (hN : 1 ≤ (N:ℝ)) (z : ℝ) :
    poly (policy delta n d m N false) N cap z -
      poly (policy delta n d m N true) N cap z =
    poly (policy5 d m N false) N cap z - poly (policy5 d m N true) N cap z := by
  linarith only [finite_eighth_gain_preserved delta n d m N cap hN z,
    complete6_gain_preserved actualSaved actualSaved_below d m N cap hN z]

theorem finite_eighth_raw_difference_eq_fifth (delta : ℝ) (n : ℕ)
    (d : OriginalData) (m N : ℕ) (hN : 1 ≤ (N:ℝ)) :
    rawRoot (policy delta n d m N false) N - rawRoot (policy delta n d m N true) N =
      raw5 d m N false - raw5 d m N true := by
  rw [rawRoot_eq_poly _ N (P1Full87ActualFiniteEighth.policy_even delta n d m N false),
    rawRoot_eq_poly _ N (P1Full87ActualFiniteEighth.policy_even delta n d m N true),
    P1HistoricalFifthFiniteFallbackArchivePreservation.raw5_eq_poly,
    P1HistoricalFifthFiniteFallbackArchivePreservation.raw5_eq_poly]
  exact finite_eighth_difference_eq_fifth delta n d m N N hN _

end
end ImbalancedChen.P1Full87ActualOwnerCoverage
