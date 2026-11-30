import ImbalancedChen.P1HistoricalFifthFiniteFallbackPhysicalDensity
import ImbalancedChen.P4AOriginalSixthLaterSemantics
import ImbalancedChen.P4AOriginalFull87SourceDictionary

/-! The literal eleven and nineteen sixth actions and the original
87 eighth source domains are separated from the above-mu fallback.
The saved 632104-row sixth input is left at its exact source boundary:
its complete per-row geometry is not yet certified. No saved gain is
replaced by a numerical constant. -/
namespace ImbalancedChen.P1HistoricalFifthFiniteFallbackLaterPreservation
noncomputable section
open scoped Classical BigOperators
open VariableEnvelope
open P5OriginalCommonRefinedConstructor (OriginalData)
open P1HistoricalFifthFiniteFallbackPolicy
open P1HistoricalFifthFiniteFallbackSignedTree (cap3 raw base_through_two)
open P1HistoricalFifthFiniteFallbackLateLedger
open P1HistoricalFifthFiniteFallbackArchivePreservation
open P1OriginalVariableFourthContinuation (finiteMax finiteMax_eq_seed_of_outside)
open private continuation_agree root_difference_agree from ImbalancedChen.P1HistoricalFifthFiniteFallbackArchivePreservation

abbrev SixPoint := Certificates.P2OriginalSixthElevenLogSemantics.Physical
abbrev Eleven := Certificates.P2OriginalSixthElevenLogSemantics.Cell
abbrev Later := P4AOriginalSixthLaterLiteral.Cell

private theorem firstLog6 (N : ℝ) (pre : List ℕ) (hl : pre.length = 6) :
    primeHistoryLogCoordinates N 6 pre 0 = firstCoord N pre := by
  have H := firstCoord_eq N 6 (by decide) pre hl.ge
  change point N 6 pre 0 = firstCoord N pre at H
  simpa only [point,rosserAncestor_self_of_length 6 pre hl] using H

/-- Every one of the nineteen original literal source row lists contains
the actual strict largest-prime wall. This is not a sample evaluation. -/
theorem later_source_largest (c : Later) (t : SixPoint)
    (h : P4AOriginalSixthLaterSemantics.Source c t) :
    t 0 < mu := by
  let r : P4AOriginalSixthLaterLiteral.Affine := ![25/128,-1,0,0,0,0,0]
  have hr : r ∈ P4AOriginalSixthLaterLiteral.rows c := by
    fin_cases c <;> exact List.mem_cons_self
  have hp := h r hr
  let s := P4AOriginalSixthLaterSemantics.coordinates c t
  have he : P4AOriginalSixthLaterSemantics.eval r s = 25/128-s 0 := by
    norm_num [P4AOriginalSixthLaterSemantics.eval,r,Fin.sum_univ_succ,Fin.succ]
    ring
  have h0 : s 0 = t 0 := by
    unfold s P4AOriginalSixthLaterSemantics.coordinates
    split <;> rfl
  change 0 < P4AOriginalSixthLaterSemantics.eval r s at hp
  rw [he,h0] at hp
  unfold mu
  linarith

abbrev parent5 (d : OriginalData) (m : ℕ) (N : ℝ) (finite : Bool) (pre : List ℕ) :=
  fifthExponent d m N finite (rosserAncestor 5 pre)

theorem parent5_below_agree (d : OriginalData) (m : ℕ) (N : ℝ) (pre : List ℕ)
    (hl : 5 ≤ pre.length) (hx : firstCoord N pre ≤ mu) :
    parent5 d m N false pre = parent5 d m N true pre := by
  let a := rosserAncestor 5 pre
  have ha : a.length = 5 := by simp only [a,rosserAncestor_length,min_eq_left hl]
  have hxa : firstCoord N a ≤ mu := by
    rw [firstCoord_ancestor N 5 (by omega) pre]
    exact hx
  exact (fifth_below_eq_old d m N false a ha hxa).trans
    (fifth_below_eq_old d m N true a ha hxa).symm

/-- Literal original eleven-cell gate; only the actual fifth ancestor
is replaced by its finite counterpart. -/
def elevenEligible (d : OriginalData) (m : ℕ) (N : ℝ) (finite : Bool)
    (c : Eleven) (pre : List ℕ) : Prop :=
  let t := primeHistoryLogCoordinates N 6 pre
  pre.length = 6 ∧
    Certificates.P2OriginalSixthElevenLogSemantics.PhysicalCell c t ∧
    Certificates.P2OriginalSixthElevenLogSemantics.H5 t < parent5 d m N finite pre ∧
    parent5 d m N finite pre ≤ Certificates.P2OriginalSixthElevenLogSemantics.oldCap c t

def elevenCap (d : OriginalData) (m : ℕ) (N : ℝ) (finite : Bool)
    (pre : List ℕ) (seed : ℝ) : ℝ :=
  finiteMax Certificates.P2OriginalSixthElevenLogSemantics.allCells.toFinset
    (fun c => elevenEligible d m N finite c pre)
    (fun c => Certificates.P2OriginalSixthElevenLogSemantics.newCap c
      (primeHistoryLogCoordinates N 6 pre)) seed

theorem elevenCap_ideal_exact (d : OriginalData) (m : ℕ) (N : ℝ) (pre : List ℕ) :
    elevenCap d m N false pre (parent5 d m N false pre) =
      P5OriginalCommonRefinedConstructor.lambda6 d N pre := rfl

theorem elevenCap_below_agree (d : OriginalData) (m : ℕ) (N : ℝ)
    (pre : List ℕ) (hl : pre.length = 6) (hx : firstCoord N pre ≤ mu) (a : ℝ) :
    elevenCap d m N false pre a = elevenCap d m N true pre a := by
  have hp := parent5_below_agree d m N pre (by omega) hx
  have he : (fun c => elevenEligible d m N false c pre) =
      (fun c => elevenEligible d m N true c pre) := by
    funext c
    simp only [elevenEligible,hp]
  unfold elevenCap
  rw [he]

theorem elevenCap_above_seed (d : OriginalData) (m : ℕ) (N : ℝ)
    (finite : Bool) (pre : List ℕ) (hx : mu < firstCoord N pre) (a : ℝ) :
    elevenCap d m N finite pre a = a := by
  apply finiteMax_eq_seed_of_outside
  intro c hc he
  have h := he.2.1.largest
  change primeHistoryLogCoordinates N 6 pre 0 < (25/128:ℝ) at h
  rw [firstLog6 N pre he.1] at h
  exact (not_lt_of_ge hx.le) (show firstCoord N pre < mu from h)

/-- The actual saved stage's mathematical input boundary: the SAME
632104 positional rows, literal Source, oldUpper and endpoint.
The original archive object is not present in the current cache.
No assertion that this boundary has already been instantiated. -/
structure SavedSixthInput where
  source : Fin 632104 → SixPoint → Prop
  oldUpper : Fin 632104 → SixPoint → ℝ
  endpoint : Fin 632104 → SixPoint → ℝ

def savedEligible (S : SavedSixthInput) (d : OriginalData) (m : ℕ)
    (N : ℝ) (finite : Bool) (i : Fin 632104) (pre : List ℕ) : Prop :=
  let t := primeHistoryLogCoordinates N 6 pre
  pre.length = 6 ∧ S.source i t ∧
    Certificates.P2OriginalSixthElevenLogSemantics.H3 t < cap3 d m N finite pre ∧
    Certificates.P2OriginalSixthElevenLogSemantics.H5 t < cap3 d m N finite pre ∧
    parent5 d m N finite pre ≤ S.oldUpper i t

def savedCap (S : SavedSixthInput) (d : OriginalData) (m : ℕ) (N : ℝ)
    (finite : Bool) (pre : List ℕ) : ℝ :=
  finiteMax Finset.univ (fun i => savedEligible S d m N finite i pre)
    (fun i => S.endpoint i (primeHistoryLogCoordinates N 6 pre))
    (parent5 d m N finite pre)

theorem savedCap_below_agree (S : SavedSixthInput) (d : OriginalData) (m : ℕ)
    (N : ℝ) (pre : List ℕ) (hl : pre.length = 6) (hx : firstCoord N pre ≤ mu) :
    savedCap S d m N false pre = savedCap S d m N true pre := by
  have hp := parent5_below_agree d m N pre (by omega) hx
  have h3 : cap3 d m N false pre = cap3 d m N true pre :=
    (caps_below d m N pre (by omega) hx false).2.1.trans
      (caps_below d m N pre (by omega) hx true).2.1.symm
  have he : (fun i => savedEligible S d m N false i pre) =
      (fun i => savedEligible S d m N true i pre) := by
    funext i
    simp only [savedEligible,hp,h3]
  unfold savedCap
  rw [he,hp]

theorem savedCap_above_inherits (S : SavedSixthInput)
    (hS : ∀ i t, S.source i t → t 0 ≤ mu)
    (d : OriginalData) (m : ℕ) (N : ℝ) (finite : Bool) (pre : List ℕ)
    (hx : mu < firstCoord N pre) :
    savedCap S d m N finite pre = parent5 d m N finite pre := by
  apply finiteMax_eq_seed_of_outside
  intro i _ he
  have H := hS i _ he.2.1
  rw [firstLog6 N pre he.1] at H
  exact (not_le_of_gt hx) H

/-- Original same-node chronological guard of the later nineteen cells.
The current cap is the output of every earlier action. -/
def laterEligible (stage : ℕ) (current N : ℝ) (c : Later) (pre : List ℕ) : Prop :=
  let t := primeHistoryLogCoordinates N 6 pre
  pre.length = 6 ∧ P4AOriginalSixthLaterLiteral.stage c = stage ∧
    P4AOriginalSixthLaterSemantics.Source c t ∧
    Certificates.P2OriginalSixthElevenLogSemantics.H5 t < current ∧
    current ≤ P4AOriginalSixthLaterSemantics.comparison c t ∧
    P4AOriginalSixthLaterSemantics.comparison c t < P4AOriginalSixthLaterSemantics.endpoint c t

def applyLater (stage : ℕ) (N current : ℝ) (pre : List ℕ) : ℝ :=
  finiteMax Finset.univ (fun c => laterEligible stage current N c pre)
    (fun c => P4AOriginalSixthLaterSemantics.endpoint c (primeHistoryLogCoordinates N 6 pre)) current

theorem applyLater_above_inherits (stage : ℕ) (N current : ℝ) (pre : List ℕ)
    (hx : mu < firstCoord N pre) :
    applyLater stage N current pre = current := by
  apply finiteMax_eq_seed_of_outside
  intro c _ he
  have H := later_source_largest c _ he.2.2.1
  rw [firstLog6 N pre he.1] at H
  exact (not_lt_of_ge hx.le) H

def afterLater (S : SavedSixthInput) (d : OriginalData) (m : ℕ) (N : ℝ)
    (finite : Bool) (pre : List ℕ) : ℕ → ℝ
  | 0 => elevenCap d m N finite pre (savedCap S d m N finite pre)
  | k+1 => applyLater k N (afterLater S d m N finite pre k) pre

abbrev complete6 (S : SavedSixthInput) (d : OriginalData) (m : ℕ) (N : ℝ)
    (finite : Bool) (pre : List ℕ) :=
  afterLater S d m N finite pre 8

theorem complete6_below_agree (S : SavedSixthInput) (d : OriginalData)
    (m : ℕ) (N : ℝ) (pre : List ℕ) (hl : pre.length = 6)
    (hx : firstCoord N pre ≤ mu) :
    complete6 S d m N false pre = complete6 S d m N true pre := by
  have H : ∀ k, afterLater S d m N false pre k = afterLater S d m N true pre k := by
    intro k
    induction k with
    | zero =>
      change elevenCap d m N false pre (savedCap S d m N false pre) =
        elevenCap d m N true pre (savedCap S d m N true pre)
      rw [savedCap_below_agree S d m N pre hl hx]
      exact elevenCap_below_agree d m N pre hl hx _
    | succ k ih => simp only [afterLater,ih]
  exact H 8

theorem complete6_above_inherits (S : SavedSixthInput)
    (hS : ∀ i t, S.source i t → t 0 ≤ mu)
    (d : OriginalData) (m : ℕ) (N : ℝ) (finite : Bool) (pre : List ℕ)
    (hx : mu < firstCoord N pre) :
    complete6 S d m N finite pre = parent5 d m N finite pre := by
  have H : ∀ k, afterLater S d m N finite pre k = parent5 d m N finite pre := by
    intro k
    induction k with
    | zero =>
      change elevenCap d m N finite pre (savedCap S d m N finite pre) = _
      rw [elevenCap_above_seed d m N finite pre hx,savedCap_above_inherits S hS d m N finite pre hx]
    | succ k ih =>
      simp only [afterLater,ih,applyLater_above_inherits k N _ pre hx]
  exact H 8

abbrev elevenLevel (d : OriginalData) (m : ℕ) (N : ℝ)
    (finite : Bool) (pre : List ℕ) :=
  elevenCap d m N finite pre (parent5 d m N finite pre)

/-- The original eleven-only stage, as in the actual common constructor. -/
def splice6 (d : OriginalData) (m N : ℕ) (finite : Bool)
    (level : List ℕ → ℝ) : Bool → List ℕ → Bool :=
  firstExitDepthSplicePolicy 6 (policy5 d m N finite)
    (frozenParityRosserPolicy false 6 (fun pre => (N:ℝ)^level pre))

def elevenPolicy (d : OriginalData) (m N : ℕ) (finite : Bool) :=
  splice6 d m N finite (elevenLevel d m N finite)

def completePolicy6 (S : SavedSixthInput) (d : OriginalData)
    (m N : ℕ) (finite : Bool) :=
  splice6 d m N finite (complete6 S d m N finite)

theorem elevenPolicy_ideal_exact (d : OriginalData) (m N : ℕ) :
    elevenPolicy d m N false = P5OriginalCommonRefinedConstructor.policy6 d N := by
  unfold elevenPolicy splice6
  rw [ideal_policy5_exact]
  rfl

theorem splice6_through (d : OriginalData) (m N : ℕ) (finite : Bool)
    (level : List ℕ → ℝ) (pos : Bool) (pre : List ℕ) (hl : pre.length ≤ 6) :
    splice6 d m N finite level pos pre = policy5 d m N finite pos pre := by
  simp only [splice6,firstExitDepthSplicePolicy,if_pos hl]

theorem splice6_below_agree (d : OriginalData) (m N : ℕ) (hN : 1 ≤ (N:ℝ))
    (level : Bool → List ℕ → ℝ)
    (hlevel : ∀ pre, pre.length = 6 → firstCoord N pre ≤ mu →
      level false pre = level true pre)
    (pos : Bool) (pre : List ℕ) (hx : firstCoord N pre ≤ mu) :
    splice6 d m N false (level false) pos pre =
      splice6 d m N true (level true) pos pre := by
  by_cases h6 : pre.length ≤ 6
  · rw [splice6_through d m N false _ pos pre h6,
      splice6_through d m N true _ pos pre h6]
    exact policy5_below_agree d m N hN pos pre hx
  · let a := rosserAncestor 6 pre
    have ha : a.length = 6 := by simp only [a,rosserAncestor_length,min_eq_left (by omega : 6 ≤ pre.length)]
    have hxa : firstCoord N a ≤ mu := by
      rw [firstCoord_ancestor (N:ℝ) 6 (by omega) pre]
      exact hx
    simp only [splice6,firstExitDepthSplicePolicy,if_neg h6,
      frozenParityRosserPolicy,ancestorFrozenPolicy]
    change ordinaryParityRosserPolicy false ((N:ℝ)^level false a) pos pre =
      ordinaryParityRosserPolicy false ((N:ℝ)^level true a) pos pre
    rw [hlevel a ha hxa]

theorem splice6_above_eq_parent (d : OriginalData) (m N : ℕ)
    (finite : Bool) (level : List ℕ → ℝ)
    (hlevel : ∀ pre, pre.length = 6 → mu < firstCoord N pre →
      level pre = parent5 d m N finite pre)
    (pos : Bool) (pre : List ℕ) (hx : mu < firstCoord N pre) :
    splice6 d m N finite level pos pre = policy5 d m N finite pos pre := by
  by_cases h6 : pre.length ≤ 6
  · exact splice6_through d m N finite level pos pre h6
  · let a := rosserAncestor 6 pre
    have ha : a.length = 6 := by simp only [a,rosserAncestor_length,min_eq_left (by omega : 6 ≤ pre.length)]
    have hxa : mu < firstCoord N a := by
      rw [firstCoord_ancestor (N:ℝ) 6 (by omega) pre]
      exact hx
    have h4 : ¬pre.length ≤ 4 := by omega
    simp only [splice6,policy5,firstExitDepthSplicePolicy,if_neg h6,if_neg h4,
      frozenParityRosserPolicy,ancestorFrozenPolicy,Q5]
    rw [hlevel a ha hxa]
    simp only [a,parent5,rosserAncestor_nested 5 6 (by omega)]

theorem policy5_even (d : OriginalData) (m N : ℕ) (finite : Bool) (pre : List ℕ) :
    policy5 d m N finite true pre = true := by
  cases finite
  · rw [ideal_policy5_exact]
    exact P5OriginalCommonRefinedConstructor.policy5_even d N pre
  · rw [finite_policy5_exact]
    exact finitePolicy5_even d m N true pre

theorem splice6_even (d : OriginalData) (m N : ℕ) (finite : Bool)
    (level : List ℕ → ℝ) (pre : List ℕ) :
    splice6 d m N finite level true pre = true :=
  UpperPolicyFiniteBridge.firstExitDepthSplicePolicy_even_retained 6 _ _
    (policy5_even d m N finite) (fun p => frozenParityRosserPolicy_upper_even 6 _ p) pre

private theorem policy5_singleton_agree (d : OriginalData) (m N p : ℕ) :
    policy5 d m N false false [p] = policy5 d m N true false [p] := by
  simp only [policy5,firstExitDepthSplicePolicy,show ([p] : List ℕ).length ≤ 4 by simp,
    if_true,parent,base_through_two d m N false false [p] (by simp),
    base_through_two d m N true false [p] (by simp)]

/-- Reuse the existing exact signed-root branch proof. This does not
replace a signed gain by an upper estimate or require a positive gain. -/
theorem splice6_gain_preserved (d : OriginalData) (m N cap : ℕ)
    (hN : 1 ≤ (N:ℝ)) (z : ℝ) (level : Bool → List ℕ → ℝ)
    (hb : ∀ pre, pre.length = 6 → firstCoord N pre ≤ mu →
      level false pre = level true pre)
    (ha : ∀ f pre, pre.length = 6 → mu < firstCoord N pre →
      level f pre = parent5 d m N f pre) :
    poly (policy5 d m N false) N cap z -
      poly (splice6 d m N false (level false)) N cap z =
    poly (policy5 d m N true) N cap z -
      poly (splice6 d m N true (level true)) N cap z := by
  apply root_difference_agree
  · intro p
    have h1 := policy5_singleton_agree d m N p
    simp only [splice6_through d m N false _ false [p] (by simp),
      splice6_through d m N true _ false [p] (by simp),h1]
    exact ⟨trivial,trivial,trivial⟩
  · intro p mass rest
    by_cases hx : firstCoord N [p] ≤ mu
    · rw [continuation_agree N _ _ (fun t => t ≤ mu)
          (policy5_below_agree d m N hN) [p] (by simp) hx false mass rest,
        continuation_agree N _ _ (fun t => t ≤ mu)
          (splice6_below_agree d m N hN level hb) [p] (by simp) hx false mass rest]
    · have hx' := lt_of_not_ge hx
      rw [continuation_agree N _ _ (fun t => mu < t)
          (splice6_above_eq_parent d m N false _ (ha false)) [p] (by simp) hx' false mass rest,
        continuation_agree N _ _ (fun t => mu < t)
          (splice6_above_eq_parent d m N true _ (ha true)) [p] (by simp) hx' false mass rest]
      simp

theorem eleven_gain_preserved (d : OriginalData) (m N cap : ℕ)
    (hN : 1 ≤ (N:ℝ)) (z : ℝ) :
    poly (policy5 d m N false) N cap z - poly (elevenPolicy d m N false) N cap z =
    poly (policy5 d m N true) N cap z - poly (elevenPolicy d m N true) N cap z := by
  apply splice6_gain_preserved d m N cap hN z (elevenLevel d m N)
  · intro pre hl hx
    change elevenCap d m N false pre (parent5 d m N false pre) =
      elevenCap d m N true pre (parent5 d m N true pre)
    rw [parent5_below_agree d m N pre (by omega) hx]
    exact elevenCap_below_agree d m N pre hl hx _
  · intro f pre _ hx
    exact elevenCap_above_seed d m N f pre hx _

theorem complete6_gain_preserved (S : SavedSixthInput)
    (hS : ∀ i t, S.source i t → t 0 ≤ mu)
    (d : OriginalData) (m N cap : ℕ) (hN : 1 ≤ (N:ℝ)) (z : ℝ) :
    poly (policy5 d m N false) N cap z - poly (completePolicy6 S d m N false) N cap z =
    poly (policy5 d m N true) N cap z - poly (completePolicy6 S d m N true) N cap z :=
  splice6_gain_preserved d m N cap hN z (complete6 S d m N)
    (complete6_below_agree S d m N)
    (fun f pre _ hx => complete6_above_inherits S hS d m N f pre hx)

abbrev Cell87 := P4AOriginalFull87SourceDictionary.Cell
abbrev Point87 := P4AOriginalFull87SourceDictionary.Point

/-- Exact original source-owner read (from SourceDispatch), not the
weaker PhysicalRows existential of the held eighth constructor. -/
def sourceOwner (t : Point87) : Option Cell87 :=
  if h : ∃ c : Cell87, P4AOriginalFull87SourceDictionary.Source c t then
    some (Classical.choose h) else none

def ownerAtPrefix (N : ℝ) (pre : List ℕ) : Option Cell87 :=
  if 8 ≤ pre.length then sourceOwner (point N 8 pre) else none

theorem ownerAtPrefix_above_none (N : ℝ) (pre : List ℕ)
    (hx : mu < firstCoord N pre) : ownerAtPrefix N pre = none := by
  unfold ownerAtPrefix
  split_ifs with h8
  · have he : point N 8 pre 0 = firstCoord N pre := by
      have H := firstCoord_eq N 8 (by decide) pre h8
      exact H
    unfold sourceOwner
    apply dif_neg
    rintro ⟨c,hc⟩
    have hh := (P4AOriginalFull87SourceDictionary.source_basic hc).1
    rw [he] at hh
    exact (not_lt_of_ge hx.le) hh
  · rfl

/-- The literal sourceOwner continuation of all 87 actual source cells.
It applies only after the true rank-eight parent. No assertion of a
finite boxed cap or a unique-owner certificate is made here. -/
def raw87Policy (N : ℝ) (parent : Bool → List ℕ → Bool) :
    Bool → List ℕ → Bool :=
  firstExitDepthSplicePolicy 8 parent (fun pos pre =>
    match ownerAtPrefix N pre with
    | none => parent pos pre
    | some c => ordinaryParityRosserPolicy false
        (N^P4AOriginalFull87SourceDictionary.newCap c (point N 8 pre)) pos pre)

theorem raw87_above_eq_parent (N : ℝ) (parent : Bool → List ℕ → Bool)
    (pos : Bool) (pre : List ℕ) (hx : mu < firstCoord N pre) :
    raw87Policy N parent pos pre = parent pos pre := by
  by_cases h : pre.length ≤ 8
  · simp only [raw87Policy,firstExitDepthSplicePolicy,if_pos h]
  · simp only [raw87Policy,firstExitDepthSplicePolicy,if_neg h,
      ownerAtPrefix_above_none N pre hx]

theorem raw87_below_agree (N : ℝ) (P Q : Bool → List ℕ → Bool)
    (hparent : ∀ pos pre, firstCoord N pre ≤ mu → P pos pre = Q pos pre)
    (pos : Bool) (pre : List ℕ) (hx : firstCoord N pre ≤ mu) :
    raw87Policy N P pos pre = raw87Policy N Q pos pre := by
  by_cases h : pre.length ≤ 8
  · simp only [raw87Policy,firstExitDepthSplicePolicy,if_pos h,hparent pos pre hx]
  · simp only [raw87Policy,firstExitDepthSplicePolicy,if_neg h]
    cases ho : ownerAtPrefix N pre <;> simp [hparent pos pre hx,ho]

theorem raw87_even (N : ℝ) (P : Bool → List ℕ → Bool)
    (hP : ∀ pre, P true pre = true) (pre : List ℕ) :
    raw87Policy N P true pre = true := by
  by_cases h : pre.length ≤ 8
  · simp [raw87Policy,firstExitDepthSplicePolicy,h,hP]
  · cases ho : ownerAtPrefix N pre <;>
      simp [raw87Policy,firstExitDepthSplicePolicy,h,ho,hP,ordinaryParityRosserPolicy,oddFirstExitPolicy]

theorem raw87_gain_preserved (N cap : ℕ) (z : ℝ)
    (P Q : Bool → List ℕ → Bool)
    (hroot : ∀ p, P false [p] = Q false [p])
    (hparent : ∀ pos pre, firstCoord N pre ≤ mu → P pos pre = Q pos pre) :
    poly P N cap z - poly (raw87Policy N P) N cap z =
      poly Q N cap z - poly (raw87Policy N Q) N cap z := by
  apply root_difference_agree
  · intro p
    simp only [raw87Policy,firstExitDepthSplicePolicy,
      show ([p] : List ℕ).length ≤ 8 by simp,if_true,hroot p]
    exact ⟨trivial,trivial,trivial⟩
  · intro p mass rest
    by_cases hx : firstCoord N [p] ≤ mu
    · rw [continuation_agree N _ _ (fun t => t ≤ mu)
          hparent [p] (by simp) hx false mass rest,
        continuation_agree N _ _ (fun t => t ≤ mu)
          (raw87_below_agree N P Q hparent) [p] (by simp) hx false mass rest]
    · have hx' := lt_of_not_ge hx
      rw [continuation_agree N _ _ (fun t => mu < t)
          (raw87_above_eq_parent N P) [p] (by simp) hx' false mass rest,
        continuation_agree N _ _ (fun t => mu < t)
          (raw87_above_eq_parent N Q) [p] (by simp) hx' false mass rest]
      simp

theorem complete87_difference_eq_fifth (S : SavedSixthInput)
    (hS : ∀ i t, S.source i t → t 0 ≤ mu)
    (d : OriginalData) (m N cap : ℕ) (hN : 1 ≤ (N:ℝ)) (z : ℝ) :
    poly (raw87Policy N (completePolicy6 S d m N false)) N cap z -
      poly (raw87Policy N (completePolicy6 S d m N true)) N cap z =
    poly (policy5 d m N false) N cap z - poly (policy5 d m N true) N cap z := by
  have h6 := complete6_gain_preserved S hS d m N cap hN z
  have h8 := raw87_gain_preserved N cap z (completePolicy6 S d m N false)
    (completePolicy6 S d m N true)
    (fun p => by
      simp only [completePolicy6,splice6_through d m N false _ false [p] (by simp),
        splice6_through d m N true _ false [p] (by simp)]
      exact policy5_singleton_agree d m N p)
    (splice6_below_agree d m N hN (complete6 S d m N) (complete6_below_agree S d m N))
  linarith only [h6,h8]

/-- Raw-density identity, exact for the full zero-cutoff carrier. -/
def rawRoot (P : Bool → List ℕ → Bool) (N : ℕ) : ℝ :=
  reciprocalTotientDensity (fixedRoughSupport (P false) N N 0 ((N:ℝ)^(19/96:ℝ)))
    (fixedRoughCoefficient (P false) N N 0 ((N:ℝ)^(19/96:ℝ)))

theorem rawRoot_eq_poly (P : Bool → List ℕ → Bool) (N : ℕ)
    (he : ∀ pre, P true pre = true) :
    rawRoot P N = poly P N N ((N:ℝ)^(19/96:ℝ)) :=
  (UpperPolicyFiniteBridge.firstExitRetainedPolynomial_eq_fixedRoughDensity_of_even_retained
    P he N N 0 ((N:ℝ)^(19/96:ℝ))).symm

theorem raw11_difference_eq_raw5 (d : OriginalData) (m N : ℕ)
    (hN : 1 ≤ (N:ℝ)) :
    rawRoot (elevenPolicy d m N false) N - rawRoot (elevenPolicy d m N true) N =
      raw5 d m N false - raw5 d m N true := by
  rw [rawRoot_eq_poly (elevenPolicy d m N false) N (splice6_even d m N false _),
    rawRoot_eq_poly (elevenPolicy d m N true) N (splice6_even d m N true _),
    raw5_eq_poly,raw5_eq_poly]
  linarith only [eleven_gain_preserved d m N N hN ((N:ℝ)^(19/96:ℝ))]

theorem raw87_difference_eq_raw5 (S : SavedSixthInput)
    (hS : ∀ i t, S.source i t → t 0 ≤ mu)
    (d : OriginalData) (m N : ℕ) (hN : 1 ≤ (N:ℝ)) :
    rawRoot (raw87Policy N (completePolicy6 S d m N false)) N -
      rawRoot (raw87Policy N (completePolicy6 S d m N true)) N =
        raw5 d m N false - raw5 d m N true := by
  rw [rawRoot_eq_poly (raw87Policy N (completePolicy6 S d m N false)) N (raw87_even N _ (splice6_even d m N false _)),
    rawRoot_eq_poly (raw87Policy N (completePolicy6 S d m N true)) N (raw87_even N _ (splice6_even d m N true _)),
    raw5_eq_poly,raw5_eq_poly]
  exact complete87_difference_eq_fifth S hS d m N N hN _

/-- The same mesh pays the held eleven stage unconditionally. If the
original saved-sixth source bound is supplied, it also pays the complete
sixth chronology followed by the original 87-domain direct continuation.
No additional density reserve is spent. -/
theorem exists_same_mesh_late_raw_payment
    (records : List P1OriginalPrefixRowDecodeSoundness.FourthWireRow)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (he : 0 < (e:ℝ)) (hes : (e:ℝ) < (3/256:ℝ)/100)
    (hchi : chi < (e:ℝ)/10) :
    let d := P1HistoricalFifthCommonSourceData.sourceData
      (P1HistoricalFifthFiniteFallbackArchivePayment.rowsFromRecords records)
      (P1HistoricalFifthFiniteFallbackArchivePayment.admissionFromRecords records) e q chi omega
    ∃ m N0 : ℕ, 2 ≤ m ∧ 2 ≤ N0 ∧ ∀ N ≥ N0, Even N →
      |(rawRoot (elevenPolicy d m N false) N-rawRoot (elevenPolicy d m N true) N) *
        Real.log (N:ℝ)/singularSeries N| <
          P4AAll22OriginalKLedger20261024zSourceOnly.densityReserve/8 ∧
      (∀ S : SavedSixthInput, (∀ i t, S.source i t → t 0 ≤ mu) →
        |(rawRoot (raw87Policy N (completePolicy6 S d m N false)) N-
          rawRoot (raw87Policy N (completePolicy6 S d m N true)) N) *
          Real.log (N:ℝ)/singularSeries N| <
            P4AAll22OriginalKLedger20261024zSourceOnly.densityReserve/8) := by
  let d := P1HistoricalFifthCommonSourceData.sourceData
    (P1HistoricalFifthFiniteFallbackArchivePayment.rowsFromRecords records)
    (P1HistoricalFifthFiniteFallbackArchivePayment.admissionFromRecords records) e q chi omega
  obtain ⟨m,N0,hm,hN0,H⟩ :=
    P1HistoricalFifthFiniteFallbackArchivePayment.exists_checked_fourth_actual_fifth_raw_density_eighth
      records e q chi omega he hes hchi
  refine ⟨m,N0,hm,hN0,?_⟩
  intro N hN hEven
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  constructor
  · rw [raw11_difference_eq_raw5 d m N hNr]
    exact H N hN hEven
  · intro S hS
    rw [raw87_difference_eq_raw5 S hS d m N hNr]
    exact H N hN hEven

open P1HistoricalFifthFiniteFallbackPhysicalDensity (normalize)
open private normalize_mono normalize_reserve from ImbalancedChen.P1HistoricalFifthFiniteFallbackPhysicalDensity
open P1HistoricalFifthCommonSourceData (sourceData)
open P1HistoricalFifthFiniteFallbackArchivePayment (rowsFromRecords admissionFromRecords)
open P1OriginalPrefixRowDecodeSoundness (FourthWireRow)
open P4AAll22OriginalKLedger20261024zSourceOnly (densityReserve)

abbrev physicalAt (P : Bool → List ℕ → Bool) (N : ℕ) (w z L : ℝ) :=
  physicalDensitySum (actualSmallRoughModuli (P false) N N w z)
    (actualSmallRoughRho (P false) N N w z L)

/-- The uniform actual presieve theorem is instantiated AFTER the common
mesh is fixed. The same epsilon pays the actual eleven stage and, once
the saved-sixth source boundary is certified, the complete chronology
with the actual 87-domain continuation. No extra density payment for
each stage is introduced. -/
theorem exists_same_mesh_late_physical_payment
    (records : List FourthWireRow) (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (he : 0 < (e:ℝ)) (hes : (e:ℝ) < (3/256:ℝ)/100)
    (hchi : chi < (e:ℝ)/10) (nu eta epsilonMax : ℝ)
    (hnu : 0 < nu) (heta : 0 < eta) (hmax : 0 < epsilonMax) :
    let d := sourceData (rowsFromRecords records) (admissionFromRecords records) e q chi omega
    ∃ m : ℕ, 2 ≤ m ∧ ∃ epsilon : ℝ,
      0 < epsilon ∧ epsilon < 1/8 ∧ epsilon < epsilonMax ∧
      nu*epsilon < sigma m/128 ∧
      ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N ≥ N0, Even N →
        let w := (N:ℝ)^(nu*epsilon^2)
        let z := (N:ℝ)^(19/96:ℝ)
        let L := (N:ℝ)^(nu*epsilon)
        1 < w ∧ 1 < L ∧ w ≤ z ∧ w ≤ L ∧ z ≤ (N:ℝ) ∧
        normalize N (physicalAt (elevenPolicy d m N true) N w z L) ≤
          normalize N (rawRoot (elevenPolicy d m N false) N) + densityReserve/8 + eta ∧
        (∀ S : SavedSixthInput, (∀ i t, S.source i t → t 0 ≤ mu) →
          normalize N (physicalAt (raw87Policy N (completePolicy6 S d m N true)) N w z L) ≤
            normalize N (rawRoot (raw87Policy N (completePolicy6 S d m N false)) N) +
              densityReserve/8 + eta) := by
  let d := sourceData (rowsFromRecords records) (admissionFromRecords records) e q chi omega
  obtain ⟨m,Nd,hm,hNd,Hd⟩ := exists_same_mesh_late_raw_payment records e q chi omega he hes hchi
  let r : ℝ := (19/96:ℝ)/nu
  have hr : 0 < r := div_pos (by norm_num) hnu
  have hnr : nu*r = (19/96:ℝ) := by
    dsimp only [r]
    field_simp [hnu.ne']
  let E := min epsilonMax (sigma m/(128*nu))
  have hE : 0 < E := lt_min hmax (div_pos (sigma_pos m) (by positivity))
  obtain ⟨eps,hε,hε8,hεE,hεr,Nb,hNb,Hb⟩ :=
    exists_actualSmallRoughRho_density_le_full_reserve nu r eta E hnu hr heta hE
  have hεsigma : nu*eps < sigma m/128 := by
    have H := (lt_div_iff₀ (show 0 < 128*nu by positivity)).mp
      (hεE.trans_le (min_le_right epsilonMax _))
    linarith only [H]
  refine ⟨m,hm,eps,hε,hε8,hεE.trans_le (min_le_left _ _),hεsigma,
    max Nd Nb,hNd.trans (le_max_left _ _),?_⟩
  intro N hN hEven
  have hN2 : 2 ≤ N := hNd.trans ((le_max_left _ _).trans hN)
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  let w := (N:ℝ)^(nu*eps^2)
  let z := (N:ℝ)^(19/96:ℝ)
  let L := (N:ℝ)^(nu*eps)
  have hw : 1 < w := Real.one_lt_rpow hNr (mul_pos hnu (sq_pos_of_pos hε))
  have hL : 1 < L := Real.one_lt_rpow hNr (mul_pos hnu hε)
  have hwz : w ≤ z := by
    apply Real.rpow_le_rpow_of_exponent_le hNr.le
    rw [←hnr]
    exact mul_le_mul_of_nonneg_left hεr hnu.le
  have hwL : w ≤ L := by
    apply Real.rpow_le_rpow_of_exponent_le hNr.le
    apply mul_le_mul_of_nonneg_left _ hnu.le
    nlinarith [mul_nonneg hε.le (show 0 ≤ 1-eps by linarith)]
  have hzN : z ≤ (N:ℝ) := by
    simpa only [z,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNr.le
      (by norm_num : (19/96:ℝ) ≤ 1)
  have hc : (N:ℝ)^(nu*r) ≤ (N:ℝ) := by simpa only [hnr] using hzN
  have transfer (P Q : Bool → List ℕ → Bool)
      (H : |(rawRoot P N-rawRoot Q N)*Real.log (N:ℝ)/singularSeries N| < densityReserve/8) :
      normalize N (physicalAt Q N w z L) ≤ normalize N (rawRoot P N) + densityReserve/8 + eta := by
    have h := Hb N ((le_max_right _ _).trans hN) hEven N hc (Q false)
    dsimp only at h
    simp only [hnr] at h
    change physicalAt Q N w z L ≤ rawRoot Q N + eta * singularSeries N / Real.log (N:ℝ) at h
    have hh := normalize_mono N hN2 h
    have hbound : normalize N (physicalAt Q N w z L) ≤ normalize N (rawRoot Q N) + eta := by
      have Hnorm : normalize N (rawRoot Q N + eta * singularSeries N / Real.log (N:ℝ)) =
          normalize N (rawRoot Q N) + normalize N (eta * singularSeries N / Real.log (N:ℝ)) := by
        unfold P1HistoricalFifthFiniteFallbackPhysicalDensity.normalize
        ring
      rw [Hnorm,normalize_reserve N hN2 eta] at hh
      exact hh
    have Hraw := (abs_lt.mp H).1
    rw [sub_mul,sub_div] at Hraw
    change -(densityReserve/8) < normalize N (rawRoot P N)-normalize N (rawRoot Q N) at Hraw
    linarith only [Hraw,hbound]
  have hd := Hd N ((le_max_left _ _).trans hN) hEven
  exact ⟨hw,hL,hwz,hwL,hzN,transfer _ _ hd.1,fun S hS => transfer _ _ (hd.2 S hS)⟩

end
end ImbalancedChen.P1HistoricalFifthFiniteFallbackLaterPreservation
