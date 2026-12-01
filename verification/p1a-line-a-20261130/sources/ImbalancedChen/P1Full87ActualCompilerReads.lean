import ImbalancedChen.P1Full87ActualFiniteEighth
import ImbalancedChen.P4ACommonPolicyTaggedCompiler

/-!
Frozen reads of the current actual saved-sixth/finite-eighth policy.
The finite tag records the above-mu branch, the actual finite second and
third caps, the actual eighth owner and cap, and the existing bounded
original historical word. Its alphabet is fixed before N and tau.

The native mode is the unchanged actual complete-sixth continuation.
No native affine-sign partition, complete retained-support decision, or
arbitrary caller-supplied tag is encoded. The two row-geometry premises
are exactly the existing fourth and fifth source conditions; the actual
wire-record constructor and indexed fifth bank supply them separately.
This file binds reads, not a compiler density payment or factorization.
Verification scope and receipts are tracked separately.
-/
namespace ImbalancedChen.P1Full87ActualCompilerReads
noncomputable section
open scoped Classical BigOperators
open VariableEnvelope (mu)
open P5OriginalCommonRefinedConstructor (OriginalData originalSeed)
open P1HistoricalFifthFiniteFallbackPolicy (point secondRead thirdRead)
open P1HistoricalFifthFiniteFallbackGuardPayment (retainedCap)
open P1HistoricalFifthFiniteFallbackSignedTree
  (base cap2 cap3 base_through_two base_rank_three base_after_three)
open P1HistoricalFifthFiniteFallbackLateLedger
  (policy5 cap3_ancestor ideal_policy5_exact)
open P1HistoricalFifthFiniteFallbackArchivePreservation
  (firstCoord firstCoord_ancestor policy5_below_agree
    policy4_above_eq_parent policy5_above_eq_policy4)
open P1HistoricalFifthFiniteFallbackLaterPreservation
  (ownerAtPrefix complete6 completePolicy6 splice6 splice6_through
    complete6_below_agree complete6_above_inherits splice6_above_eq_parent)
open P1SavedSixthFirstKeyBinding (actualSaved actualSaved_below)
open P1Full87ActualFiniteEighth (parent6 policy selectedCap)
open P4AOriginalFull87SourceDictionary (Cell)
open P4ACommonPolicyTaggedCompiler (historicalTag stageTag)

attribute [local irreducible] P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

abbrev keep (delta : ℝ) (n : ℕ) (d : OriginalData) (m N : ℕ) :=
  policy delta n d m N true false

/-- The actual original Gamma table and its inherited scalar. -/
def seedAlphabet (d : OriginalData) : Finset ℚ :=
  insert ((299/500:ℚ)-2*d.e)
    ((HistoricalThirdCoarse.cells (d.e:ℝ) d.chi d.m).image fun j =>
      HistoricalThirdCoarse.gamma (d.e:ℝ) (HistoricalThirdCoarse.box d.m j)-2*d.e)

private theorem seed_mem (d : OriginalData) (N : ℝ) (pre : List ℕ) :
    originalSeed d N pre ∈ (seedAlphabet d).image (fun a : ℚ => (a:ℝ)) := by
  unfold originalSeed P1OriginalVariableFourthContinuation.seedExponent
  by_cases hs : P1ThirdFallbackSupport.supported (d.e:ℝ) d.chi d.m d.omega N
      (rosserAncestor 3 pre)
  · rw [P1CoarseFirstCubeFallbackMargin.effectiveExponent,if_pos hs]
    obtain ⟨j,hj,ht⟩ := hs.2
    rw [HistoricalThirdCoarse.exponent_on_cell _ _ _ _ j hj ht]
    have hq : HistoricalThirdCoarse.gamma (d.e:ℝ)
        (HistoricalThirdCoarse.box d.m j)-2*d.e ∈ seedAlphabet d :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    simpa [HistoricalThirdCoarse.levelExponent] using
      (Finset.mem_image_of_mem (fun a : ℚ => (a:ℝ)) hq)
  · rw [P1CoarseFirstCubeFallbackMargin.effectiveExponent,if_neg hs]
    have hq : (299/500:ℚ)-2*d.e ∈ seedAlphabet d := Finset.mem_insert_self _ _
    simpa [HistoricalThirdCoarse.initial,VariableEnvelope.extendedDistributionCap] using
      (Finset.mem_image_of_mem (fun a : ℚ => (a:ℝ)) hq)

/-- Only original table values and the actual eighth alphabet occur. -/
def scalars (n : ℕ) (d : OriginalData) (m : ℕ) : Finset ℝ :=
  (((seedAlphabet d).image (fun a : ℚ => (a:ℝ)) ∪
    Finset.univ.image (fun j : P4AFallbackCanonicalBanks.Label 2 m =>
      (P4AFallbackCanonicalBanks.level2 m j:ℝ))) ∪
    Finset.univ.image (fun j : P4AFallbackCanonicalBanks.Label 3 m =>
      (P4AFallbackCanonicalBanks.level3 m j:ℝ))) ∪
    (P4AOriginalFull87FiniteEighthCap.alphabet n).image (fun a : ℚ => (a:ℝ))

abbrev Scalar (n : ℕ) (d : OriginalData) (m : ℕ) :=
  {a : ℝ // a ∈ scalars n d m}

private theorem seed_mem_scalars (n : ℕ) (d : OriginalData) (m : ℕ)
    (N : ℝ) (pre : List ℕ) : originalSeed d N pre ∈ scalars n d m :=
  Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (seed_mem d N pre)))

private theorem second_mem (n : ℕ) (d : OriginalData) {m : ℕ} {N : ℝ}
    {pre : List ℕ} {a : ℚ} (ha : secondRead m N pre = some a) :
    (a:ℝ) ∈ scalars n d m := by
  obtain ⟨j,_,hj⟩ := P4AOriginalFiniteFallbackBank.read_some_iff.mp ha
  obtain ⟨_,rfl⟩ := (P4AFallbackCanonicalBanks.second_some_iff m j a).mp hj
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)))

private theorem third_mem (n : ℕ) (d : OriginalData) {m : ℕ} {N : ℝ}
    {pre : List ℕ} {a : ℚ} (ha : thirdRead m N pre = some a) :
    (a:ℝ) ∈ scalars n d m := by
  obtain ⟨j,_,hj⟩ := P4AOriginalFiniteFallbackBank.read_some_iff.mp ha
  obtain ⟨_,rfl⟩ := (P4AFallbackCanonicalBanks.third_some_iff m j a).mp hj
  exact Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))

private theorem retained_mem {s : Finset ℝ} {a : ℝ} {o : Option ℚ}
    (ha : a ∈ s) (ho : ∀ b, o = some b → (b:ℝ) ∈ s) : retainedCap a o ∈ s := by
  cases o with
  | none => exact ha
  | some b =>
    change max a (b:ℝ) ∈ s
    by_cases hab : a ≤ (b:ℝ)
    · rw [max_eq_right hab]; exact ho b rfl
    · rw [max_eq_left (le_of_not_ge hab)]; exact ha

theorem cap2_mem (n : ℕ) (d : OriginalData) (m : ℕ) (N : ℝ) (pre : List ℕ) :
    cap2 d m N true pre ∈ scalars n d m :=
  retained_mem (seed_mem_scalars n d m N pre) (fun _ h => second_mem n d h)

theorem cap3_mem (n : ℕ) (d : OriginalData) (m : ℕ) (N : ℝ) (pre : List ℕ) :
    cap3 d m N true pre ∈ scalars n d m := by
  change (if P5OriginalAboveMuThirdLowerPhysicalCoefficient.thirdGuard N pre then
    retainedCap (originalSeed d N pre) (thirdRead m N pre) else cap2 d m N true pre) ∈ _
  split_ifs
  · exact retained_mem (seed_mem_scalars n d m N pre) (fun _ h => third_mem n d h)
  · exact cap2_mem n d m N pre

private theorem eighth_mem (n : ℕ) (d : OriginalData) (m : ℕ) {delta N : ℝ}
    {pre : List ℕ} {a : ℚ} (ha : selectedCap delta n N pre = some a) :
    (a:ℝ) ∈ scalars n d m := by
  obtain ⟨c,hc,_,rfl⟩ := P1Full87ActualFiniteEighth.selectedCap_some_spec ha
  have hq := P4AOriginalFull87FiniteEighthCap.finiteCap_mem_alphabet n
    (P1Full87ActualFiniteEighth.ownerAtPrefix_sound hc).2
  exact Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun a : ℚ => (a:ℝ)) hq)

/-- The owner is the actual source owner of the same selected cap. -/
def eighthRead (delta : ℝ) (n : ℕ) (d : OriginalData) (m : ℕ)
    (N : ℝ) (pre : List ℕ) : Option (Cell × Scalar n d m) :=
  match ha : selectedCap delta n N pre with
  | none => none
  | some a => some (Classical.choose (P1Full87ActualFiniteEighth.selectedCap_some_spec ha),
      ⟨(a:ℝ),eighth_mem n d m ha⟩)

private theorem eighthRead_none (d : OriginalData) (m : ℕ)
    {delta : ℝ} {n : ℕ} {N : ℝ} {pre : List ℕ}
    (ha : selectedCap delta n N pre = none) :
    eighthRead delta n d m N pre = none := by
  unfold eighthRead
  split
  · rfl
  · rename_i b hb
    simp [ha] at hb

private theorem eighthRead_some (d : OriginalData) (m : ℕ)
    {delta : ℝ} {n : ℕ} {N : ℝ} {pre : List ℕ} {a : ℚ}
    (ha : selectedCap delta n N pre = some a) :
    eighthRead delta n d m N pre =
      some (Classical.choose (P1Full87ActualFiniteEighth.selectedCap_some_spec ha),
        ⟨(a:ℝ),eighth_mem n d m ha⟩) := by
  unfold eighthRead
  split
  · rename_i hn
    simp [ha] at hn
  · rename_i b hb
    have hba : b = a := Option.some.inj (hb.symm.trans ha)
    subst b
    rfl

abbrev Reads (n : ℕ) (d : OriginalData) (m : ℕ) :=
  Bool × Scalar n d m × Scalar n d m × Option (Cell × Scalar n d m)

def reads (delta : ℝ) (n : ℕ) (d : OriginalData) (m N x : ℕ) : Reads n d m :=
  let h := x.primeFactorsList
  (decide (mu < firstCoord N h),
   ⟨cap2 d m N true h,cap2_mem n d m N h⟩,
   ⟨cap3 d m N true h,cap3_mem n d m N h⟩,
   eighthRead delta n d m N (rosserAncestor 8 h))

private def readWord {α : Type*} [Fintype α] (a : α) : List Bool :=
  List.ofFn fun i : Fin (Fintype.card α) => decide (a = (Fintype.equivFin α).symm i)

private theorem word_inj {α : Type*} [Fintype α] {a b : α}
    (h : readWord a = readWord b) : a = b := by
  unfold readWord at h
  have hh := congrFun (List.ofFn_injective h) ((Fintype.equivFin α) a)
  have ha : decide (a=a) = decide (b=a) := by simpa only [Equiv.symm_apply_apply] using hh
  exact (of_decide_eq_true (ha.symm.trans (decide_eq_true rfl))).symm

def tag (delta : ℝ) (n : ℕ) (d : OriginalData) (m N x : ℕ) : List Bool :=
  readWord (reads delta n d m N x) ++ historicalTag d N x

theorem read_tag {delta : ℝ} {n : ℕ} {d : OriginalData} {m N x y : ℕ}
    (ht : tag delta n d m N x = tag delta n d m N y) :
    reads delta n d m N x = reads delta n d m N y ∧
      historicalTag d N x = historicalTag d N y := by
  let B := Fintype.card (Reads n d m)
  have L (z : ℕ) : (readWord (reads delta n d m N z)).length = B := List.length_ofFn
  constructor
  · apply word_inj
    simpa only [tag,List.take_left' (L x),List.take_left' (L y)] using
      (congrArg (List.take B) ht)
  · simpa only [tag,List.drop_left' (L x),List.drop_left' (L y)] using
      (congrArg (List.drop B) ht)

inductive Mode (A : Type) | common | oldFifth | fixed (a : A) | native

def parentMode {n : ℕ} {d : OriginalData} {m : ℕ} (r : ℕ) (q : Reads n d m) :
    Mode (Scalar n d m) :=
  if r ≤ 2 then .common else if r ≤ 3 then .fixed q.2.1
  else if r ≤ 4 then .fixed q.2.2.1
  else if r ≤ 6 then (if q.1 then .fixed q.2.2.1 else .oldFifth)
  else if q.1 then .fixed q.2.2.1 else .native

def mode {n : ℕ} {d : OriginalData} {m : ℕ} (r : ℕ) (q : Reads n d m) :
    Mode (Scalar n d m) :=
  if r ≤ 8 then parentMode r q else q.2.2.2.elim (parentMode r q) (fun a => .fixed a.2)

def evaluate (d : OriginalData) (m N r x : ℕ) {A : Finset ℝ} :
    Mode {a : ℝ // a ∈ A} → Bool
  | .common => P5OriginalCommonRefinedConstructor.common3 d N false (rosserAncestor r x.primeFactorsList)
  | .oldFifth => P5OriginalCommonRefinedConstructor.policy5 d N false (rosserAncestor r x.primeFactorsList)
  | .fixed a => decide (ordinaryRosserPrefixAdmissible false ((N:ℝ)^a.val)
      (rosserAncestor r x.primeFactorsList))
  | .native => decide (ordinaryRosserPrefixAdmissible false
      ((N:ℝ)^(complete6 actualSaved d m N false (rosserAncestor 6 x.primeFactorsList)))
      (rosserAncestor r x.primeFactorsList))

private theorem cap2_ancestor (d : OriginalData) (m : ℕ) (N : ℝ)
    (k : ℕ) (hk : 3 ≤ k) (pre : List ℕ) :
    cap2 d m N true (rosserAncestor k pre) = cap2 d m N true pre := by
  simp only [cap2,if_true,originalSeed,P1OriginalVariableFourthContinuation.seedExponent,
    secondRead,point,rosserAncestor_nested 2 k (by omega),rosserAncestor_nested 3 k hk]

private theorem parent_above (d : OriginalData)
    (h4 : ∀ a ∈ d.rows4, d.licensed4 a → a.Geometry)
    (h5 : ∀ a ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega d.J5 a t → t 0 ≤ mu)
    (m N : ℕ) (hN : 1 ≤ (N:ℝ)) (pre : List ℕ) (hx : mu < firstCoord N pre) :
    parent6 d m N true false pre = base d m N true false pre := by
  calc
    _ = policy5 d m N true false pre :=
      splice6_above_eq_parent d m N true (complete6 actualSaved d m N true)
        (fun p _ hp => complete6_above_inherits actualSaved actualSaved_below d m N true p hp)
        false pre hx
    _ = P1HistoricalFifthFiniteFallbackLateLedger.policy4 d m N true false pre :=
      policy5_above_eq_policy4 d m N h5 true false pre hx
    _ = _ := policy4_above_eq_parent d m N hN h4 true false pre hx

private theorem parent_read (delta : ℝ) (n : ℕ) (d : OriginalData)
    (h4 : ∀ a ∈ d.rows4, d.licensed4 a → a.Geometry)
    (h5 : ∀ a ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega d.J5 a t → t 0 ≤ mu)
    (m N : ℕ) (hN : 1 ≤ (N:ℝ)) (r x : ℕ) (hr : r ≤ x.primeFactorsList.length) :
    parent6 d m N true false (rosserAncestor r x.primeFactorsList) =
      evaluate d m N r x (parentMode r (reads delta n d m N x)) := by
  let h := x.primeFactorsList
  let pre := rosserAncestor r h
  have hl : pre.length = r := by simp [pre,h,Nat.min_eq_left hr]
  have through4 (hr4 : r ≤ 4) : parent6 d m N true false pre = base d m N true false pre := by
    rw [show parent6 d m N true false pre = policy5 d m N true false pre from
      splice6_through d m N true _ false pre (by omega)]
    simp only [policy5,firstExitDepthSplicePolicy,if_pos (hl.trans_le hr4),
      P1HistoricalFifthFiniteFallbackLateLedger.parent]
  by_cases h2 : r ≤ 2
  · simp only [parentMode,if_pos h2,evaluate]
    change parent6 d m N true false pre = base d m N false false pre
    rw [through4 (by omega),base_through_two d m N true false pre (by omega),
      base_through_two d m N false false pre (by omega)]
  by_cases h3 : r ≤ 3
  · have hr3 : r = 3 := by omega
    simp only [parentMode,if_neg h2,if_pos h3,reads,evaluate]
    change parent6 d m N true false pre =
      ordinaryParityRosserPolicy false ((N:ℝ)^cap2 d m N true h) false pre
    rw [through4 (by omega),base_rank_three d m N hN true false pre (by omega)]
    rw [show cap2 d m N true pre = cap2 d m N true h from cap2_ancestor d m N r (by omega) h]
  by_cases h4r : r ≤ 4
  · simp only [parentMode,if_neg h2,if_neg h3,if_pos h4r,reads,evaluate]
    change parent6 d m N true false pre =
      ordinaryParityRosserPolicy false ((N:ℝ)^cap3 d m N true h) false pre
    rw [through4 h4r,base_after_three d m N hN true false pre (by omega)]
    rw [show cap3 d m N true pre = cap3 d m N true h from cap3_ancestor d m N true r (by omega) h]
  by_cases hx : mu < firstCoord N h
  · have hp : mu < firstCoord N pre := by rw [firstCoord_ancestor N r (by omega) h]; exact hx
    have hm : parentMode r (reads delta n d m N x) = .fixed
        ⟨cap3 d m N true h,cap3_mem n d m N h⟩ := by
      simp [parentMode,reads,h,h2,h3,h4r,hx]
    rw [hm]
    change parent6 d m N true false pre =
      ordinaryParityRosserPolicy false ((N:ℝ)^cap3 d m N true h) false pre
    rw [parent_above d h4 h5 m N hN pre hp,base_after_three d m N hN true false pre (by omega)]
    rw [show cap3 d m N true pre = cap3 d m N true h from cap3_ancestor d m N true r (by omega) h]
  · have hp : firstCoord N pre ≤ mu := by
      rw [firstCoord_ancestor N r (by omega) h]
      exact le_of_not_gt hx
    by_cases h6 : r ≤ 6
    · simp only [parentMode,if_neg h2,if_neg h3,if_neg h4r,if_pos h6,reads,
        show decide (mu < firstCoord N x.primeFactorsList) = false from decide_eq_false hx,evaluate]
      change parent6 d m N true false pre = P5OriginalCommonRefinedConstructor.policy5 d N false pre
      rw [show parent6 d m N true false pre = policy5 d m N true false pre from
        splice6_through d m N true _ false pre (by omega)]
      rw [← policy5_below_agree d m N hN false pre hp,ideal_policy5_exact]
    · simp only [parentMode,if_neg h2,if_neg h3,if_neg h4r,if_neg h6,reads,
        show decide (mu < firstCoord N x.primeFactorsList) = false from decide_eq_false hx,evaluate]
      have hlen : (rosserAncestor 6 pre).length = 6 := by
        simp only [rosserAncestor_length,hl]
        omega
      have hx6 : firstCoord N (rosserAncestor 6 pre) ≤ mu := by
        rw [firstCoord_ancestor N 6 (by omega) pre]; exact hp
      have hcap := complete6_below_agree actualSaved d m N (rosserAncestor 6 pre) hlen hx6
      change parent6 d m N true false pre =
        ordinaryParityRosserPolicy false
          ((N:ℝ)^complete6 actualSaved d m N false (rosserAncestor 6 h)) false pre
      simp only [parent6,completePolicy6,splice6,firstExitDepthSplicePolicy,
        if_neg (show ¬pre.length ≤ 6 by omega),frozenParityRosserPolicy,ancestorFrozenPolicy]
      rw [← hcap,show rosserAncestor 6 pre = rosserAncestor 6 h from
        rosserAncestor_nested 6 r (by omega) h]

private theorem selected_on_ancestor (delta : ℝ) (n : ℕ) (N : ℝ)
    (h : List ℕ) (r : ℕ) (h8 : 8 ≤ r) (hr : r ≤ h.length) :
    selectedCap delta n N (rosserAncestor r h) = selectedCap delta n N (rosserAncestor 8 h) := by
  have hl : 8 ≤ (rosserAncestor r h).length := by simp only [rosserAncestor_length]; omega
  have he : 8 ≤ (rosserAncestor 8 h).length := by simp only [rosserAncestor_length]; omega
  have hp : point N 8 (rosserAncestor r h) = point N 8 (rosserAncestor 8 h) := by
    simp only [point,rosserAncestor_nested 8 r h8,rosserAncestor_nested 8 8 le_rfl]
  simp only [selectedCap,ownerAtPrefix,if_pos hl,if_pos he,hp]

/-- Exact classification of the current finite policy on every canonical
prefix. Native mode retains its real raw sixth exponent, including all
saved, eleven-cell and later chronological actions. -/
theorem policy_read (delta : ℝ) (n : ℕ) (d : OriginalData)
    (h4 : ∀ a ∈ d.rows4, d.licensed4 a → a.Geometry)
    (h5 : ∀ a ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega d.J5 a t → t 0 ≤ mu)
    (m N : ℕ) (hN : 1 ≤ (N:ℝ)) (r x : ℕ) (hr : r ≤ x.primeFactorsList.length) :
    keep delta n d m N (rosserAncestor r x.primeFactorsList) =
      evaluate d m N r x (mode r (reads delta n d m N x)) := by
  have hl : (rosserAncestor r x.primeFactorsList).length = r := by
    simp [Nat.min_eq_left hr]
  have hp := parent_read delta n d h4 h5 m N hN r x hr
  by_cases h8 : r ≤ 8
  · simpa only [keep,P1Full87ActualFiniteEighth.through_eight delta n d m N true false _
      (hl.trans_le h8),mode,if_pos h8] using hp
  · have he := selected_on_ancestor delta n N x.primeFactorsList r (by omega) hr
    cases hc : selectedCap delta n N (rosserAncestor 8 x.primeFactorsList) with
    | none =>
      have hread := eighthRead_none d m hc
      simpa only [keep,policy,firstExitDepthSplicePolicy,hl,if_neg h8,he,hc,mode,
        reads,hread,Option.elim_none] using hp
    | some a =>
      have hread := eighthRead_some d m hc
      simp [keep,policy,firstExitDepthSplicePolicy,hl,h8,he,hc,mode,reads,hread,
        evaluate,ordinaryParityRosserPolicy,oddFirstExitPolicy]

theorem mode_bounds {n : ℕ} {d : OriginalData} {m : ℕ} (r : ℕ) (q : Reads n d m) :
    (mode r q = .common → r ≤ 4) ∧ (mode r q = .oldFifth → r ≤ 6) ∧
      (mode r q = .native → 6 < r) := by
  have hp : (parentMode r q = .common → r ≤ 4) ∧
      (parentMode r q = .oldFifth → r ≤ 6) ∧
      (parentMode r q = .native → 6 < r) := by
    unfold parentMode
    split_ifs <;> simp_all <;> omega
  by_cases h8 : r ≤ 8
  · simpa only [mode,if_pos h8] using hp
  · cases ho : q.2.2.2 with
    | none => simpa only [mode,if_neg h8,ho,Option.elim_none] using hp
    | some a => simp [mode,h8,ho]

private theorem blocks {F G : ℕ → List Bool} (n : ℕ)
    (hF : ∀ x, (F x).length=n) (hG : ∀ x, (G x).length=n) :
    ∀ xs : List ℕ, xs.flatMap F=xs.flatMap G → ∀ i ∈ xs, F i=G i := by
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro h i hi
    change F a++xs.flatMap F=G a++xs.flatMap G at h
    rcases List.mem_cons.mp hi with rfl | ht
    · simpa only [List.take_left' (hF i),List.take_left' (hG i)] using
        (congrArg (List.take n) h)
    · exact ih (by simpa only [List.drop_left' (hF a),List.drop_left' (hG a)] using
        (congrArg (List.drop n) h)) i ht

private theorem parity (xs : List ℕ) :
    evenListLength xs = decide (Even xs.length) := by
  induction xs with
  | nil => simp [evenListLength]
  | cons x xs ih =>
    simp only [evenListLength,ih,List.length_cons,Nat.even_add_one,decide_not]

theorem early_agree (d : OriginalData) (N x y r : ℕ) (hr : r ≤ 6)
    (hx : r ≤ x.primeFactorsList.length) (hy : r ≤ y.primeFactorsList.length)
    (ht : historicalTag d N x = historicalTag d N y)
    (ho : evenListLength (rosserAncestor r x.primeFactorsList) = false) :
    P5OriginalCommonRefinedConstructor.common3 d N false (rosserAncestor r x.primeFactorsList) =
      P5OriginalCommonRefinedConstructor.common3 d N false (rosserAncestor r y.primeFactorsList) ∧
    P5OriginalCommonRefinedConstructor.policy5 d N false (rosserAncestor r x.primeFactorsList) =
      P5OriginalCommonRefinedConstructor.policy5 d N false (rosserAncestor r y.primeFactorsList) := by
  let F (z i : ℕ) := stageTag d N (rosserAncestor i z.primeFactorsList)
  have hblocks : (List.range 9).flatMap (F x)=(List.range 9).flatMap (F y) := ht
  have hb := blocks 5 (F := F x) (G := F y) (fun _ => rfl) (fun _ => rfl)
    _ hblocks r (List.mem_range.mpr (by omega))
  have par (z : ℕ) (hz : r ≤ z.primeFactorsList.length) :
      evenListLength (rosserAncestor r z.primeFactorsList)=false := by
    have hlen : (rosserAncestor r z.primeFactorsList).length=r := by simp [Nat.min_eq_left hz]
    have hxlen : (rosserAncestor r x.primeFactorsList).length=r := by simp [Nat.min_eq_left hx]
    simpa only [parity,hlen,hxlen] using ho
  have h3 := congrArg (fun lst : List Bool => lst[1]?) hb
  have h5 := congrArg (fun lst : List Bool => lst[3]?) hb
  change some (P5OriginalCommonRefinedConstructor.common3 _ _ _ _) = some _ at h3
  change some (P5OriginalCommonRefinedConstructor.policy5 _ _ _ _) = some _ at h5
  simpa only [par x hx,par y hy] using And.intro (Option.some.inj h3) (Option.some.inj h5)

end
end ImbalancedChen.P1Full87ActualCompilerReads
