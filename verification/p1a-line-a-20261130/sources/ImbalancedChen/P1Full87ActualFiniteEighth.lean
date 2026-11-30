import ImbalancedChen.P4AOriginalFull87FiniteEighthCap
import ImbalancedChen.P1SavedSixthFirstKeyBinding

/-! The original finite eighth cap read, attached to the already bound
actual saved-sixth chronology. The chosen original source is sound.
Coverage by every source requires the distinct original owner-uniqueness
obligation; no replacement tie rule is asserted. -/
namespace ImbalancedChen.P1Full87ActualFiniteEighth
noncomputable section
open scoped Classical BigOperators
open Set VariableEnvelope
open P4AOriginalFull87SourceDictionary
open P4AOriginalFull87StrictActionTrim
open P4AOriginalFull87FiniteEighthCap
open P4AOriginalFull87HistoryCore (width)
open P5OriginalCommonRefinedConstructor (OriginalData)
open P1HistoricalFifthFiniteFallbackPolicy (point)
open P1HistoricalFifthFiniteFallbackLaterPreservation
  (sourceOwner ownerAtPrefix completePolicy6 complete6 splice6_even)
open P1SavedSixthFirstKeyBinding (actualSaved)
open P1HistoricalFifthFiniteFallbackArchivePreservation (firstCoord firstCoord_eq)

theorem sourceOwner_sound {t : Point} {c : Cell} (h : sourceOwner t = some c) :
    Source c t := by
  unfold sourceOwner at h
  split_ifs at h with hs
  · exact (Option.some.inj h) ▸ Classical.choose_spec hs

theorem ownerAtPrefix_sound {N : ℝ} {pre : List ℕ} {c : Cell}
    (h : ownerAtPrefix N pre = some c) :
    8 ≤ pre.length ∧ Source c (point N 8 pre) := by
  unfold ownerAtPrefix at h
  split_ifs at h with hl
  · exact ⟨hl,sourceOwner_sound h⟩

def selectedCap (delta : ℝ) (n : ℕ) (N : ℝ) (pre : List ℕ) : Option ℚ :=
  match ownerAtPrefix N pre with
  | none => none
  | some c =>
      if point N 8 pre ∈ trim c delta then
        some (finiteCap n c (point N 8 pre)) else none

theorem selectedCap_some_spec {delta : ℝ} {n : ℕ} {N : ℝ}
    {pre : List ℕ} {a : ℚ} (ha : selectedCap delta n N pre = some a) :
    ∃ c : Cell, ownerAtPrefix N pre = some c ∧
      point N 8 pre ∈ trim c delta ∧ a = finiteCap n c (point N 8 pre) := by
  cases ho : ownerAtPrefix N pre with
  | none => simp [selectedCap,ho] at ha
  | some c =>
      by_cases ht : point N 8 pre ∈ trim c delta
      · have he : finiteCap n c (point N 8 pre) = a := by
          simpa only [selectedCap,ho,if_pos ht,Option.some.injEq] using ha
        exact ⟨c,rfl,ht,he.symm⟩
      · simp [selectedCap,ho,ht] at ha

theorem selectedCap_append (delta : ℝ) (n : ℕ) (N : ℝ)
    (later pre : List ℕ) (hl : 8 ≤ pre.length) :
    selectedCap delta n N (later ++ pre) = selectedCap delta n N pre := by
  have hlen : 8 ≤ (later ++ pre).length := by simp; omega
  have hp : point N 8 (later ++ pre) = point N 8 pre := by
    simp only [point,rosserAncestor_append 8 later pre hl]
  simp only [selectedCap,ownerAtPrefix,if_pos hlen,if_pos hl,hp]

/-- Actual read license, with the strict source and the exact physical
ancestor. The finite alphabet does not depend on N. -/
theorem selectedCap_licensed {delta : ℝ} (hd : 0 < delta)
    {n : ℕ} (hn : 4 * width n < delta) {N : ℝ}
    {pre : List ℕ} {a : ℚ} (ha : selectedCap delta n N pre = some a) :
    ∃ c : Cell, ownerAtPrefix N pre = some c ∧ 8 ≤ pre.length ∧
      Source c (point N 8 pre) ∧ a ∈ alphabet n ∧
      delta/2 < (a:ℝ) ∧ comparison c (point N 8 pre) + delta/2 < (a:ℝ) ∧
      (∀ j, prefixSquareExpr (point N 8 pre) j + delta/2 < (a:ℝ)) ∧
      (∀ j ∉ selected c, selectedSquareExpr (selected c) (point N 8 pre) j + delta/2 < (a:ℝ)) ∧
      (a:ℝ)+width n < v (∑ j ∈ selected c, point N 8 pre j) ∧
      (a:ℝ) < (153/256:ℝ) ∧
      (a:ℝ) < (∑ j, point N 8 pre j)+3*point N 8 pre 7 := by
  obtain ⟨c,ho,ht,rfl⟩ := selectedCap_some_spec ha
  have hs := ownerAtPrefix_sound ho
  have hlic := finiteCap_licensed n hd hn ht
  have hup := finiteCap_upper n hs.2
  exact ⟨c,ho,hs.1,hs.2,finiteCap_mem_alphabet n hs.2,
    hlic.1,hlic.2.1,hlic.2.2.1,hlic.2.2.2.1,hlic.2.2.2.2.2,hup.1,hup.2⟩

abbrev parent6 (d : OriginalData) (m N : ℕ) (finite : Bool) :=
  completePolicy6 actualSaved d m N finite

/-- Only the eighth continuation changes. The actual sixth ancestor is
the one supplied by the original byte-bound saved archive. -/
def policy (delta : ℝ) (n : ℕ) (d : OriginalData) (m N : ℕ)
    (finite : Bool) : Bool → List ℕ → Bool :=
  firstExitDepthSplicePolicy 8 (parent6 d m N finite) (fun pos pre =>
    match selectedCap delta n N pre with
    | none => parent6 d m N finite pos pre
    | some a => ordinaryParityRosserPolicy false ((N:ℝ)^(a:ℝ)) pos pre)

theorem through_eight (delta : ℝ) (n : ℕ) (d : OriginalData) (m N : ℕ)
    (finite pos : Bool) (pre : List ℕ) (hl : pre.length ≤ 8) :
    policy delta n d m N finite pos pre = parent6 d m N finite pos pre := by
  simp only [policy,firstExitDepthSplicePolicy,if_pos hl]

theorem no_action_inherits (delta : ℝ) (n : ℕ) (d : OriginalData) (m N : ℕ)
    (finite pos : Bool) (pre : List ℕ) (h : selectedCap delta n N pre = none) :
    policy delta n d m N finite pos pre = parent6 d m N finite pos pre := by
  by_cases hl : pre.length ≤ 8
  · exact through_eight delta n d m N finite pos pre hl
  · simp only [policy,firstExitDepthSplicePolicy,if_neg hl,h]

theorem policy_even (delta : ℝ) (n : ℕ) (d : OriginalData) (m N : ℕ)
    (finite : Bool) (pre : List ℕ) :
    policy delta n d m N finite true pre = true := by
  have hp := splice6_even d m N finite (complete6 actualSaved d m N finite) pre
  by_cases hl : pre.length ≤ 8
  · rw [through_eight delta n d m N finite true pre hl]
    exact hp
  · simp only [policy,firstExitDepthSplicePolicy,if_neg hl]
    cases selectedCap delta n N pre
    · exact hp
    · simp [ordinaryParityRosserPolicy,oddFirstExitPolicy]

theorem frozen_descendants (delta : ℝ) (n : ℕ) (d : OriginalData) (m N : ℕ)
    (finite pos : Bool) (pre later : List ℕ) (hl : 8 ≤ pre.length)
    (hmore : 8 < (later ++ pre).length) {a : ℚ}
    (ha : selectedCap delta n N pre = some a) :
    policy delta n d m N finite pos (later ++ pre) =
      ordinaryParityRosserPolicy false ((N:ℝ)^(a:ℝ)) pos (later ++ pre) := by
  simp only [policy,firstExitDepthSplicePolicy,if_neg (not_le.mpr hmore),
    selectedCap_append delta n N later pre hl,ha]

end
end ImbalancedChen.P1Full87ActualFiniteEighth
