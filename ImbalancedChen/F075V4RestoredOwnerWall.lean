import ImbalancedChen.F075V4NativeLabelCover
import ImbalancedChen.P5OriginalSourceBankRestoredSupport
import ImbalancedChen.F075V4HistoricalWallMass

/-!
F075: the literal restored owner and the second-cube historical wall.
No new owner, restoration bank, or coefficient is selected. The wall
estimate is a reciprocal-totient mass estimate on fixed positive compact
boxes, before the target N. It does not pay the signed PP remainder.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators
open P2OriginalLowerCompactStartCapConstructor
open P2LowerCapPlanIntegerRetention
open P2OriginalLowerRoundedCellOwnership
open P2LowerFiniteCellRounding (rawSupport label «universe» rawSupport_subset_universe)
open P5OriginalStartsCommonBetaCount

/-- The actual restored coefficient owner is either on the old raw
carrier or in a unique original sourceBank slab, with its own frozen
ordinary Rosser level. This includes outward-rounded nonzero products. -/
theorem f075_restored_owner_original_or_slab (S : CompactStart)
    (m N cap : ℕ) (e : ℚ) (seedBuffer w tau L : ℝ)
    (s d : ℕ)
    (hs : s ∈ actualSmallRosserSupport N cap w)
    (hd : d ∈ «universe» N cap w (cutoffH N)) :
    let T := originalLowerSourceTable S m e seedBuffer
    let old := retainEven (compactPlan S T seedBuffer)
      (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap seedBuffer) N
    let policy := sourceBankRestoredPolicyFromTable S T seedBuffer N
    let owner := retainedCellOwner policy N cap w (cutoffH N) tau (label N tau d)
    let pre := rosserAncestor 4 owner.primeFactorsList
    P2LowerFiniteCellBetaCompiler.rho policy N cap w (cutoffH N) tau L (s*d) ≠ 0 →
      owner ∈ rawSupport policy N cap w (cutoffH N) ∧
      label N tau owner = label N tau d ∧
      (owner ∈ rawSupport old N cap w (cutoffH N) ∨
        (4 ≤ owner.primeFactorsList.length ∧ old pre = false ∧
          ∃ box ∈ sourceBank,
            slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) pre = true ∧
            (∀ other ∈ sourceBank,
              slabPick N (m800Region other (qA0 other : ℝ) (qA1 other : ℝ)) pre = true →
                other = box) ∧
            ordinaryRosserPrefixAdmissible true
              ((N : ℝ) ^ (qCap box (winningCode box) : ℝ)) owner.primeFactorsList)) := by
  dsimp only
  intro hactive
  let T := originalLowerSourceTable S m e seedBuffer
  let old := retainEven (compactPlan S T seedBuffer)
    (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap seedBuffer) N
  let pick := fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ))
  let Q := fun box (_ : List ℕ) => (N : ℝ) ^ (qCap box (winningCode box) : ℝ)
  let policy := sourceBankRestoredPolicyFromTable S T seedBuffer N
  let owner := retainedCellOwner policy N cap w (cutoffH N) tau (label N tau d)
  let pre := rosserAncestor 4 owner.primeFactorsList
  have hw := label_mem_of_nonzero_rounded_product policy N cap w (cutoffH N) tau L hs hd hactive
  obtain ⟨hraw, hl⟩ := retainedCellOwner_raw_and_label policy N cap w (cutoffH N) tau hw
  refine ⟨hraw, hl, ?_⟩
  have hraw' : owner ∈ rawSupport
      (restoredStartRetain old (restoreFamilyPick sourceBank pick)
        (restoreFamilyLevel sourceBank pick Q)) N cap w (cutoffH N) := hraw
  rcases restored_raw_support_cases old (restoreFamilyPick sourceBank pick)
      (restoreFamilyLevel sourceBank pick Q) N cap w (cutoffH N) hraw' with ho | hr
  · exact Or.inl ho
  · right
    obtain ⟨hlen, hflag, hadm⟩ := hr
    have hflag' : (restoreFamilyPick sourceBank pick pre && !(old pre)) = true := hflag
    have hp : restoreFamilyPick sourceBank pick pre = true :=
      (Bool.and_eq_true.mp hflag').1
    have hn : old pre = false := by
      have h := (Bool.and_eq_true.mp hflag').2
      cases he : old pre <;> simp [he] at h ⊢
    have hex : ∃ box ∈ sourceBank, pick box pre = true := by
      simpa only [restoreFamilyPick, decide_eq_true_eq] using hp
    obtain ⟨box,hbox,hpick⟩ := hex
    refine ⟨hlen, hn, box, hbox, hpick, ?_, ?_⟩
    · intro other ho hother
      by_contra hne
      have hdis := Set.disjoint_left.mp (m800Region_disjoint hne.symm
        (qA0 box : ℝ) (qA1 box : ℝ) (qA0 other : ℝ) (qA1 other : ℝ))
      exact hdis (decide_eq_true_eq.mp hpick) (decide_eq_true_eq.mp hother)
    · have hQ := sourceBank_restoreFamilyLevel_eq_of_pick N pre box hbox hpick
      change ordinaryRosserPrefixAdmissible true
        (restoreFamilyLevel sourceBank pick Q pre) owner.primeFactorsList at hadm
      rw [show restoreFamilyLevel sourceBank pick Q pre =
        (N : ℝ) ^ (qCap box (winningCode box) : ℝ) from hQ] at hadm
      exact hadm


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_restored_owner_original_or_slab

