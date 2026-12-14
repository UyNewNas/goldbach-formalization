import ImbalancedChen.F075V4NativeLabelCover
import ImbalancedChen.P5OriginalSourceBankRestoredSupport
import ImbalancedChen.AffinePrimeWallReserve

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

/-- The single genuine historical hyperplane, in the original log
coordinates of the first three primes. -/
def f075SecondCubeWall : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0 + (3 : ℝ) • ContinuousLinearMap.proj 1

theorem f075_secondCubeWall_apply (t : Fin 3 → ℝ) :
    f075SecondCubeWall t = t 0 + 3*t 1 := by
  simp [f075SecondCubeWall]

theorem f075_secondCubeWall_ne_zero : f075SecondCubeWall ≠ 0 := by
  intro h
  have h' := congrArg (fun f : (Fin 3 → ℝ) →L[ℝ] ℝ => f (fun _ => 1)) h
  rw [f075_secondCubeWall_apply] at h'
  norm_num at h'

/-- Fix a strip tolerance before choosing the coarse mesh. The actual
reciprocal-totient mass of the second-cube wall is arbitrarily small.
This uses the existing genuine prime-box wall supplier. -/
theorem exists_f075_secondCubeWall_mass_lt {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (seed eta : ℝ) (heta : 0 < eta) :
    ∃ width : ℝ, 0 < width ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N →
        actualPrimeAffineWallStripMass N (fun _ : Fin 3 => a) (fun _ => b)
          (fun _ : Fin 1 => f075SecondCubeWall) (fun _ => seed) width < eta := by
  exact exists_actualPrimeAffineWallStrip_mass_lt ha hab
    (fun _ : Fin 1 => f075SecondCubeWall) (fun _ => seed)
    (fun _ => f075_secondCubeWall_ne_zero) eta heta

/-- A historical failure of width at most four coarse mesh steps is
contained in that actual prime wall; this is a weighted subset estimate,
not a pointwise replacement of a physical coefficient. -/
theorem f075_historical_miss_mass_le_wall (N : ℕ) (a b seed meshWidth width : ℝ)
    (hw : 4*meshWidth ≤ width) :
    (∑ p ∈ (actualPrimeBoxTuples N (fun _ : Fin 3 => a) (fun _ => b)).filter
      (fun p => 0 < seed -
        (actualPrimeTupleLog N p 0 + 3*actualPrimeTupleLog N p 1) ∧
        seed - (actualPrimeTupleLog N p 0 + 3*actualPrimeTupleLog N p 1) ≤
          4*meshWidth), ∏ i, 1 / ((p i : ℝ)-1)) ≤
      actualPrimeAffineWallStripMass N (fun _ : Fin 3 => a) (fun _ => b)
        (fun _ : Fin 1 => f075SecondCubeWall) (fun _ => seed) width := by
  classical
  unfold actualPrimeAffineWallStripMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpbox,hpos,hsmall⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpbox, ⟨0, ?_⟩⟩
    rw [f075_secondCubeWall_apply, abs_of_nonpos (by linarith only [hpos])]
    linarith only [hsmall,hw]
  · intro p hp _
    exact actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1


/-- The strip supplier yields one tolerance and one target threshold
for every later mesh fine enough relative to that tolerance. The
positive compact endpoints and historical seed are fixed in advance.
No uniformity in a changing seed is claimed. -/
theorem exists_f075_historical_miss_mass_lt {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (seed eta : ℝ) (heta : 0 < eta) :
    ∃ width : ℝ, 0 < width ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ (N : ℕ) (meshWidth : ℝ), N0 ≤ N → 4*meshWidth ≤ width →
        (∑ p ∈ (actualPrimeBoxTuples N (fun _ : Fin 3 => a) (fun _ => b)).filter
          (fun p => 0 < seed -
            (actualPrimeTupleLog N p 0 + 3*actualPrimeTupleLog N p 1) ∧
            seed - (actualPrimeTupleLog N p 0 + 3*actualPrimeTupleLog N p 1) ≤
              4*meshWidth), ∏ i, 1 / ((p i : ℝ)-1)) < eta := by
  obtain ⟨width, hw, N0, hN0, hmass⟩ :=
    exists_f075_secondCubeWall_mass_lt ha hab seed eta heta
  refine ⟨width, hw, N0, hN0, ?_⟩
  intro N meshWidth hN hm
  exact (f075_historical_miss_mass_le_wall N a b seed meshWidth width hm).trans_lt
    (hmass N hN)


end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_restored_owner_original_or_slab
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_secondCubeWall_mass_lt
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_historical_miss_mass_le_wall

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_historical_miss_mass_lt
