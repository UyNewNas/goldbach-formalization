import ImbalancedChen.P5OriginalSourceBankPhysicalDensity
import ImbalancedChen.P2OriginalLowerWCover
import ImbalancedChen.P2OriginalLowerCompactTraceBinding

/-! F075: the finite lower start table generated from the original endpoint
list, with causal checked parent caps. This is a geometric realization;
the signed distribution license and the historical saved gain integrals
are not inferred from the table. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical BigOperators
open P2OriginalLowerSelectedCapConstructor (Code BranchTable prefixCode strictSquareGates)
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2OriginalLowerWholeBoxBranchSelect (SourceForm SelectedBranchData bufferedCap ownPrefixSlots)
open P2OriginalLowerBoxAuxiliary (auxiliary physical)
open P2EnhancedLowerPhysicalNode (Slot selectedWord remainingWord)
open P2LowerCapPlanIntegerRetention
open P2PhysicalIncomingPrefixCells (CapChoice)
open P5OriginalStartsCommonBetaCount

/-- Literal bit mask; index 32 is reserved for the separate W branch. -/
def lowerSourceMask (k : ℕ) : Finset (Fin 5) :=
  Finset.univ.filter fun i => k.testBit i.val

def lowerSourceCap (S : CompactStart) {m : ℕ} (code : Code m) (e : ℚ) (k : ℕ) : ℚ :=
  if k = 32 then bufferedCap S code (2*e) ⟨32, SourceForm.wSlot 2, 2⟩
  else
    let I := lowerSourceMask k
    let L := ∑ i ∈ I, (boxOfCode S code).lo i
    let H := ∑ i ∈ I, (boxOfCode S code).hi i
    min ((1+L)/2) (min ((32-34*H)/39) (57/64-3*H/2)) - 2*e

/-- Exactly the original five third-rank tent masks; fourth and fifth
rank candidates contain the newly appended slot. W is separate. -/
def lowerSourceEligible (S : CompactStart) {m : ℕ} (rank : Fin 6)
    (code : Code m) (e : ℚ) (k : ℕ) : Prop :=
  if k = 32 then rank = 3 ∧ auxiliary S code e = physical S code e + e
  else k < 32 ∧
    ((rank = 3 ∧ k ∈ ({1,3,5,6,7} : Finset ℕ)) ∨
     (rank = 4 ∧ (3 : Fin 5) ∈ lowerSourceMask k ∧
       ∀ i ∈ lowerSourceMask k, i.val < 4) ∨
     (rank = 5 ∧ (4 : Fin 5) ∈ lowerSourceMask k))

def lowerSourceCandidates (S : CompactStart) {m : ℕ} (rank : Fin 6)
    (code : Code m) (e : ℚ) (parent : ℝ) : Finset ℕ :=
  (Finset.range 33).filter fun k =>
    lowerSourceEligible S rank code e k ∧
    branchGates S rank parent (lowerSourceCap S code e k : ℝ) code ∧
    let slots := ownPrefixSlots S rank code (if k = 32 then ∅ else lowerSourceMask k)
    strictSquareGates (lowerSourceCap S code e k : ℝ)
      (selectedWord slots).sum (remainingWord slots) ∧
      (∀ i : Fin 5, i.val < rank.val → (code i).1 ≠ none)

def lowerSourceWinners (S : CompactStart) {m : ℕ} (rank : Fin 6)
    (code : Code m) (e : ℚ) (parent : ℝ) : Finset ℕ :=
  let J := lowerSourceCandidates S rank code e parent
  if h : J.Nonempty then J.filter fun k =>
    lowerSourceCap S code e k = J.sup' h (lowerSourceCap S code e)
  else ∅

def lowerSourceIndex (S : CompactStart) {m : ℕ} (rank : Fin 6)
    (code : Code m) (e : ℚ) (parent : ℝ) : Option ℕ :=
  let J := lowerSourceWinners S rank code e parent
  if h : J.Nonempty then some (J.min' h) else none

theorem lowerSourceIndex_some (S : CompactStart) {m : ℕ} (rank : Fin 6)
    (code : Code m) (e : ℚ) (parent : ℝ) (k : ℕ)
    (hk : lowerSourceIndex S rank code e parent = some k) :
    k ∈ lowerSourceCandidates S rank code e parent ∧
      ∀ j ∈ lowerSourceCandidates S rank code e parent,
        lowerSourceCap S code e j ≤ lowerSourceCap S code e k := by
  let J := lowerSourceCandidates S rank code e parent
  let W := lowerSourceWinners S rank code e parent
  have hW : k ∈ W := by
    unfold lowerSourceIndex at hk
    change (if h : W.Nonempty then some (W.min' h) else none) = some k at hk
    split_ifs at hk with h
    · have hEq := Option.some.inj hk
      rw [← hEq]
      exact Finset.min'_mem W h
  unfold W lowerSourceWinners at hW
  change k ∈ (if h : J.Nonempty then J.filter (fun j =>
    lowerSourceCap S code e j = J.sup' h (lowerSourceCap S code e)) else ∅) at hW
  split_ifs at hW with h
  · obtain ⟨hm,heq⟩ := Finset.mem_filter.mp hW
    exact ⟨hm, fun j hj => heq ▸ Finset.le_sup' (lowerSourceCap S code e) hj⟩
  · simp at hW

theorem lowerSourceIndex_exists (S : CompactStart) {m : ℕ} (rank : Fin 6)
    (code : Code m) (e : ℚ) (parent : ℝ)
    (h : (lowerSourceCandidates S rank code e parent).Nonempty) :
    ∃ k, lowerSourceIndex S rank code e parent = some k := by
  obtain ⟨k,hk,heq⟩ := Finset.exists_mem_eq_sup' h (lowerSourceCap S code e)
  have hw : (lowerSourceWinners S rank code e parent).Nonempty := by
    refine ⟨k,?_⟩
    unfold lowerSourceWinners
    rw [dif_pos h]
    exact Finset.mem_filter.mpr ⟨hk,heq.symm⟩
  exact ⟨(lowerSourceWinners S rank code e parent).min' hw,by simp only [lowerSourceIndex,dif_pos hw]⟩

/-- The original checkedChoice reads the fixed cap; 2 is its existing
structural query label, not a new numerical sieve-function value. -/
def lowerSourceRow (S : CompactStart) {m : ℕ} (rank : Fin 6)
    (code : Code m) (e : ℚ) (parent : ℝ) : Option (ℚ × ℚ) :=
  (lowerSourceIndex S rank code e parent).map (fun k => (lowerSourceCap S code e k, 2))


/-- The padding code is not a physical lower cell. Every genuinely
selected slot of an active row must lie in the compact mesh. -/
theorem lowerSourceIndex_some_compact (S : CompactStart) {m : ℕ} (rank : Fin 6)
    (code : Code m) (e : ℚ) (parent : ℝ) (k : ℕ)
    (h : lowerSourceIndex S rank code e parent = some k) :
    ∀ i : Fin 5, i.val < rank.val → (code i).1 ≠ none :=
  (Finset.mem_filter.mp (lowerSourceIndex_some S rank code e parent k h).1).2.2.2.2

theorem lowerSourceRow_none_of_missing (S : CompactStart) {m : ℕ} (rank : Fin 6)
    (code : Code m) (e : ℚ) (parent : ℝ) (i : Fin 5)
    (hi : i.val < rank.val) (hmiss : (code i).1 = none) :
    lowerSourceRow S rank code e parent = none := by
  unfold lowerSourceRow
  cases h : lowerSourceIndex S rank code e parent with
  | none => rfl
  | some k => exact False.elim (lowerSourceIndex_some_compact S rank code e parent k h i hi hmiss)

def lowerThirdTable (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) : BranchTable m :=
  ⟨fun rank code => if rank = 3 then
    lowerSourceRow S 3 (prefixCode 3 code) e (baselineCap rho) else none⟩

def lowerFourthTable (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) : BranchTable m :=
  ⟨fun rank code => if rank = 4 then
    lowerSourceRow S 4 (prefixCode 4 code) e
      (cap3 S (lowerThirdTable S m e rho) rho (prefixCode 4 code))
    else (lowerThirdTable S m e rho).row rank code⟩

def originalLowerSourceTable (S : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ) : BranchTable m :=
  ⟨fun rank code => if rank = 5 then
    lowerSourceRow S 5 (prefixCode 5 code) e
      (cap4 S (lowerFourthTable S m e rho) rho (prefixCode 5 code))
    else (lowerFourthTable S m e rho).row rank code⟩

private theorem third_prefix_idem {m : ℕ} (code : Code m) :
    prefixCode 3 (prefixCode 3 code) = prefixCode 3 code := by
  funext i
  by_cases h : i.val < 3 <;> simp [prefixCode,h]

theorem originalLowerSourceTable_third_row (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (code : Code m) :
    (originalLowerSourceTable S m e rho).row 3 (prefixCode 3 code) =
      lowerSourceRow S 3 (prefixCode 3 code) e (baselineCap rho) := by
  simp [originalLowerSourceTable, lowerFourthTable, lowerThirdTable, third_prefix_idem]


private theorem source_prefix_nested {m : ℕ} (r s : ℕ) (hrs : r ≤ s) (code : Code m) :
    prefixCode r (prefixCode s code) = prefixCode r code := by
  funext i
  by_cases hi : i.val < r
  · simp [prefixCode, hi, lt_of_lt_of_le hi hrs]
  · simp [prefixCode, hi]

/-- The fourth row is computed using the FINAL table's actual frozen
third cap, not a separately selected parent. -/
theorem originalLowerSourceTable_fourth_row (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (code : Code m) :
    (originalLowerSourceTable S m e rho).row 4 (prefixCode 4 code) =
      lowerSourceRow S 4 (prefixCode 4 code) e
        (cap3 S (originalLowerSourceTable S m e rho) rho code) := by
  simp [originalLowerSourceTable, lowerFourthTable, lowerThirdTable,
    cap3, checkedCap, checkedChoice, source_prefix_nested]

/-- The fifth row similarly uses the frozen fourth cap of the same
complete table, including any inherited third or fourth row. -/
theorem originalLowerSourceTable_fifth_row (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (code : Code m) :
    (originalLowerSourceTable S m e rho).row 5 (prefixCode 5 code) =
      lowerSourceRow S 5 (prefixCode 5 code) e
        (cap4 S (originalLowerSourceTable S m e rho) rho code) := by
  simp [originalLowerSourceTable, lowerFourthTable, lowerThirdTable,
    cap4, cap3, checkedCap, checkedChoice, source_prefix_nested]


/-- A missing physical slot in a used prefix prevents a fresh row, even
when later prefixes are padded by the same code. The already fixed
ancestor row is not changed. -/
theorem originalLowerSourceTable_no_row_of_missing (S : CompactStart) {m : ℕ}
    (e : ℚ) (rho : ℝ) (rank : Fin 6) (code : Code m) (i : Fin 5)
    (hi : i.val < rank.val) (hmiss : (code i).1 = none) :
    (originalLowerSourceTable S m e rho).row rank (prefixCode rank.val code) = none := by
  have hp : ((prefixCode rank.val code) i).1 = none := by
    simpa only [prefixCode,if_pos hi] using hmiss
  by_cases h3 : rank = 3
  · subst rank
    rw [show (3:Fin 6).val = 3 from rfl, originalLowerSourceTable_third_row]
    exact lowerSourceRow_none_of_missing S 3 _ e _ i hi hp
  by_cases h4 : rank = 4
  · subst rank
    rw [show (4:Fin 6).val = 4 from rfl, originalLowerSourceTable_fourth_row]
    exact lowerSourceRow_none_of_missing S 4 _ e _ i hi hp
  by_cases h5 : rank = 5
  · subst rank
    rw [show (5:Fin 6).val = 5 from rfl, originalLowerSourceTable_fifth_row]
    exact lowerSourceRow_none_of_missing S 5 _ e _ i hi hp
  simp [originalLowerSourceTable,lowerFourthTable,lowerThirdTable,h3,h4,h5]

/-- A legal W row that strictly exceeds the other legal caps cannot
disappear from the actual finite selection. -/
theorem lowerSourceIndex_W_of_strict (S : CompactStart) {m : ℕ}
    (code : Code m) (e : ℚ) (parent : ℝ)
    (hW : 32 ∈ lowerSourceCandidates S 3 code e parent)
    (hmax : ∀ k ∈ lowerSourceCandidates S 3 code e parent, k ≠ 32 →
      lowerSourceCap S code e k < lowerSourceCap S code e 32) :
    lowerSourceIndex S 3 code e parent = some 32 := by
  obtain ⟨k,hk⟩ := lowerSourceIndex_exists S 3 code e parent ⟨32,hW⟩
  obtain ⟨hm,hbest⟩ := lowerSourceIndex_some S 3 code e parent k hk
  have heq : k = 32 := by
    by_contra hne
    exact (not_lt_of_ge (hbest 32 hW)) (hmax k hm hne)
  simpa only [heq] using hk

/-- All five actual third-rank tent masks use only the three original slots. -/
theorem lowerSource_third_mask (k : ℕ) (hk : k ∈ ({1,3,5,6,7} : Finset ℕ)) :
    ∀ i ∈ lowerSourceMask k, i.val < 3 := by
  have h : ∀ k ∈ ({1,3,5,6,7} : Finset ℕ),
      ∀ i : Fin 5, i ∈ lowerSourceMask k → i.val < 3 := by decide
  exact h k hk

/-- Actual W selection returns the same buffered scalar used in the
existing native W packet, and satisfies its two necessary geometric gates. -/
theorem lowerSource_selected_W (S : CompactStart) {m : ℕ} (code : Code m)
    (e : ℚ) (he : 0 < e) (parent : ℝ)
    (h : lowerSourceIndex S 3 code e parent = some 32) :
    auxiliary S code e = physical S code e + e ∧
    lowerSourceCap S code e 32 = physical S code e ∧
    branchGates S 3 parent (physical S code e : ℝ) code := by
  have hm := (lowerSourceIndex_some S 3 code e parent 32 h).1
  have hg := (Finset.mem_filter.mp hm).2
  have hw : auxiliary S code e = physical S code e + e := by
    simpa [lowerSourceEligible] using hg.1
  have hc : lowerSourceCap S code e 32 = physical S code e := by
    simp only [lowerSourceCap]
    exact P2OriginalLowerWCover.W_buffered_row_eq_physical S code e he hw _ rfl
  exact ⟨hw,hc,hc ▸ hg.2.1⟩

/-- The physical F075 result has no free candidate bank or branch table:
the restored second start uses the literal finite lower-source choices
above, with all history checks and the actual rounded beta attachment. -/
theorem exists_originalLowerSource_physical_density_minorant
    (delta epsilonMax : ℝ) (hd : 0 < delta) (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1/10000 ∧ epsilon < epsilonMax ∧
      ∀ (m : ℕ) (S : CompactStart) (e : ℚ) (rho tauMax : ℝ),
        S.start = .second → 0 < e → 0 ≤ rho → rho ≤ 1/2500 → 0 < tauMax →
        ∃ tau : ℝ, 0 < tau ∧ tau ≤ tauMax ∧
          tau ≤ ordinaryNu * epsilon^2/10000 ∧
        ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
        let policy := sourceBankRestoredPolicyFromTable S
          (originalLowerSourceTable S m e rho) rho N
        let carrier := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
          (commonPresieve epsilon N) (cutoffH N)
        let physicalRho := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
          (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)
        (∀ n : ℤ, physicalDivisorSum carrier physicalRho n.natAbs ≤
          actualSmallRoughIndicator N (cutoffH N) n) ∧
        (∀ q : ℕ, |physicalRho q| ≤ 1) ∧
        (rawFullStart N (cutoffH N) policy -
          delta * singularSeries N / Real.log (N : ℝ) ≤ physicalDensitySum carrier physicalRho) ∧
        (∀ q : ℕ, physicalRho q ≠ 0 → (q : ℝ) < (N : ℝ)^(299/500 : ℝ)) := by
  obtain ⟨epsilon, he, heSmall, heMax, h⟩ :=
    exists_sourceBank_restored_physical_density_minorant_of_table delta epsilonMax hd hepsilonMax
  exact ⟨epsilon,he,heSmall,heMax,fun m S e rho tauMax _ _ hr hrMax ht =>
    h m S (originalLowerSourceTable S m e rho) rho tauMax hr hrMax ht⟩

theorem originalLowerSource_cap3_le {m : ℕ} (S : CompactStart)
    (e : ℚ) (rho : ℝ) (he : 0 < e) (hrho : 0 ≤ rho)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) m < (e : ℝ)/10)
    (code : Code m) (lo hi x : Fin 5 → ℝ)
    (hbox : inBox (boxOfCode S (prefixCode 3 code)) x)
    (hx : ∀ i : Fin 5, i.val < 3 → lo i ≤ x i ∧ x i ≤ hi i) :
    cap3 S (originalLowerSourceTable S m e rho) rho code ≤ thirdBoxUpper lo hi := by
  let c := prefixCode 3 code
  have hseed : baselineCap rho ≤ thirdBoxUpper lo hi :=
    (show baselineCap rho ≤ 249/448 by unfold baselineCap; linarith).trans (le_max_left _ _)
  have heR : (0:ℝ) < e := by exact_mod_cast he
  have hcap (k : ℕ) (hk : lowerSourceIndex S 3 c e (baselineCap rho) = some k) :
      (lowerSourceCap S c e k : ℝ) ≤ thirdBoxUpper lo hi := by
    by_cases hw : k = 32
    · subst k
      obtain ⟨ha,hphys,_⟩ := lowerSource_selected_W S c e he _ hk
      rw [hphys]
      exact (P2OriginalLowerWCover.W_physical_lt_restoreThirdEnvelope S c e he
        hmesh ha x lo hi hbox (hx 2 (by decide)).1).le
    · have hm := (Finset.mem_filter.mp (lowerSourceIndex_some S 3 c e _ k hk).1).2.1
      unfold lowerSourceEligible at hm
      rw [if_neg hw] at hm
      have hk' : k ∈ ({1,3,5,6,7} : Finset ℕ) := by
        rcases hm.2 with h|h|h
        · exact h.2
        · exact False.elim ((by decide : (3 : Fin 6) ≠ 4) h.1)
        · exact False.elim ((by decide : (3 : Fin 6) ≠ 5) h.1)
      let I := lowerSourceMask k
      have hl : (∑ i ∈ I, ((boxOfCode S c).lo i : ℝ)) ≤ ∑ i ∈ I, x i :=
        Finset.sum_le_sum (fun i _ => (hbox i).1)
      have hh : (∑ i ∈ I,x i) ≤ ∑ i ∈ I, ((boxOfCode S c).hi i : ℝ) :=
        Finset.sum_le_sum (fun i _ => (hbox i).2)
      have hv := third_tent_le_boxUpper lo hi x I (lowerSource_third_mask k hk') hx
      apply le_trans _ hv
      unfold lowerSourceCap
      rw [if_neg hw]
      push_cast
      change min ((1+∑ i ∈ I, ((boxOfCode S c).lo i : ℝ))/2)
        (min ((32-34*(∑ i ∈ I, ((boxOfCode S c).hi i : ℝ)))/39)
          (57/64-3*(∑ i ∈ I, ((boxOfCode S c).hi i : ℝ))/2)) - 2*(e:ℝ) ≤ _
      apply le_min
      · linarith [min_le_left ((1+∑ i ∈ I, ((boxOfCode S c).lo i : ℝ))/2)
          (min ((32-34*(∑ i ∈ I, ((boxOfCode S c).hi i : ℝ)))/39)
          (57/64-3*(∑ i ∈ I, ((boxOfCode S c).hi i : ℝ))/2))]
      · have hp := (min_le_right ((1+∑ i ∈ I, ((boxOfCode S c).lo i : ℝ))/2)
          (min ((32-34*(∑ i ∈ I, ((boxOfCode S c).hi i : ℝ)))/39)
          (57/64-3*(∑ i ∈ I, ((boxOfCode S c).hi i : ℝ))/2))).trans (min_le_right _ _)
        linarith
  unfold cap3 checkedCap checkedChoice
  simp only [show (3 : Fin 6).val = 3 from rfl]
  rw [originalLowerSourceTable_third_row]
  change (match lowerSourceRow S 3 c e (baselineCap rho) with
    | none => CapChoice.inherit 2
    | some (candidate,argument) =>
      if branchGates S 3 (baselineCap rho) candidate c then
        CapChoice.fresh candidate argument else CapChoice.inherit 2).freeze (baselineCap rho) ≤ _
  unfold lowerSourceRow
  cases hidx : lowerSourceIndex S 3 c e (baselineCap rho) with
  | none => simpa [CapChoice.freeze] using hseed
  | some k =>
      have h := hcap k hidx
      simp only [Option.map_some]
      split_ifs
      · exact h
      · exact hseed

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
