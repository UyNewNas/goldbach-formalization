import ImbalancedChen.P5OriginalLowerGainTentApproximation

/-! F089: preserve the manuscript's A/W three-slot rescue on the literal
finite lower-source table. The physical cap stays the buffered cap; the
auxiliary level is not used as a density level. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators
open P2OriginalLowerSelectedCapConstructor (Code prefixCode strictSquareGates)
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2OriginalLowerWholeBoxBranchSelect (ownSlot ownPrefixSlots)
open P2OriginalLowerBoxAuxiliary (auxiliary physical rescueFloor)
open P2OriginalLowerWCover
open P2EnhancedLowerPhysicalNode (Slot selectedWord remainingWord)

private theorem lowerGainBox_width (S : CompactStart) (m : ℕ)
    (code : Code m) (i : Fin 5) :
    ((boxOfCode S code).hi i:ℝ) - ((boxOfCode S code).lo i:ℝ) ≤
      logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m := by
  change (qCellHi S m (code i).1:ℝ) - (qCellLo S m (code i).1:ℝ) ≤ _
  rw [qCellHi_cast,qCellLo_cast]
  cases hc : (code i).1 with
  | none =>
      simp only [cellUpper,cellLower,sub_self]
      exact (logPrimeMeshStep_pos (by exact_mod_cast S.epsilon_lt_start) m).le
  | some j =>
      simp only [cellUpper,cellLower]
      rw [logPrimeMeshPoint_succ]
      linarith

private theorem lowerGainBox_upper_point (S : CompactStart) (m : ℕ)
    (code : Code m) :
    inBox (boxOfCode S code) (fun i => cellUpper S m (code i).1) := by
  obtain ⟨_,hy,_⟩ := (P2OriginalLowerBoxAuxiliary.rescueFloor_isLeast S code).1
  intro i
  have hhi : ((boxOfCode S code).hi i:ℝ) = cellUpper S m (code i).1 :=
    qCellHi_cast S m (code i).1
  dsimp only
  rw [← hhi]
  exact ⟨(hy i).1.trans (hy i).2,le_rfl⟩

/-- The literal W row is admissible on the same causal code, without
assuming that the winning row was already W. -/
theorem lowerSource_W_candidate_mem (S : CompactStart) {m : ℕ}
    (code : Code m) (e : ℚ) (he : 0<e) (parent : ℝ)
    (hmesh : logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < (e:ℝ)/10)
    (hW : auxiliary S code e = physical S code e + e)
    (hbetter : parent < (physical S code e:ℝ))
    (hhist : historicalGate S 3 parent code)
    (hcompact : ∀ i : Fin 5, i.val < 3 → (code i).1 ≠ none) :
    32 ∈ lowerSourceCandidates S 3 code e parent := by
  have hc : lowerSourceCap S code e 32 = physical S code e := by
    simp only [lowerSourceCap]
    exact W_buffered_row_eq_physical S code e he hW _ rfl
  have hg : branchGates S 3 parent (lowerSourceCap S code e 32:ℝ) code := by
    simp only [lowerSourceCap]
    exact W_buffered_row_passes_native_geometry S code e he hmesh hW _ rfl parent hbetter hhist
  have hown : ownPrefixSlots S 3 code ∅ = prefixSlots S 3 code := by
    simp [ownPrefixSlots,ownSlot,prefixSlots,upperSlot]
  have hselected := (whole_box_W_full_selected_prefix_gates S code e he hmesh hW).2
  apply Finset.mem_filter.mpr
  refine ⟨by decide,?_,hg,?_⟩
  · simpa [lowerSourceEligible] using hW
  · rw [if_pos rfl,hown,hc]
    exact ⟨hselected,hcompact⟩

/-- W need not strictly improve the parent: inheritance itself pays the
physical W cap in that case. No winner-identity hypothesis is needed. -/
theorem lowerSource_cap3_ge_W_physical (S : CompactStart) {m : ℕ}
    (code : Code m) (e : ℚ) (he : 0<e) (rho : ℝ)
    (hmesh : logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < (e:ℝ)/10)
    (hW : auxiliary S (prefixCode 3 code) e = physical S (prefixCode 3 code) e + e)
    (hhist : historicalGate S 3 (baselineCap rho) (prefixCode 3 code))
    (hcompact : ∀ i : Fin 5, i.val < 3 → ((prefixCode 3 code) i).1 ≠ none) :
    (physical S (prefixCode 3 code) e:ℝ) ≤
      cap3 S (originalLowerSourceTable S m e rho) rho code := by
  by_cases hb : baselineCap rho < (physical S (prefixCode 3 code) e:ℝ)
  · have hm := lowerSource_W_candidate_mem S (prefixCode 3 code) e he _
      hmesh hW hb hhist hcompact
    have h := lowerSource_cap3_ge_candidate S e rho code 32 hm
    have hc : lowerSourceCap S (prefixCode 3 code) e 32 =
        physical S (prefixCode 3 code) e := by
      simp only [lowerSourceCap]
      exact W_buffered_row_eq_physical S _ e he hW _ rfl
    rw [hc] at h
    exact h
  · exact (le_of_not_gt hb).trans (checkedCap_monotone S _ 3 _ _)

/-- Exact physical rescue approximation on the actual box. The left
slope is 1/2 and the W slope is -3/8, so the shared loss is at most
half a mesh step plus the physical 2e buffer. -/
theorem lowerSource_physical_rescue_enclosure (S : CompactStart) {m : ℕ}
    (code : Code m) (e : ℚ) (x : Fin 5 → ℝ)
    (hx : inBox (boxOfCode S code) x) :
    max ((1+x 0)/2) (153/256-3*x 2/8) -
      logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m/2 - 2*(e:ℝ) ≤
      (physical S code e:ℝ) ∧
      (physical S code e:ℝ) ≤ max ((1+x 0)/2) (153/256-3*x 2/8)-2*(e:ℝ) := by
  let d := logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m
  have hd : 0≤d := (logPrimeMeshStep_pos (by exact_mod_cast S.epsilon_lt_start) m).le
  have h0 := lowerGainBox_width S m code 0
  have h2 := lowerGainBox_width S m code 2
  have hx0 := (hx 0).1
  have hx0' := (hx 0).2
  have hx2 := (hx 2).1
  have hx2' := (hx 2).2
  have hcast : (physical S code e:ℝ) =
      max ((1+((boxOfCode S code).lo 0:ℝ))/2)
        (153/256-3*((boxOfCode S code).hi 2:ℝ)/8)-2*(e:ℝ) := by
    unfold physical rescueFloor
    push_cast
    rfl
  rw [hcast]
  constructor
  · have hA := le_max_left ((1+((boxOfCode S code).lo 0:ℝ))/2)
      (153/256-3*((boxOfCode S code).hi 2:ℝ)/8)
    have hW := le_max_right ((1+((boxOfCode S code).lo 0:ℝ))/2)
      (153/256-3*((boxOfCode S code).hi 2:ℝ)/8)
    rcases le_total ((1+x 0)/2) (153/256-3*x 2/8) with h|h
    · rw [max_eq_right h]
      linarith only [h2,hx2,hd,hW]
    · rw [max_eq_left h]
      linarith only [h0,hx0',hA]
  · apply sub_le_sub_right
    exact max_le_max (by linarith only [hx0]) (by linarith only [hx2'])

/-- The rank-one mask is the original A(t1) branch, throughout either
lower start. Both other planes are above its lower endpoint. -/
theorem lowerSourceCap_one_eq_A (S : CompactStart) {m : ℕ}
    (code : Code m) (e : ℚ) :
    (lowerSourceCap S code e 1:ℝ) = (1+((boxOfCode S code).lo 0:ℝ))/2-2*(e:ℝ) := by
  have hmask : lowerSourceMask 1 = ({0}:Finset (Fin 5)) := by decide
  have hp := lowerGainBox_upper_point S m code
  have hu := (P2OriginalLowerBoxAuxiliary.box_coordinate_bounds S code _ hp 0).2
  have hh : ((boxOfCode S code).hi 0:ℝ) ≤ 19/125 := by
    rw [show ((boxOfCode S code).hi 0:ℝ)=cellUpper S m (code 0).1 from qCellHi_cast S m (code 0).1]
    exact hu
  have hl : ((boxOfCode S code).lo 0:ℝ) ≤ 19/125 := (hp 0).1.trans hu
  unfold lowerSourceCap
  rw [if_neg (by decide : (1:ℕ) ≠ 32)]
  simp only [hmask,Finset.sum_singleton]
  push_cast
  rw [min_eq_left]
  exact le_min (by linarith only [hh,hl]) (by linarith only [hh,hl])

/-- On an actual unmarked third cell the original A candidate survives
the whole-box gates whenever it improves the parent. The original
second cube and the ordering pay every square of mask {1}. -/
theorem lowerSource_A_candidate_mem (S : CompactStart) {m : ℕ}
    (code : Code m) (e : ℚ) (he : 0≤e) (parent : ℝ)
    (hparent : (2*(19/125):ℝ)<parent)
    (hbetter : parent < (lowerSourceCap S code e 1:ℝ))
    (hhist : historicalGate S 3 parent code)
    (horder : cellUpper S m (code 2).1 ≤ cellUpper S m (code 1).1)
    (hmarks : ∀ i : Fin 5,(code i).2=false)
    (hcompact : ∀ i : Fin 5,i.val<3 → (code i).1 ≠ none) :
    1 ∈ lowerSourceCandidates S 3 code e parent := by
  let t : Fin 5 → ℝ := fun i => cellUpper S m (code i).1
  let c : ℝ := lowerSourceCap S code e 1
  have ht := lowerGainBox_upper_point S m code
  have h0 := P2OriginalLowerBoxAuxiliary.box_coordinate_bounds S code t ht 0
  have h1 := P2OriginalLowerBoxAuxiliary.box_coordinate_bounds S code t ht 1
  have h2 := P2OriginalLowerBoxAuxiliary.box_coordinate_bounds S code t ht 2
  have hcube : t 0+3*t 1<parent := by simpa [historicalGate,t] using hhist
  have h21 : t 2≤t 1 := horder
  have hb : parent<c := hbetter
  have hs0 : 2*t 0<c := by linarith
  have hs1 : t 0+2*t 1<c := by linarith
  have hs2 : t 0+t 1+2*t 2<c := by linarith
  have htop : c ≤ topCap := by
    have hc := lowerSourceCap_one_eq_A S code e
    have he' : (0:ℝ)≤e := by exact_mod_cast he
    have hLo := (ht 0).1.trans h0.2
    unfold topCap
    dsimp only [c]
    rw [hc]
    linarith
  have hg : branchGates S 3 parent c code := by
    refine ⟨hb,htop,hhist,?_,?_⟩
    · change strictSquareGates c 0 [t 0,t 1,t 2]
      simp only [strictSquareGates,zero_add,and_true]
      exact ⟨hs0,hs1,hs2⟩
    · simp [prefixSlots,upperSlot,hmarks,selectedWord,remainingWord,strictSquareGates]
      exact ⟨hs0,hs1,hs2⟩
  have hmask : lowerSourceMask 1 = ({0}:Finset (Fin 5)) := by decide
  apply Finset.mem_filter.mpr
  refine ⟨by decide,?_,hg,?_⟩
  · simp [lowerSourceEligible]
  · refine ⟨?_,hcompact⟩
    rw [if_neg (by decide : (1:ℕ) ≠ 32),hmask]
    simp [ownPrefixSlots,ownSlot,hmarks,selectedWord,remainingWord,strictSquareGates]
    exact ⟨hs1,hs2⟩

/-- If the native source uses its A-cover alternative, the same actual
table still realizes the physical rescue level up to 3e/2. The lower
start and the real third history are unchanged. -/
theorem lowerSource_cap3_ge_rescue_A_side (S : CompactStart) {m : ℕ}
    (code : Code m) (e : ℚ) (he : 0<e) (rho : ℝ) (hrho : rho ≤ 1/2500)
    (hA : physical S (prefixCode 3 code) e + e/2 ≤
      (1+(boxOfCode S (prefixCode 3 code)).lo 0)/2)
    (hhist : historicalGate S 3 (baselineCap rho) (prefixCode 3 code))
    (horder : cellUpper S m ((prefixCode 3 code) 2).1 ≤
      cellUpper S m ((prefixCode 3 code) 1).1)
    (hmarks : ∀ i : Fin 5,((prefixCode 3 code) i).2=false)
    (hcompact : ∀ i : Fin 5,i.val<3 → ((prefixCode 3 code) i).1 ≠ none) :
    (physical S (prefixCode 3 code) e:ℝ)-3*(e:ℝ)/2 ≤
      cap3 S (originalLowerSourceTable S m e rho) rho code := by
  let c := prefixCode 3 code
  have he' : (0:ℝ)<e := by exact_mod_cast he
  have hA' : (physical S c e:ℝ)+(e:ℝ)/2 ≤ (1+((boxOfCode S c).lo 0:ℝ))/2 := by
    exact_mod_cast hA
  have hclose : (physical S c e:ℝ)-3*(e:ℝ)/2 ≤ (lowerSourceCap S c e 1:ℝ) := by
    rw [lowerSourceCap_one_eq_A]
    linarith
  by_cases hb : baselineCap rho < (lowerSourceCap S c e 1:ℝ)
  · have hm := lowerSource_A_candidate_mem S c e he.le (baselineCap rho)
      (by unfold baselineCap; linarith) hb hhist horder hmarks hcompact
    exact hclose.trans (lowerSource_cap3_ge_candidate S e rho code 1 hm)
  · exact hclose.trans ((le_of_not_gt hb).trans (checkedCap_monotone S _ 3 _ _))

/-- Both alternatives of the exact manuscript auxiliary decision pay the
same third physical rescue (up to the explicit A-side loss). -/
theorem lowerSource_cap3_ge_rescue (S : CompactStart) {m : ℕ}
    (code : Code m) (e : ℚ) (he : 0<e) (rho : ℝ) (hrho : rho ≤ 1/2500)
    (hmesh : logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < (e:ℝ)/10)
    (hhist : historicalGate S 3 (baselineCap rho) (prefixCode 3 code))
    (horder : cellUpper S m ((prefixCode 3 code) 2).1 ≤
      cellUpper S m ((prefixCode 3 code) 1).1)
    (hmarks : ∀ i : Fin 5,((prefixCode 3 code) i).2=false)
    (hcompact : ∀ i : Fin 5,i.val<3 → ((prefixCode 3 code) i).1 ≠ none) :
    (physical S (prefixCode 3 code) e:ℝ)-3*(e:ℝ)/2 ≤
      cap3 S (originalLowerSourceTable S m e rho) rho code := by
  by_cases hA : physical S (prefixCode 3 code) e + e/2 ≤
      (1+(boxOfCode S (prefixCode 3 code)).lo 0)/2
  · exact lowerSource_cap3_ge_rescue_A_side S code e he rho hrho hA hhist horder hmarks hcompact
  · have hw : auxiliary S (prefixCode 3 code) e = physical S (prefixCode 3 code) e + e := by
      simp only [auxiliary,if_neg hA]
    have he' : (0:ℝ)<e := by exact_mod_cast he
    have h := lowerSource_cap3_ge_W_physical S code e he rho hmesh hw hhist hcompact
    linarith


/-- The actual integral cell contains exactly the physical slot indices;
unused slots have the original top padding and all marks are unselected. -/
theorem lowerGainCellCode_literal (S : CompactStart) (m r : ℕ)
    (j : Fin r → Fin (m+1)) (i : Fin 5) :
    lowerGainCellCode S m r j i =
      if hi : i.val < r then (some (j ⟨i.val,hi⟩),false) else (none,false) := by
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  have hab : a < b := by dsimp [a,b]; exact_mod_cast S.epsilon_lt_start
  by_cases hi : i.val < r
  · let k : Fin r := ⟨i.val,hi⟩
    have hb := logPrimeMeshLoHi_bounds hab m j k
    have he : P2PhysicalIncomingPrefixCells.exponentCode a b m (logPrimeMeshLo a b m j k) =
        some (j k) := by
      apply P2PhysicalIncomingPrefixCells.exponentCode_eq_of_cell hab
      · exact ⟨hb.1,hb.2.1.le.trans hb.2.2⟩
      · exact ⟨le_rfl,hb.2.1⟩
    simp [lowerGainCellCode,P2OriginalLowerCompactTraceBinding.codeAt,
      P2PhysicalIncomingPrefixCells.incomingCode,P2PhysicalIncomingPrefixCells.physicalCode,
      P2LowerCapPlanIntegerRetention.marked,hi,k,a,b] at he ⊢
    exact he
  · simp [lowerGainCellCode,P2OriginalLowerCompactTraceBinding.codeAt,
      P2PhysicalIncomingPrefixCells.incomingCode,P2PhysicalIncomingPrefixCells.physicalCode,
      P2LowerCapPlanIntegerRetention.marked,hi,P2PhysicalIncomingPrefixCells.exponentCode]

theorem lowerGainCellCode_prefix_self (S : CompactStart) (m r : ℕ)
    (j : Fin r → Fin (m+1)) :
    prefixCode r (lowerGainCellCode S m r j) = lowerGainCellCode S m r j :=
  lowerGainCodeAt_prefix_idem S m r _

/-- Pointwise third rescue lower estimate on the very cells whose
integrals were identified in F089. A strict old-cube margin of four mesh
widths pays the whole-box history. No winning-row assumption. -/
theorem lowerGainThreeNew_ge_rescue (S : CompactStart) (m : ℕ)
    (e : ℚ) (he : 0<e) (rho : ℝ) (hrho : rho ≤ 1/2500)
    (j : Fin 3 → Fin (m+1)) (t : Fin 3 → ℝ)
    (ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j)
    (horder : StrictAnti t)
    (hmesh : logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < (e:ℝ)/10)
    (hmargin : t 0+3*t 1+
      4*logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < baselineCap rho) :
    max ((1+t 0)/2) (153/256-3*t 2/8) -
      logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m/2 - 7*(e:ℝ)/2 ≤
        lowerGainThreeNew S m e rho j := by
  let a : ℝ := S.epsilon
  let b : ℝ := startCutoff S.start
  let d := logPrimeMeshStep a b m
  let c := lowerGainCellCode S m 3 j
  let x : Fin 5 → ℝ := fun i => if hi : i.val<3 then t ⟨i.val,hi⟩ else b
  have hab : a<b := by dsimp [a,b]; exact_mod_cast S.epsilon_lt_start
  have hc : prefixCode 3 c = c := lowerGainCellCode_prefix_self S m 3 j
  have hslot (i : Fin 5) (hi : i.val<3) :
      c i = (some (j ⟨i.val,hi⟩),false) := by
    simp only [c,lowerGainCellCode_literal,dif_pos hi]
  have hpad (i : Fin 5) (hi : ¬ i.val<3) :
      c i = (none,false) := by
    simp only [c,lowerGainCellCode_literal,dif_neg hi]
  have hx : inBox (boxOfCode S c) x := by
    apply inBox_of_exponentCodes
    intro i
    by_cases hi : i.val<3
    · rw [hslot i hi]
      change x i ∈ Set.Ico (logPrimeMeshLo a b m j ⟨i.val,hi⟩)
        (logPrimeMeshHi a b m j ⟨i.val,hi⟩)
      change logPrimeMeshLo a b m j ⟨i.val,hi⟩ ≤ x i ∧
        x i < logPrimeMeshHi a b m j ⟨i.val,hi⟩
      simpa only [x,dif_pos hi,a,b] using (mem_logPrimeMeshCell.mp ht) ⟨i.val,hi⟩
    · rw [hpad i hi]
      change x i = b
      simp only [x,dif_neg hi]
  have hmarks : ∀ i : Fin 5,(c i).2=false := by
    intro i
    by_cases hi : i.val<3
    · rw [hslot i hi]
    · rw [hpad i hi]
  have hcompact : ∀ i : Fin 5,i.val<3 → (c i).1 ≠ none := by
    intro i hi
    rw [hslot i hi]
    exact Option.some_ne_none _
  have hhi0 : cellUpper S m (c 0).1 = logPrimeMeshHi a b m j 0 := by
    rw [hslot 0 (by decide)]
    rfl
  have hhi1 : cellUpper S m (c 1).1 = logPrimeMeshHi a b m j 1 := by
    rw [hslot 1 (by decide)]
    rfl
  have hhi2 : cellUpper S m (c 2).1 = logPrimeMeshHi a b m j 2 := by
    rw [hslot 2 (by decide)]
    rfl
  have ht0 := (mem_logPrimeMeshCell.mp ht) 0
  have ht1 := (mem_logPrimeMeshCell.mp ht) 1
  have ht2 := (mem_logPrimeMeshCell.mp ht) 2
  have hcellOrder : cellUpper S m (c 2).1 ≤ cellUpper S m (c 1).1 := by
    rw [hhi1,hhi2]
    have hj : (j 2).val ≤ (j 1).val := by
      by_contra! hbad
      have hsep : logPrimeMeshHi a b m j 1 ≤ logPrimeMeshLo a b m j 2 :=
        logPrimeMeshPoint_mono hab.le m (by omega)
      linarith only [ht1.2,ht2.1,hsep,horder (by decide : (1:Fin 3)<2)]
    exact logPrimeMeshPoint_mono hab.le m (by omega)
  have hhist : historicalGate S 3 (baselineCap rho) c := by
    change cellUpper S m (c 0).1+3*cellUpper S m (c 1).1<baselineCap rho
    rw [hhi0,hhi1,logPrimeMeshHi_eq_lo_add_step,logPrimeMeshHi_eq_lo_add_step]
    change t 0+3*t 1+4*d<baselineCap rho at hmargin
    change logPrimeMeshLo a b m j 0 + d +
      3*(logPrimeMeshLo a b m j 1+d)<baselineCap rho
    linarith only [ht0.1,ht1.1,hmargin]
  have hrescue := lowerSource_cap3_ge_rescue S c e he rho hrho hmesh
    (by rw [hc]; exact hhist) (by rw [hc]; exact hcellOrder)
    (by rw [hc]; exact hmarks) (by rw [hc]; exact hcompact)
  rw [hc] at hrescue
  have hfloor := (lowerSource_physical_rescue_enclosure S c e x hx).1
  change max ((1+x 0)/2) (153/256-3*x 2/8)-d/2-2*(e:ℝ) ≤
    (physical S c e:ℝ) at hfloor
  have hx0 : x 0 = t 0 := rfl
  have hx2 : x 2 = t 2 := rfl
  rw [hx0,hx2] at hfloor
  change max ((1+t 0)/2) (153/256-3*t 2/8)-d/2-7*(e:ℝ)/2 ≤
    cap3 S (originalLowerSourceTable S m e rho) rho c
  linarith only [hfloor,hrescue]


/-- Use the verified A/W rescue bound in the actual third ordinary gain
kernel. The ordinary parent is retained even if the buffered rescue
does not improve it. This is a same-cell comparison, not a comparison
between two unrelated fourth or fifth histories. -/
theorem lowerGainThree_integrand_ge_buffered_rescue (S : CompactStart) (m : ℕ)
    (e : ℚ) (he : 0<e) (rho : ℝ) (hrho : rho ≤ 1/2500)
    (j : Fin 3 → Fin (m+1)) (t : Fin 3 → ℝ)
    (ht : t ∈ lowerGainThreeRegion S m e rho j)
    (hmesh : logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < (e:ℝ)/10)
    (hmargin : t 0+3*t 1+
      4*logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < baselineCap rho) :
    let R := max (baselineCap rho)
      (max ((1+t 0)/2) (153/256-3*t 2/8) -
        logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m/2 - 7*(e:ℝ)/2)
    (lowerGainPlusProfile (baselineCap rho) t-lowerGainPlusProfile R t) *
        ∏ i,1/t i ≤
      (lowerGainPlusProfile (baselineCap rho) t-
        lowerGainPlusProfile (lowerGainThreeNew S m e rho j) t) * ∏ i,1/t i := by
  let R := max (baselineCap rho)
    (max ((1+t 0)/2) (153/256-3*t 2/8) -
      logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m/2 - 7*(e:ℝ)/2)
  have hg := (mem_lowerGainThreeRegion (baselineCap rho) t).mp ht.2
  have hcap : R ≤ lowerGainThreeNew S m e rho j := max_le
    (lowerGainThreeOld_le_new S m e rho j)
    (lowerGainThreeNew_ge_rescue S m e he rho hrho j t ht.1 hg.1 hmesh hmargin)
  have hlegal := lowerGainThree_region_legal S m e rho j _
    (show baselineCap rho ≤ R from le_max_left _ _) t ht
  have hp (i : Fin 3) : 0<t i := by
    have ha : (0:ℝ)<S.epsilon := by exact_mod_cast S.epsilon_pos
    have hab : (S.epsilon:ℝ)<(startCutoff S.start:ℝ) := by exact_mod_cast S.epsilon_lt_start
    exact ha.trans_le (mem_logPrimeBox.mp
      (logPrimeMeshCell_subset_box hab m j ht.1) i).1
  have hprofile := lowerGainPlusProfile_antitone t (hp (Fin.last 2)) hcap hlegal
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hprofile _)
    (Finset.prod_nonneg (fun i _ => one_div_nonneg.mpr (hp i).le))

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

