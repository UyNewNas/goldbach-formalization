import ImbalancedChen.P5OriginalLowerGainIdealThird

/-! F089: the original all-mask fourth and fifth cap extensions, used
on their admitted historical domains. Every fresh endpoint retains
its strict full and selected support tests. The finite table remains
the same causal table, with its actual frozen parent at every rank.
This file proves geometric approximation, not a numerical integral. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators
open P2OriginalLowerSelectedCapConstructor (Code BranchTable prefixCode strictSquareGates)
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2OriginalLowerWholeBoxBranchSelect (ownPrefixSlots ownSlot)
open P2EnhancedLowerPhysicalNode (Slot selectedWord remainingWord)
open P2PhysicalIncomingPrefixCells (CapChoice)

/-- Point support of the actual ordinary, unmarked lower history.
The auxiliary code carries no mesh data or selected marks. -/
def lowerGainIdealSupport (rank : Fin 6) (x : Fin 5 → ℝ)
    (I : Finset (Fin 5)) (V : ℝ) : Prop :=
  lowerSourcePointSupport rank (fun _ => (none,false) : Code 0) x I V

/-- All original fourth/fifth masks, retaining exactly their strict
point support. Equality with a support gate is not an available action. -/
def lowerGainIdealMasks (rank : Fin 6) (x : Fin 5 → ℝ) : Finset ℕ :=
  (Finset.range 32).filter fun k =>
    ((rank=4 ∧ (3:Fin 5)∈lowerSourceMask k ∧
        ∀ i∈lowerSourceMask k, i.val<4) ∨
      (rank=5 ∧ (4:Fin 5)∈lowerSourceMask k)) ∧
    lowerGainIdealSupport rank x (lowerSourceMask k) (lowerSourceTentAt k x)

private def lowerGainIdealStep (rank : Fin 6) (x : Fin 5 → ℝ) (parent : ℝ) : ℝ :=
  (insert parent ((lowerGainIdealMasks rank x).image (fun k => lowerSourceTentAt k x))).sup'
    ⟨parent,Finset.mem_insert_self _ _⟩ id

/-- The full original fourth cap, extended outside its admitted domain
only to make the cap function total. Its parent is the same third cap. -/
def lowerGainIdealFourth (S : CompactStart) (t : Fin 4 → ℝ) : ℝ :=
  lowerGainIdealStep 4 (lowerGainPoint S t)
    (lowerGainIdealThird S (historicalPrefixProject (by decide : 3≤4) t))

/-- The full original fifth cap, including descendants of an inherited
fourth cap. No separate fourth numerical estimator is substituted. -/
def lowerGainIdealFifth (S : CompactStart) (t : Fin 5 → ℝ) : ℝ :=
  lowerGainIdealStep 5 (lowerGainPoint S t)
    (lowerGainIdealFourth S (historicalPrefixProject (by decide : 4≤5) t))

private theorem idealStep_parent_le (rank : Fin 6) (x : Fin 5 → ℝ) (P : ℝ) :
    P ≤ lowerGainIdealStep rank x P :=
  Finset.le_sup' id (Finset.mem_insert_self _ _)

private theorem idealStep_tent_le (rank : Fin 6) (x : Fin 5 → ℝ) (P : ℝ)
    (k : ℕ) (hk : k∈lowerGainIdealMasks rank x) :
    lowerSourceTentAt k x ≤ lowerGainIdealStep rank x P := by
  have hm : lowerSourceTentAt k x ∈
      insert P ((lowerGainIdealMasks rank x).image (fun k => lowerSourceTentAt k x)) :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k,hk,rfl⟩)
  exact Finset.le_sup' id hm

private theorem square_cap_mono {a b T : ℝ} (h : a≤b)
    (xs : List ℝ) (hg : strictSquareGates a T xs) : strictSquareGates b T xs := by
  induction xs generalizing T with
  | nil => trivial
  | cons x xs ih => exact ⟨hg.1.trans_le h,ih hg.2⟩

private theorem idealSupport_mono {rank : Fin 6} {x : Fin 5 → ℝ}
    {I : Finset (Fin 5)} {a b : ℝ} (h : a≤b)
    (hg : lowerGainIdealSupport rank x I a) : lowerGainIdealSupport rank x I b :=
  ⟨square_cap_mono h _ hg.1,square_cap_mono h _ hg.2.1,square_cap_mono h _ hg.2.2⟩

private theorem square_downward {xs ys : List ℝ}
    (h : List.Forall₂ (fun x y => x≤y) xs ys) {T U cap : ℝ} (hT : T≤U)
    (hg : strictSquareGates cap U ys) : strictSquareGates cap T xs := by
  induction h generalizing T U with
  | nil => trivial
  | @cons x y xs ys hxy hrest ih =>
    exact ⟨by linarith only [hg.1,hT,hxy],ih (by linarith only [hT,hxy]) hg.2⟩

private theorem word_sum_le {xs ys : List ℝ}
    (h : List.Forall₂ (fun x y => x≤y) xs ys) : xs.sum≤ys.sum := by
  induction h with
  | nil => exact le_rfl
  | cons hxy _ ih => simpa only [List.sum_cons] using add_le_add hxy ih

private def slotLe (x y : Slot) : Prop := x.selected=y.selected ∧ x.exponent≤y.exponent

private theorem slot_words_le {xs ys : List Slot} (h : List.Forall₂ slotLe xs ys) :
    List.Forall₂ (fun x y => x≤y) (selectedWord xs) (selectedWord ys) ∧
    List.Forall₂ (fun x y => x≤y) (remainingWord xs) (remainingWord ys) := by
  induction h with
  | nil => exact ⟨List.Forall₂.nil,List.Forall₂.nil⟩
  | @cons x y xs ys hxy _ ih =>
    have hm := hxy.1
    cases hx : x.selected <;> simp only [hx] at hm
    · simp only [selectedWord,remainingWord,hx,←hm,Bool.false_eq_true,if_false]
      exact ⟨ih.1,List.Forall₂.cons hxy.2 ih.2⟩
    · simp only [selectedWord,remainingWord,hx,←hm]
      exact ⟨List.Forall₂.cons hxy.2 ih.1,ih.2⟩

private theorem slot_full_le {xs ys : List Slot} (h : List.Forall₂ slotLe xs ys) :
    List.Forall₂ (fun x y => x≤y) (xs.map Slot.exponent) (ys.map Slot.exponent) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hxy _ ih => exact List.Forall₂.cons hxy.2 ih

private theorem pointSlots_le (S : CompactStart) {m : ℕ}
    (rank : Fin 6) (hr : rank=4 ∨ rank=5) (code : Code m)
    (hmarks : ∀ i,(code i).2=false) (x : Fin 5 → ℝ)
    (hx : inBox (boxOfCode S code) x) (I : Finset (Fin 5)) :
    List.Forall₂ slotLe
      (lowerSourcePointSlots rank (fun _ => (none,false) : Code 0) x I)
      (ownPrefixSlots S rank code I) := by
  have h (i : Fin 5) : slotLe
      (lowerSourcePointSlot (fun _ => (none,false) : Code 0) x I i)
      (ownSlot S code I i) := by
    refine ⟨by simp [lowerSourcePointSlot,ownSlot,hmarks],?_⟩
    have hu := (hx i).2
    change x i ≤ (qCellHi S m (code i).1:ℝ) at hu
    simpa only [lowerSourcePointSlot,ownSlot,qCellHi_cast] using hu
  rcases hr with rfl|rfl
  · exact List.Forall₂.cons (h 0) (List.Forall₂.cons (h 1)
      (List.Forall₂.cons (h 2) (List.Forall₂.cons (h 3) List.Forall₂.nil)))
  · exact List.Forall₂.cons (h 0) (List.Forall₂.cons (h 1)
      (List.Forall₂.cons (h 2) (List.Forall₂.cons (h 3)
        (List.Forall₂.cons (h 4) List.Forall₂.nil))))

private theorem idealSupport_cell (S : CompactStart) (m r : ℕ)
    (j : Fin r → Fin (m+1)) (rank : Fin 6) (x : Fin 5 → ℝ)
    (I : Finset (Fin 5)) (V : ℝ) :
    lowerSourcePointSupport rank (lowerGainCellCode S m r j) x I V =
      lowerGainIdealSupport rank x I V := by
  have hs (J : Finset (Fin 5)) :
      lowerSourcePointSlots rank (lowerGainCellCode S m r j) x J =
        lowerSourcePointSlots rank (fun _ => (none,false) : Code 0) x J := by
    have hh : lowerSourcePointSlot (lowerGainCellCode S m r j) x J =
        lowerSourcePointSlot (fun _ => (none,false) : Code 0) x J := by
      funext i
      simp only [lowerSourcePointSlot,lowerGainCellCode_all_unmarked]
    simp only [lowerSourcePointSlots,hh]
  unfold lowerGainIdealSupport lowerSourcePointSupport
  rw [hs,hs]

/-- An accepted original finite tent branch has all its point supports
at the ideal endpoint. This is the reverse direction of stability. -/
theorem lowerSource_candidate_idealSupport (S : CompactStart) {m : ℕ}
    (rank : Fin 6) (hr : rank=4 ∨ rank=5) (code : Code m)
    (hmarks : ∀ i,(code i).2=false) (e : ℚ) (he : 0≤e) (parent : ℝ)
    (k : ℕ) (hk : k∈lowerSourceCandidates S rank code e parent)
    (x : Fin 5 → ℝ) (hx : inBox (boxOfCode S code) x) :
    k∈lowerGainIdealMasks rank x ∧ (lowerSourceCap S code e k:ℝ)≤lowerSourceTentAt k x := by
  obtain ⟨hkr,helig,hbranch,hown,hcompact⟩ := Finset.mem_filter.mp hk
  have hk32 : k≠32 := by
    intro h
    subst k
    rcases hr with rfl|rfl <;> simp [lowerSourceEligible] at helig
  have helig' : k<32 ∧ ((rank=4 ∧ (3:Fin 5)∈lowerSourceMask k ∧
      ∀ i∈lowerSourceMask k,i.val<4) ∨ (rank=5 ∧ (4:Fin 5)∈lowerSourceMask k)) := by
    rcases hr with rfl|rfl <;> simpa [lowerSourceEligible,hk32] using helig
  have hb := (lowerSourceCap_tent_enclosure S m code e k hk32 x hx).2
  have heR : (0:ℝ)≤e := by exact_mod_cast he
  have hcap : (lowerSourceCap S code e k:ℝ)≤lowerSourceTentAt k x := by linarith only [hb,heR]
  have hp := pointSlots_le S rank hr code hmarks x hx ∅
  have hm := pointSlots_le S rank hr code hmarks x hx (lowerSourceMask k)
  have hempty : ownPrefixSlots S rank code ∅ = prefixSlots S rank code := by
    rcases hr with rfl|rfl <;> simp [ownPrefixSlots,ownSlot,prefixSlots,upperSlot]
  rw [hempty] at hp
  have hw := slot_words_le hp
  have hwm := slot_words_le hm
  have hs : lowerGainIdealSupport rank x (lowerSourceMask k)
      (lowerSourceCap S code e k:ℝ) := by
    refine ⟨square_downward (slot_full_le hp) le_rfl hbranch.2.2.2.1,
      square_downward hw.2 (word_sum_le hw.1) hbranch.2.2.2.2,?_⟩
    rw [if_neg hk32] at hown
    exact square_downward hwm.2 (word_sum_le hwm.1) hown
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr helig'.1,helig'.2,
    idealSupport_mono hcap hs⟩,hcap⟩

private theorem checkedCap_alternative (S : CompactStart) {m : ℕ}
    (table : BranchTable m) (rank : Fin 6) (parent : ℝ) (code : Code m)
    (e : ℚ) (hrow : table.row rank (prefixCode rank.val code) =
      lowerSourceRow S rank (prefixCode rank.val code) e parent) :
    checkedCap S table rank parent code = parent ∨
      ∃ k∈lowerSourceCandidates S rank (prefixCode rank.val code) e parent,
        checkedCap S table rank parent code =
          (lowerSourceCap S (prefixCode rank.val code) e k:ℝ) := by
  unfold checkedCap checkedChoice
  rw [hrow]
  unfold lowerSourceRow
  cases hi : lowerSourceIndex S rank (prefixCode rank.val code) e parent with
  | none => exact Or.inl rfl
  | some k =>
    have hm := (lowerSourceIndex_some S rank _ e parent k hi).1
    have hg := (Finset.mem_filter.mp hm).2.2.1
    exact Or.inr ⟨k,hm,by simp only [Option.map_some,if_pos hg,CapChoice.freeze]⟩

private theorem successor_cap_le (S : CompactStart) {m : ℕ}
    (table : BranchTable m) (rank : Fin 6) (hr : rank=4 ∨ rank=5)
    (parent P : ℝ) (hp : parent≤P) (code : Code m)
    (hc : prefixCode rank.val code=code) (hmarks : ∀ i,(code i).2=false)
    (e : ℚ) (he : 0≤e)
    (hrow : table.row rank (prefixCode rank.val code) =
      lowerSourceRow S rank (prefixCode rank.val code) e parent)
    (x : Fin 5 → ℝ) (hx : inBox (boxOfCode S code) x) :
    checkedCap S table rank parent code ≤ lowerGainIdealStep rank x P := by
  rcases checkedCap_alternative S table rank parent code e hrow with h|⟨k,hk,h⟩
  · exact h.le.trans (hp.trans (idealStep_parent_le rank x P))
  · rw [hc] at hk h
    obtain ⟨hm,hcap⟩ := lowerSource_candidate_idealSupport S rank hr code hmarks e he parent k hk x hx
    rw [h]
    exact hcap.trans (idealStep_tent_le rank x P k hm)

private theorem square_has_buffer (cap T : ℝ) (xs : List ℝ)
    (hg : strictSquareGates cap T xs) :
    ∃ d : ℝ, 0<d ∧ strictSquareGates (cap-d) T xs := by
  induction xs generalizing T with
  | nil => exact ⟨1,by norm_num,trivial⟩
  | cons x xs ih =>
    obtain ⟨d,hd,hrest⟩ := ih (T+x) hg.2
    let q := min ((cap-(T+2*x))/2) d
    have hq : 0<q := lt_min (by linarith only [hg.1]) hd
    refine ⟨q,hq,?_,?_⟩
    · have h := min_le_left ((cap-(T+2*x))/2) d
      change q≤(cap-(T+2*x))/2 at h
      linarith only [h,hg.1]
    · exact square_cap_mono (by dsimp only [q]; linarith only [min_le_right ((cap-(T+2*x))/2) d]) _ hrest

private theorem idealSupport_has_buffer (rank : Fin 6) (x : Fin 5 → ℝ)
    (I : Finset (Fin 5)) (V : ℝ) (hg : lowerGainIdealSupport rank x I V) :
    ∃ d : ℝ, 0<d ∧ lowerGainIdealSupport rank x I (V-d) := by
  obtain ⟨d₁,h₁,g₁⟩ := square_has_buffer V _ _ hg.1
  obtain ⟨d₂,h₂,g₂⟩ := square_has_buffer V _ _ hg.2.1
  obtain ⟨d₃,h₃,g₃⟩ := square_has_buffer V _ _ hg.2.2
  let d := min d₁ (min d₂ d₃)
  have hd₁ : d≤d₁ := min_le_left _ _
  have hd₂ : d≤d₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : d≤d₃ := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨d,lt_min h₁ (lt_min h₂ h₃),
    square_cap_mono (by linarith only [hd₁]) _ g₁,
    square_cap_mono (by linarith only [hd₂]) _ g₂,
    square_cap_mono (by linarith only [hd₃]) _ g₃⟩

/-- The literal finite maximum either inherits exactly, or has a
maximizing original mask with a proved positive support margin.
No affine-tie or inheritance region is deleted. -/
private theorem idealStep_stable_winner (rank : Fin 6) (x : Fin 5 → ℝ) (P : ℝ) :
    ∃ d : ℝ, 0<d ∧ (lowerGainIdealStep rank x P=P ∨
      ∃ k∈lowerGainIdealMasks rank x,
        lowerGainIdealStep rank x P=lowerSourceTentAt k x ∧
        lowerGainIdealSupport rank x (lowerSourceMask k) (lowerSourceTentAt k x-d)) := by
  let J := insert P ((lowerGainIdealMasks rank x).image (fun k => lowerSourceTentAt k x))
  obtain ⟨v,hv,heq⟩ := Finset.exists_mem_eq_sup' (show J.Nonempty from ⟨P,Finset.mem_insert_self _ _⟩) id
  have hcap : lowerGainIdealStep rank x P=v := heq
  rcases Finset.mem_insert.mp hv with h|h
  · exact ⟨1,by norm_num,Or.inl (hcap.trans h)⟩
  · obtain ⟨k,hk,hkv⟩ := Finset.mem_image.mp h
    have hg := (Finset.mem_filter.mp hk).2.2
    obtain ⟨d,hd,hmargin⟩ := idealSupport_has_buffer rank x _ _ hg
    exact ⟨d,hd,Or.inr ⟨k,hk,hcap.trans hkv.symm,hmargin⟩⟩

private theorem idealMask_eligible (S : CompactStart) {m : ℕ}
    (rank : Fin 6) (x : Fin 5 → ℝ) (code : Code m) (e : ℚ)
    (k : ℕ) (hk : k∈lowerGainIdealMasks rank x) :
    k<32 ∧ lowerSourceEligible S rank code e k := by
  obtain ⟨hkr,helig,_⟩ := Finset.mem_filter.mp hk
  have hk32 : k<32 := Finset.mem_range.mp hkr
  refine ⟨hk32,?_⟩
  simp only [lowerSourceEligible,if_neg (show k≠32 by omega)]
  exact ⟨hk32,Or.inr helig⟩

private theorem mask_card_le_five (k : ℕ) : ((lowerSourceMask k).card:ℝ)≤5 := by
  have h : (lowerSourceMask k).card≤5 := (lowerSourceMask k).card_le_univ
  exact_mod_cast h

/-- The full fourth cap is above the actual cap of the same table.
The ideal expression is only a cap extension; this asserts no new
admission outside the original historical domain. -/
theorem lowerGainFourNew_le_ideal (S : CompactStart) (m : ℕ)
    (e : ℚ) (he : 0<e) (rho : ℝ) (hrho : 0≤rho)
    (j : Fin 4 → Fin (m+1)) (t : Fin 4 → ℝ)
    (ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j)
    (hmesh : logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < (e:ℝ)/10) :
    lowerGainFourNew S m e rho j ≤ lowerGainIdealFourth S t := by
  let code := lowerGainCellCode S m 4 j
  let T := originalLowerSourceTable S m e rho
  have hpref := lowerGainCellCode_prefix_project S m 3 4 (by decide) j
  have hid := lowerGainCellCode_prefix_self S m 3 (historicalPrefixProject (by decide : 3≤4) j)
  have hpar : cap3 S T rho code = lowerGainFourOld S m e rho j :=
    lowerGainCap3_prefix_congr S T rho code _ (hpref.trans hid.symm)
  have hp := lowerGainThreeNew_le_ideal S m e he rho hrho
    (historicalPrefixProject (by decide : 3≤4) j)
    (historicalPrefixProject (by decide : 3≤4) t)
    (mem_logPrimeMeshCell_historicalPrefixProject (by decide : 3≤4) ht) hmesh
  have hp' : cap3 S T rho code ≤ lowerGainIdealThird S
      (historicalPrefixProject (by decide : 3≤4) t) := by
    rw [hpar]
    exact hp
  exact successor_cap_le S T 4 (by decide) _ _ hp' code
    (lowerGainCellCode_prefix_self S m 4 j)
    (lowerGainCellCode_all_unmarked S m 4 j) e he.le
    (originalLowerSourceTable_fourth_row S e rho code)
    (lowerGainPoint S t) (lowerGainCellCode_point_inBox S m 4 j t ht)

/-- The fifth comparison uses the ideal fourth cap just defined,
and the actual frozen fourth cap of the same original table. -/
theorem lowerGainFiveNew_le_ideal (S : CompactStart) (m : ℕ)
    (e : ℚ) (he : 0<e) (rho : ℝ) (hrho : 0≤rho)
    (j : Fin 5 → Fin (m+1)) (t : Fin 5 → ℝ)
    (ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j)
    (hmesh : logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < (e:ℝ)/10) :
    lowerGainFiveNew S m e rho j ≤ lowerGainIdealFifth S t := by
  let code := lowerGainCellCode S m 5 j
  let T := originalLowerSourceTable S m e rho
  have hpref := lowerGainCellCode_prefix_project S m 4 5 (by decide) j
  have hid := lowerGainCellCode_prefix_self S m 4 (historicalPrefixProject (by decide : 4≤5) j)
  have hpar : cap4 S T rho code = lowerGainFiveOld S m e rho j :=
    lowerGainCap4_prefix_congr S T rho code _ (hpref.trans hid.symm)
  have hp := lowerGainFourNew_le_ideal S m e he rho hrho
    (historicalPrefixProject (by decide : 4≤5) j)
    (historicalPrefixProject (by decide : 4≤5) t)
    (mem_logPrimeMeshCell_historicalPrefixProject (by decide : 4≤5) ht) hmesh
  have hp' : cap4 S T rho code ≤ lowerGainIdealFourth S
      (historicalPrefixProject (by decide : 4≤5) t) := by
    rw [hpar]
    exact hp
  exact successor_cap_le S T 5 (by decide) _ _ hp' code
    (lowerGainCellCode_prefix_self S m 5 j)
    (lowerGainCellCode_all_unmarked S m 5 j) e he.le
    (originalLowerSourceTable_fifth_row S e rho code)
    (lowerGainPoint S t) (lowerGainCellCode_point_inBox S m 5 j t ht)

/-- Every fixed fourth point has a positive, proved support tolerance.
Below it the same error as at rank three bounds the full fourth cap.
The fourth cube is paid by the ideal margin plus that error, and is
then checked at the actual finite parent before a branch is used. -/
theorem lowerGainFour_ideal_enclosure (S : CompactStart) (t : Fin 4 → ℝ) :
    ∃ delta : ℝ, 0<delta ∧
    ∀ (m : ℕ) (e : ℚ), 0<e → ∀ (rho : ℝ), 0≤rho → rho≤1/2500 →
    ∀ (j : Fin 4 → Fin (m+1)),
    t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j →
    StrictAnti t →
    logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < (e:ℝ)/10 →
    let d := logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m
    let E := rho+7*(e:ℝ)/2+21/2*d
    2*(e:ℝ)+27/2*d≤delta →
    t 0+3*t 1+4*d<baselineCap rho →
    t 0+t 1+t 2+3*t 3+E+6*d<
      lowerGainIdealThird S (historicalPrefixProject (by decide : 3≤4) t) →
    lowerGainIdealFourth S t-E≤lowerGainFourNew S m e rho j ∧
      lowerGainFourNew S m e rho j≤lowerGainIdealFourth S t := by
  obtain ⟨delta,hdelta,hw⟩ := idealStep_stable_winner 4 (lowerGainPoint S t)
    (lowerGainIdealThird S (historicalPrefixProject (by decide : 3≤4) t))
  refine ⟨delta,hdelta,?_⟩
  intro m e he rho hrho hrhoMax j ht horder hmesh
  dsimp only
  intro hbuffer hthird hfourth
  let d := logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m
  let E := rho+7*(e:ℝ)/2+21/2*d
  have hd : 0≤d := (logPrimeMeshStep_pos (by exact_mod_cast S.epsilon_lt_start) m).le
  have heR : (0:ℝ)≤e := by exact_mod_cast he.le
  have hp := lowerGainFourOld_ideal_enclosure S m e he rho hrho hrhoMax j t ht horder hmesh hthird
  dsimp only at hp
  have hhistory : t 0+t 1+t 2+3*t 3+6*d<lowerGainFourOld S m e rho j := by
    linarith only [hp.1,hfourth]
  refine ⟨?_,lowerGainFourNew_le_ideal S m e he rho hrho j t ht hmesh⟩
  rcases hw with h|⟨k,hk,h,hg⟩
  · change lowerGainIdealFourth S t = _ at h
    rw [h]
    exact hp.1.trans (lowerGainFourOld_le_new S m e rho j)
  · have hm := mask_card_le_five k
    have hmul := mul_nonneg (sub_nonneg.mpr hm) hd
    have hmargin : lowerSourceTentAt k (lowerGainPoint S t)-delta ≤
        lowerSourceTentAt k (lowerGainPoint S t)-2*(e:ℝ)-
          ((3/2:ℝ)*(lowerSourceMask k).card+6)*d := by
      dsimp only [d] at *
      nlinarith only [hbuffer,hmul]
    have hg' := idealSupport_mono hmargin hg
    rw [←idealSupport_cell S m 4 j 4] at hg'
    obtain ⟨hk32,helig⟩ := idealMask_eligible S 4 (lowerGainPoint S t)
      (lowerGainCellCode S m 4 j) e k hk
    have hl := lowerGainFourNew_ge_tent S m e he.le rho j t ht k
      (by omega) (by omega) helig hhistory hg'
    change lowerGainIdealFourth S t = _ at h
    rw [h]
    dsimp only [d] at *
    nlinarith only [hl,hmul,heR,hrho,hd]

/-- A single positive tolerance handles the full fourth parent and
fifth child together. The exact rank-three approximation error suffices
at both ranks, including the positive-measure inherited fourth region. -/
theorem lowerGainFive_ideal_enclosure (S : CompactStart) (t : Fin 5 → ℝ) :
    ∃ delta : ℝ, 0<delta ∧
    ∀ (m : ℕ) (e : ℚ), 0<e → ∀ (rho : ℝ), 0≤rho → rho≤1/2500 →
    ∀ (j : Fin 5 → Fin (m+1)),
    t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j →
    StrictAnti t →
    logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < (e:ℝ)/10 →
    let d := logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m
    let E := rho+7*(e:ℝ)/2+21/2*d
    let t4 := historicalPrefixProject (by decide : 4≤5) t
    2*(e:ℝ)+27/2*d≤delta →
    t 0+3*t 1+4*d<baselineCap rho →
    t 0+t 1+t 2+3*t 3+E+6*d<
      lowerGainIdealThird S (historicalPrefixProject (by decide : 3≤4) t4) →
    (lowerGainIdealFourth S t4-E≤lowerGainFiveOld S m e rho j ∧
      lowerGainFiveOld S m e rho j≤lowerGainIdealFourth S t4) ∧
    (lowerGainIdealFifth S t-E≤lowerGainFiveNew S m e rho j ∧
      lowerGainFiveNew S m e rho j≤lowerGainIdealFifth S t) := by
  let t4 := historicalPrefixProject (by decide : 4≤5) t
  obtain ⟨delta4,hd4,h4⟩ := lowerGainFour_ideal_enclosure S t4
  obtain ⟨delta5,hd5,hw⟩ := idealStep_stable_winner 5 (lowerGainPoint S t)
    (lowerGainIdealFourth S t4)
  refine ⟨min delta4 delta5,lt_min hd4 hd5,?_⟩
  intro m e he rho hrho hrhoMax j ht horder hmesh
  dsimp only
  intro hbuffer hthird hfourth
  let d := logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m
  have hd : 0≤d := (logPrimeMeshStep_pos (by exact_mod_cast S.epsilon_lt_start) m).le
  have heR : (0:ℝ)≤e := by exact_mod_cast he.le
  have ho4 : StrictAnti t4 := by
    intro i k hik
    exact horder (show (⟨i.val,i.isLt.trans_le (by decide : 4≤5)⟩:Fin 5)<
      ⟨k.val,k.isLt.trans_le (by decide : 4≤5)⟩ from hik)
  have hp := h4 m e he rho hrho hrhoMax
    (historicalPrefixProject (by decide : 4≤5) j)
    (mem_logPrimeMeshCell_historicalPrefixProject (by decide : 4≤5) ht)
    ho4 hmesh (hbuffer.trans (min_le_left _ _)) hthird hfourth
  refine ⟨hp,?_,lowerGainFiveNew_le_ideal S m e he rho hrho j t ht hmesh⟩
  rcases hw with h|⟨k,hk,h,hg⟩
  · change lowerGainIdealFifth S t = _ at h
    rw [h]
    exact hp.1.trans (lowerGainFiveOld_le_new S m e rho j)
  · have hm := mask_card_le_five k
    have hmul := mul_nonneg (sub_nonneg.mpr hm) hd
    have hb := hbuffer.trans (min_le_right _ _)
    have hmargin : lowerSourceTentAt k (lowerGainPoint S t)-delta5 ≤
        lowerSourceTentAt k (lowerGainPoint S t)-2*(e:ℝ)-
          ((3/2:ℝ)*(lowerSourceMask k).card+6)*d := by
      dsimp only [d] at *
      nlinarith only [hb,hmul]
    have hg' := idealSupport_mono hmargin hg
    rw [←idealSupport_cell S m 5 j 5] at hg'
    obtain ⟨hk32,helig⟩ := idealMask_eligible S 5 (lowerGainPoint S t)
      (lowerGainCellCode S m 5 j) e k hk
    have hl := lowerGainFiveNew_ge_tent S m e he.le rho j t ht k
      (by omega) (by omega) helig hg'
    change lowerGainIdealFifth S t = _ at h
    rw [h]
    dsimp only [d] at *
    nlinarith only [hl,hmul,heR,hrho,hd]

/-- Joint pointwise convergence along one sequence of the actual finite
tables. All three caps use the same mesh, buffer and baseline. At every
strictly admitted compact point the fourth cube eventually passes at
the actual parent, with its whole-box margin. No monotonicity of the
individual signed gains or integral convergence is asserted here. -/
theorem tendsto_lowerGain_joint_caps (S : CompactStart) (t : Fin 5 → ℝ)
    (horder : StrictAnti t) (m : ℕ → ℕ) (e : ℕ → ℚ) (rho : ℕ → ℝ)
    (j : (n : ℕ) → Fin 5 → Fin (m n+1))
    (ht : ∀ n,t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) (m n) (j n))
    (he : ∀ n,0<e n) (hrho : ∀ n,0≤rho n) (hrhoMax : ∀ n,rho n≤1/2500)
    (hmesh : ∀ n,logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) (m n)<(e n:ℝ)/10)
    (he0 : Filter.Tendsto (fun n => (e n:ℝ)) Filter.atTop (nhds 0))
    (hrho0 : Filter.Tendsto rho Filter.atTop (nhds 0))
    (hd0 : Filter.Tendsto (fun n => logPrimeMeshStep (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) (m n)) Filter.atTop (nhds 0))
    (hthird : t 0+3*t 1<(249/448:ℝ))
    (hfourth : t 0+t 1+t 2+3*t 3<lowerGainIdealThird S
      (historicalPrefixProject (by decide : 3≤4)
        (historicalPrefixProject (by decide : 4≤5) t))) :
    let t4 := historicalPrefixProject (by decide : 4≤5) t
    let t3 := historicalPrefixProject (by decide : 3≤4) t4
    let j4 := fun n => historicalPrefixProject (by decide : 4≤5) (j n)
    let j3 := fun n => historicalPrefixProject (by decide : 3≤4) (j4 n)
    Filter.Tendsto (fun n => lowerGainThreeNew S (m n) (e n) (rho n) (j3 n))
      Filter.atTop (nhds (lowerGainIdealThird S t3)) ∧
    Filter.Tendsto (fun n => lowerGainFiveOld S (m n) (e n) (rho n) (j n))
      Filter.atTop (nhds (lowerGainIdealFourth S t4)) ∧
    Filter.Tendsto (fun n => lowerGainFiveNew S (m n) (e n) (rho n) (j n))
      Filter.atTop (nhds (lowerGainIdealFifth S t)) ∧
    (∀ᶠ n in Filter.atTop,t 0+t 1+t 2+3*t 3+
      6*logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) (m n)<
        lowerGainFourOld S (m n) (e n) (rho n) (j4 n)) := by
  dsimp only
  let t4 := historicalPrefixProject (by decide : 4≤5) t
  let t3 := historicalPrefixProject (by decide : 3≤4) t4
  let j4 := fun n => historicalPrefixProject (by decide : 4≤5) (j n)
  let j3 := fun n => historicalPrefixProject (by decide : 3≤4) (j4 n)
  let d := fun n => logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) (m n)
  let E := fun n => rho n+7*(e n:ℝ)/2+21/2*d n
  let C3 := lowerGainIdealThird S t3
  let C4 := lowerGainIdealFourth S t4
  let C5 := lowerGainIdealFifth S t
  have hE : Filter.Tendsto E Filter.atTop (nhds 0) := by
    simpa only [mul_zero,zero_div,add_zero] using
      (hrho0.add ((he0.const_mul 7).div_const 2)).add (hd0.const_mul (21/2))
  have hb0 : Filter.Tendsto (fun n => 2*(e n:ℝ)+27/2*d n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero,add_zero] using (he0.const_mul 2).add (hd0.const_mul (27/2))
  have hh3 : Filter.Tendsto (fun n => rho n+4*d n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero,add_zero] using hrho0.add (hd0.const_mul 4)
  have hh4 : Filter.Tendsto (fun n => E n+6*d n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero,add_zero] using hE.add (hd0.const_mul 6)
  obtain ⟨delta,hdelta,henc⟩ := lowerGainFive_ideal_enclosure S t
  have hb := (tendsto_order.mp hb0).2 delta hdelta
  have h3 := (tendsto_order.mp hh3).2 (249/448-(t 0+3*t 1)) (by linarith only [hthird])
  have h4 := (tendsto_order.mp hh4).2 (C3-(t 0+t 1+t 2+3*t 3))
    (by change 0<lowerGainIdealThird S _-_; linarith only [hfourth])
  have ho3 : StrictAnti t3 := by
    intro i k hik
    exact horder (show (⟨i.val,i.isLt.trans_le (by decide : 3≤5)⟩:Fin 5)<
      ⟨k.val,k.isLt.trans_le (by decide : 3≤5)⟩ from hik)
  have hall : ∀ᶠ n in Filter.atTop,
      (C3-E n≤lowerGainThreeNew S (m n) (e n) (rho n) (j3 n) ∧
        lowerGainThreeNew S (m n) (e n) (rho n) (j3 n)≤C3) ∧
      (C4-E n≤lowerGainFiveOld S (m n) (e n) (rho n) (j n) ∧
        lowerGainFiveOld S (m n) (e n) (rho n) (j n)≤C4) ∧
      (C5-E n≤lowerGainFiveNew S (m n) (e n) (rho n) (j n) ∧
        lowerGainFiveNew S (m n) (e n) (rho n) (j n)≤C5) ∧
      t 0+t 1+t 2+3*t 3+6*d n<lowerGainFourOld S (m n) (e n) (rho n) (j4 n) := by
    filter_upwards [hb,h3,h4] with n hbn h3n h4n
    have hg3 : t 0+3*t 1+4*d n<baselineCap (rho n) := by
      unfold baselineCap
      linarith only [h3n]
    have hg4 : t 0+t 1+t 2+3*t 3+E n+6*d n<C3 := by linarith only [h4n]
    have hen := henc (m n) (e n) (he n) (rho n) (hrho n) (hrhoMax n)
      (j n) (ht n) horder (hmesh n) hbn.le hg3 hg4
    have htn := mem_logPrimeMeshCell_historicalPrefixProject (by decide : 3≤4)
      (mem_logPrimeMeshCell_historicalPrefixProject (by decide : 4≤5) (ht n))
    have hen3 := lowerGainThree_ideal_enclosure S (m n) (e n) (he n) (rho n)
      (hrho n) (hrhoMax n) (j3 n) t3 htn ho3 (hmesh n) hg3
    refine ⟨hen3,hen.1,hen.2,?_⟩
    have hl : C3-E n≤lowerGainFourOld S (m n) (e n) (rho n) (j4 n) := hen3.1
    linarith only [hl,hg4]
  have hlim (C : ℝ) : Filter.Tendsto (fun n => C-E n) Filter.atTop (nhds C) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hE
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim C3) tendsto_const_nhds
      (hall.mono fun _ h => h.1.1) (hall.mono fun _ h => h.1.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim C4) tendsto_const_nhds
      (hall.mono fun _ h => h.2.1.1) (hall.mono fun _ h => h.2.1.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim C5) tendsto_const_nhds
      (hall.mono fun _ h => h.2.2.1.1) (hall.mono fun _ h => h.2.2.1.2),
    hall.mono fun _ h => h.2.2.2⟩

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
