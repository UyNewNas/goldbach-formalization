import ImbalancedChen.P5OriginalLowerGainTentStability
import ImbalancedChen.P5OriginalLowerSourceRestore

/-! F089: the literal historical third ideal cap (all seven nonempty
subsets and the largest W plane), compared to the same actual cell cap.
The reduction uses the ordinary admitted second cube and the two
original lower starting cutoffs. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators
open P2OriginalLowerSelectedCapConstructor (Code prefixCode strictSquareGates)
open P2OriginalLowerCompactStartCapConstructor
open P2EnhancedLowerPhysicalNode (Slot selectedWord remainingWord)

def lowerGainIdealThird (S : CompactStart) (t : Fin 3 → ℝ) : ℝ :=
  thirdBoxUpper (lowerGainPoint S t) (lowerGainPoint S t)

theorem lowerGainThreeNew_le_ideal (S : CompactStart) (m : ℕ)
    (e : ℚ) (he : 0<e) (rho : ℝ) (hrho : 0≤rho)
    (j : Fin 3 → Fin (m+1)) (t : Fin 3 → ℝ)
    (ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j)
    (hmesh : logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < (e:ℝ)/10) :
    lowerGainThreeNew S m e rho j ≤ lowerGainIdealThird S t := by
  let c := lowerGainCellCode S m 3 j
  have hc := lowerGainCellCode_prefix_self S m 3 j
  have hx := lowerGainCellCode_point_inBox S m 3 j t ht
  change cap3 S (originalLowerSourceTable S m e rho) rho c ≤ _
  exact originalLowerSource_cap3_le S e rho he hrho hmesh c _ _ _
    (by rw [show prefixCode 3 c = c from hc]; exact hx)
    (fun _ _ => ⟨le_rfl,le_rfl⟩)

private theorem lowerGain_third_mask_reduction (I : Finset (Fin 5))
    (hI : I ∈ thirdMasks) :
    I=∅ ∨ I={1} ∨ I={2} ∨
      ∃ k ∈ ({1,3,5,6,7}:Finset ℕ), I=lowerSourceMask k := by
  have h : ∀ I ∈ thirdMasks, I=∅ ∨ I={1} ∨ I={2} ∨
      ∃ k ∈ ({1,3,5,6,7}:Finset ℕ), I=lowerSourceMask k := by decide
  exact h I hI

private theorem lowerGain_third_tent_support
    (S : CompactStart) (m : ℕ) (j : Fin 3 → Fin (m+1))
    (t : Fin 3 → ℝ) (ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ)
      (startCutoff S.start:ℝ) m j)
    (horder : StrictAnti t) (hhist : t 0+3*t 1 < (249/448:ℝ))
    (k : ℕ) (hk : k∈({1,3,5,6,7}:Finset ℕ))
    (hV : (249/448:ℝ) < lowerSourceTentAt k (lowerGainPoint S t)) :
    lowerSourcePointSupport 3 (lowerGainCellCode S m 3 j)
      (lowerGainPoint S t) (lowerSourceMask k) (249/448) := by
  have hpos (i : Fin 3) : 0<t i := by
    have ha : (0:ℝ)<S.epsilon := by exact_mod_cast S.epsilon_pos
    have hab : (S.epsilon:ℝ)<(startCutoff S.start:ℝ) := by exact_mod_cast S.epsilon_lt_start
    exact ha.trans_le (mem_logPrimeBox.mp (logPrimeMeshCell_subset_box hab m j ht) i).1
  have hbound (i : Fin 3) : t i ≤ (19/125:ℝ) := by
    have hab : (S.epsilon:ℝ)<(startCutoff S.start:ℝ) := by exact_mod_cast S.epsilon_lt_start
    have hcut : (startCutoff S.start:ℝ) ≤ (19/125:ℝ) := by cases S.start <;> norm_num [startCutoff]
    exact (mem_logPrimeBox.mp (logPrimeMeshCell_subset_box hab m j ht) i).2.le.trans hcut
  have h21 := horder (by decide : (0:Fin 3)<1)
  have h32 := horder (by decide : (1:Fin 3)<2)
  have hs0 : 2*t 0 < (249/448:ℝ) := by linarith only [hbound 0]
  have hs1 : t 0+2*t 1 < (249/448:ℝ) := by linarith only [hhist,hpos 1]
  have hs2 : t 0+t 1+2*t 2 < (249/448:ℝ) := by linarith only [hhist,h32]
  let c := lowerGainCellCode S m 3 j
  let x := lowerGainPoint S t
  have hx0 : x 0=t 0 := rfl
  have hx1 : x 1=t 1 := rfl
  have hx2 : x 2=t 2 := rfl
  have hmarks : ∀ i : Fin 5,(c i).2=false :=
    lowerGainCellCode_all_unmarked S m 3 j
  change lowerSourcePointSupport 3 c x (lowerSourceMask k) (249/448)
  unfold lowerSourcePointSupport
  have hfull : strictSquareGates (249/448) 0 [t 0,t 1,t 2] := by
    simp only [strictSquareGates,zero_add,and_true]
    exact ⟨hs0,hs1,hs2⟩
  refine ⟨?_,?_,?_⟩
  · exact hfull
  · simpa [lowerSourcePointSlots,lowerSourcePointSlot,hmarks,selectedWord,remainingWord,
      hx0,hx1,hx2] using hfull
  · have hcases : k=1 ∨ k=3 ∨ k=5 ∨ k=6 ∨ k=7 := by
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hk
    rcases hcases with rfl|rfl|rfl|rfl|rfl
    · have hm : lowerSourceMask 1 = ({0}:Finset (Fin 5)) := by decide
      simp [hm,lowerSourcePointSlots,lowerSourcePointSlot,hmarks,selectedWord,remainingWord,
        strictSquareGates,hx0,hx1,hx2]
      exact ⟨hs1,hs2⟩
    · have hm : lowerSourceMask 3 = ({0,1}:Finset (Fin 5)) := by decide
      simp [hm,lowerSourcePointSlots,lowerSourcePointSlot,hmarks,selectedWord,remainingWord,
        strictSquareGates,hx0,hx1,hx2]
      exact hs2
    · have hm : lowerSourceMask 5 = ({0,2}:Finset (Fin 5)) := by decide
      simp [hm,lowerSourcePointSlots,lowerSourcePointSlot,hmarks,selectedWord,remainingWord,
        strictSquareGates,hx0,hx1,hx2]
      linarith only [hhist,h32]
    · have hm : lowerSourceMask 6 = ({1,2}:Finset (Fin 5)) := by decide
      have hv : (249/448:ℝ) < 57/64-3*(t 1+t 2)/2 := by
        apply hV.trans_le
        unfold lowerSourceTentAt
        rw [hm]
        simp only [Finset.sum_insert (by decide : (1:Fin 5) ∉ ({2}:Finset (Fin 5))),
          Finset.sum_singleton]
        change min ((1+(x 1+x 2))/2)
          (min ((32-34*(x 1+x 2))/39) (57/64-3*(x 1+x 2)/2)) ≤ _
        rw [hx1,hx2]
        exact (min_le_right _ _).trans (min_le_right _ _)
      simp [hm,lowerSourcePointSlots,lowerSourcePointSlot,hmarks,selectedWord,remainingWord,
        strictSquareGates,hx0,hx1,hx2]
      linarith only [hv,hbound 0]
    · have hm : lowerSourceMask 7 = ({0,1,2}:Finset (Fin 5)) := by decide
      simp [hm,lowerSourcePointSlots,lowerSourcePointSlot,hmarks,selectedWord,remainingWord,
        strictSquareGates]

private theorem lowerGainSquare_cap_mono_local {a b T : ℝ} (h : a ≤ b)
    (xs : List ℝ) (hx : strictSquareGates a T xs) :
    strictSquareGates b T xs := by
  induction xs generalizing T with
  | nil => trivial
  | cons x xs ih => exact ⟨hx.1.trans_le h,ih hx.2⟩

private theorem lowerSourcePointSupport_mono {m : ℕ} {rank : Fin 6} {code : Code m}
    {x : Fin 5 → ℝ} {I : Finset (Fin 5)} {a b : ℝ} (h : a≤b)
    (hg : lowerSourcePointSupport rank code x I a) :
    lowerSourcePointSupport rank code x I b :=
  ⟨lowerGainSquare_cap_mono_local h _ hg.1,
    lowerGainSquare_cap_mono_local h _ hg.2.1,
    lowerGainSquare_cap_mono_local h _ hg.2.2⟩

/-- The exact historical third ideal cap is approximated from both sides.
No active-branch or winning-mask assumption is imposed. The old
history margin is retained; the uniform bound also pays inheritance. -/
theorem lowerGainThreeNew_ge_ideal_sub_error (S : CompactStart) (m : ℕ)
    (e : ℚ) (he : 0<e) (rho : ℝ) (hrho : 0≤rho) (hrhoMax : rho≤1/2500)
    (j : Fin 3 → Fin (m+1)) (t : Fin 3 → ℝ)
    (ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j)
    (horder : StrictAnti t)
    (hmesh : logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < (e:ℝ)/10)
    (hmargin : t 0+3*t 1+4*logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < baselineCap rho) :
    lowerGainIdealThird S t - (rho+7*(e:ℝ)/2+21/2*
      logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m) ≤
      lowerGainThreeNew S m e rho j := by
  let d := logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m
  let C := lowerGainThreeNew S m e rho j
  let E := rho+7*(e:ℝ)/2+21/2*d
  let x := lowerGainPoint S t
  have hd : 0<d := logPrimeMeshStep_pos (by exact_mod_cast S.epsilon_lt_start) m
  have heR : (0:ℝ)<e := by exact_mod_cast he
  have hseed : baselineCap rho ≤ C := lowerGainThreeOld_le_new S m e rho j
  have hhist : t 0+3*t 1<(249/448:ℝ) := by
    dsimp [baselineCap] at hmargin
    linarith only [hmargin,hd,hrho]
  have hrescue := lowerGainThreeNew_ge_rescue S m e he rho hrhoMax j t ht horder hmesh hmargin
  change max ((1+t 0)/2) (153/256-3*t 2/8)-d/2-7*(e:ℝ)/2 ≤ C at hrescue
  have hA : (1+t 0)/2 ≤ C+E := by
    have hh := le_max_left ((1+t 0)/2) (153/256-3*t 2/8)
    dsimp [E]
    linarith only [hh,hrescue,hd,hrho]
  have hW : 153/256-3*t 2/8 ≤ C+E := by
    have hh := le_max_right ((1+t 0)/2) (153/256-3*t 2/8)
    dsimp [E]
    linarith only [hh,hrescue,hd,hrho]
  have hnu : (249/448:ℝ) ≤ C+E := by
    dsimp [E,baselineCap] at *
    linarith only [hseed,heR,hd]
  have htent (k : ℕ) (hk : k∈({1,3,5,6,7}:Finset ℕ)) :
      lowerSourceTentAt k x ≤ C+E := by
    have hc : (lowerSourceMask k).card ≤ 3 := by
      have h : ∀ k ∈ ({1,3,5,6,7}:Finset ℕ), (lowerSourceMask k).card≤3 := by decide
      exact h k hk
    have hcR : ((lowerSourceMask k).card:ℝ) ≤ 3 := by exact_mod_cast hc
    have hmul := mul_nonneg (sub_nonneg.mpr hcR) hd.le
    by_cases hv : lowerSourceTentAt k x ≤ 249/448+2*(e:ℝ)+21/2*d
    · dsimp [E,baselineCap] at *
      linarith only [hv,hseed,heR]
    · have hv' : (249/448:ℝ) < lowerSourceTentAt k x := by linarith only [lt_of_not_ge hv,heR,hd]
      have hsup := lowerGain_third_tent_support S m j t ht horder hhist k hk hv'
      have hmargin' : (249/448:ℝ) ≤ lowerSourceTentAt k x-2*(e:ℝ)-
          ((3/2:ℝ)*(lowerSourceMask k).card+6)*d := by
        nlinarith only [lt_of_not_ge hv,hmul]
      have hg := lowerSourcePointSupport_mono hmargin' hsup
      have hk32 : k<32 := by
        have h : ∀ k ∈ ({1,3,5,6,7}:Finset ℕ), k<32 := by decide
        exact h k hk
      have hl := lowerGainThreeNew_ge_tent S m e he.le rho j t ht k
        (by omega) (by omega)
        (by simp [lowerSourceEligible,show k≠32 by omega,hk32,hk]) hmargin hg
      change lowerSourceTentAt k x-(3/2:ℝ)*(lowerSourceMask k).card*d-2*(e:ℝ) ≤ C at hl
      dsimp [E]
      nlinarith only [hl,hmul,heR,hd,hrho]
  have hbox (I : Finset (Fin 5)) (hI : I∈thirdMasks) :
      tentUpper (∑ i∈I,x i) (∑ i∈I,x i) ≤ C+E := by
    have hle : tentUpper (∑ i∈I,x i) (∑ i∈I,x i) ≤
        min ((1+∑ i∈I,x i)/2) (57/64-3*(∑ i∈I,x i)/2) :=
      min_le_right _ _
    rcases lowerGain_third_mask_reduction I hI with h|h|h|⟨k,hk,h⟩
    · subst I
      have h' : min ((1+∑ i∈(∅:Finset (Fin 5)),x i)/2)
          (57/64-3*(∑ i∈(∅:Finset (Fin 5)),x i)/2) ≤ (249/448:ℝ) := by norm_num
      exact hle.trans (h'.trans hnu)
    · subst I
      apply hle.trans
      apply (min_le_left _ _).trans
      simp only [Finset.sum_singleton]
      change (1+t 1)/2 ≤ _
      linarith only [hA,horder (by decide : (0:Fin 3)<1)]
    · subst I
      apply hle.trans
      apply (min_le_left _ _).trans
      simp only [Finset.sum_singleton]
      change (1+t 2)/2 ≤ _
      linarith only [hA,horder (by decide : (0:Fin 3)<2)]
    · subst I
      apply hle.trans
      have hh := htent k hk
      unfold lowerSourceTentAt at hh
      rw [lowerTent_eq_two] at hh
      exact hh
  have hall : lowerGainIdealThird S t ≤ C+E := by
    unfold lowerGainIdealThird thirdBoxUpper
    change max (249/448) (max (153/256-3*t 2/8)
      (thirdMasks.sup' _ (fun I => tentUpper (∑ i∈I,x i) (∑ i∈I,x i)))) ≤ C+E
    exact max_le hnu (max_le hW (Finset.sup'_le _ _ hbox))
  change lowerGainIdealThird S t-E ≤ C
  exact sub_le_iff_le_add.mpr hall


/-- The source box upper at equal endpoints is the literal pointwise
tent, with no numerical slack from the auxiliary peak clamp. -/
theorem lowerGain_tentUpper_diagonal (s : ℝ) :
    tentUpper s s = min ((1+s)/2) (57/64-3*s/2) :=
  le_antisymm (min_le_right _ _) (tent_le_upper s s s le_rfl le_rfl)

/-- The original historical third cap at every retained point of a
compact cell, including branches with no improvement. -/
theorem lowerGainThree_ideal_enclosure (S : CompactStart) (m : ℕ)
    (e : ℚ) (he : 0<e) (rho : ℝ) (hrho : 0≤rho) (hrhoMax : rho≤1/2500)
    (j : Fin 3 → Fin (m+1)) (t : Fin 3 → ℝ)
    (ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j)
    (horder : StrictAnti t)
    (hmesh : logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < (e:ℝ)/10)
    (hmargin : t 0+3*t 1+4*logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < baselineCap rho) :
    lowerGainIdealThird S t - (rho+7*(e:ℝ)/2+21/2*
      logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m) ≤
      lowerGainThreeNew S m e rho j ∧
    lowerGainThreeNew S m e rho j ≤ lowerGainIdealThird S t :=
  ⟨lowerGainThreeNew_ge_ideal_sub_error S m e he rho hrho hrhoMax j t ht horder hmesh hmargin,
   lowerGainThreeNew_le_ideal S m e he rho hrho j t ht hmesh⟩

/-- The actual fourth old cap is the already proved third cap on the
projected parent cell. Its history can therefore be paid from the
ideal third margin plus the explicit common approximation error. -/
theorem lowerGainFourOld_ideal_enclosure (S : CompactStart) (m : ℕ)
    (e : ℚ) (he : 0<e) (rho : ℝ) (hrho : 0≤rho) (hrhoMax : rho≤1/2500)
    (j : Fin 4 → Fin (m+1)) (t : Fin 4 → ℝ)
    (ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j)
    (horder : StrictAnti t)
    (hmesh : logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < (e:ℝ)/10)
    (hmargin : t 0+3*t 1+4*logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < baselineCap rho) :
    let C := lowerGainIdealThird S (historicalPrefixProject (by decide : 3≤4) t)
    let E := rho+7*(e:ℝ)/2+21/2*logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m
    C-E ≤ lowerGainFourOld S m e rho j ∧ lowerGainFourOld S m e rho j ≤ C := by
  dsimp only
  let jp := historicalPrefixProject (by decide : 3≤4) j
  let tp := historicalPrefixProject (by decide : 3≤4) t
  have hp := mem_logPrimeMeshCell_historicalPrefixProject (by decide : 3≤4) ht
  have ho : StrictAnti tp := by
    intro i k hik
    exact horder (show (⟨i.val,i.isLt.trans_le (by decide : 3≤4)⟩:Fin 4) <
      ⟨k.val,k.isLt.trans_le (by decide : 3≤4)⟩ from hik)
  have h := lowerGainThree_ideal_enclosure S m e he rho hrho hrhoMax jp tp hp ho hmesh hmargin
  exact h

/-- Both directions of the fourth history comparison, without replacing
the actual frozen parent by an ideal value in the discrete policy. -/
theorem lowerGainFour_history_sandwich (S : CompactStart) (m : ℕ)
    (e : ℚ) (he : 0<e) (rho : ℝ) (hrho : 0≤rho) (hrhoMax : rho≤1/2500)
    (j : Fin 4 → Fin (m+1)) (t : Fin 4 → ℝ)
    (ht : t ∈ logPrimeMeshCell (S.epsilon:ℝ) (startCutoff S.start:ℝ) m j)
    (horder : StrictAnti t)
    (hmesh : logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < (e:ℝ)/10)
    (hmargin : t 0+3*t 1+4*logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m < baselineCap rho) :
    let C := lowerGainIdealThird S (historicalPrefixProject (by decide : 3≤4) t)
    let d := logPrimeMeshStep (S.epsilon:ℝ) (startCutoff S.start:ℝ) m
    let E := rho+7*(e:ℝ)/2+21/2*d
    (t 0+t 1+t 2+3*t 3+E+6*d<C →
      t 0+t 1+t 2+3*t 3+6*d<lowerGainFourOld S m e rho j) ∧
    (t 0+t 1+t 2+3*t 3<lowerGainFourOld S m e rho j →
      t 0+t 1+t 2+3*t 3<C) := by
  dsimp only
  have h := lowerGainFourOld_ideal_enclosure S m e he rho hrho hrhoMax j t ht horder hmesh hmargin
  dsimp only at h
  exact ⟨fun h1 => by linarith only [h.1,h1],fun h1 => h1.trans_le h.2⟩

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

