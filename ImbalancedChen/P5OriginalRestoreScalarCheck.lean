import ImbalancedChen.P5OriginalRestorePrepared

/-! Fixed-size scalar gate checks for F073. The supplied third envelope
is validated once. The eight mask scores use only integer arithmetic,
rather than rebuilding filtered finite sets inside each comparison. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open scoped BigOperators
set_option maxRecDepth 1000

def scalarMaskSum (box : RestoreBox) (m : ℕ) (off : ℤ) : ℤ :=
  (if m.testBit 0 then (box 0:ℤ)+off else 0) +
  (if m.testBit 1 then (box 1:ℤ)+off else 0) +
  (if m.testBit 2 then (box 2:ℤ)+off else 0) +
  (if m.testBit 3 then (box 3:ℤ)+off else 0)

theorem scalarMaskSum_eq (box : RestoreBox) (m : ℕ) (off : ℤ) :
    scalarMaskSum box m off = ∑ i ∈ qMask m, ((box i:ℤ)+off) := by
  unfold scalarMaskSum qMask
  rw [Finset.sum_filter,Fin.sum_univ_four]
  rfl

def scalarCap (box : RestoreBox) (m : ℕ) : ℤ :=
  min (6988800+8736*scalarMaskSum box m 0)
    (min (11468800-15232*scalarMaskSum box m 1)
      (12448800-26208*scalarMaskSum box m 1))-1

theorem scalarCap_eq (box : RestoreBox) (m : ℕ) :
    scalarCap box m = capUnits box m := by
  unfold scalarCap capUnits
  rw [scalarMaskSum_eq,scalarMaskSum_eq]
  simp only [add_zero]

def scalarFull (box : RestoreBox) (j : Fin 4) : ℤ :=
  17472*((if (0:Fin 4)<j then (box 0:ℤ)+1 else 0) +
    (if (1:Fin 4)<j then (box 1:ℤ)+1 else 0) +
    (if (2:Fin 4)<j then (box 2:ℤ)+1 else 0) +
    (if (3:Fin 4)<j then (box 3:ℤ)+1 else 0) + 2*((box j:ℤ)+1))

theorem scalarFull_eq (box : RestoreBox) (j : Fin 4) :
    scalarFull box j = fullUnits box j := by
  unfold scalarFull fullUnits
  rw [Finset.sum_filter,Fin.sum_univ_four]

def scalarSelected (box : RestoreBox) (m : ℕ) (j : Fin 4) : ℤ :=
  17472*(scalarMaskSum box m 1 +
    ((if (0:Fin 4)<j ∧ ¬ m.testBit 0 then (box 0:ℤ)+1 else 0) +
     (if (1:Fin 4)<j ∧ ¬ m.testBit 1 then (box 1:ℤ)+1 else 0) +
     (if (2:Fin 4)<j ∧ ¬ m.testBit 2 then (box 2:ℤ)+1 else 0) +
     (if (3:Fin 4)<j ∧ ¬ m.testBit 3 then (box 3:ℤ)+1 else 0)) +
    2*((box j:ℤ)+1))

private theorem mask_mem (m : ℕ) (j : Fin 4) :
    j ∈ qMask m ↔ m.testBit j.val = true := by simp [qMask]

theorem scalarSelected_eq (box : RestoreBox) (m : ℕ) (j : Fin 4) :
    scalarSelected box m j = selectedUnits box m j := by
  unfold scalarSelected selectedUnits
  rw [scalarMaskSum_eq,Finset.sum_filter,Fin.sum_univ_four]
  simp only [mask_mem]
  rfl

def scalarScore (box : RestoreBox) (u : ℤ) (m : ℕ) : ℤ :=
  let c := scalarCap box m
  if u < c ∧ (∀ j : Fin 4, scalarFull box j < c) ∧
      (∀ j : Fin 4, ¬ m.testBit j.val → scalarSelected box m j < c)
  then c else 0

theorem scalarScore_eq (box : RestoreBox) (m : ℕ) (hm : 8 ≤ m ∧ m < 16) :
    scalarScore box (u3Units box) m =
      if m ∈ intMasks box then capUnits box m else 0 := by
  unfold scalarScore
  dsimp only
  simp only [scalarCap_eq,scalarFull_eq,scalarSelected_eq,intMasks,
    Finset.mem_filter,Finset.mem_Ico,hm,true_and,mask_mem]

def scalarWinner (box : RestoreBox) (u : ℤ) : ℤ :=
  max (scalarScore box u 8) (max (scalarScore box u 9) (max (scalarScore box u 10) (max (scalarScore box u 11) (max (scalarScore box u 12) (max (scalarScore box u 13) (max (scalarScore box u 14) (max (scalarScore box u 15) (0))))))))

private theorem scalarScore_le_winner (box : RestoreBox) (u : ℤ) (m : ℕ)
    (hm : 8 ≤ m ∧ m < 16) :
    scalarScore box u m ≤ scalarWinner box u := by
  unfold scalarWinner
  obtain ⟨hm1,hm2⟩ := hm
  interval_cases m
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact (((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)

theorem scalarWinner_eq (box : RestoreBox) :
    scalarWinner box (u3Units box) = fastCap box := by
  have hu : (0:ℤ) ≤ u3Units box := le_trans (by norm_num : (0:ℤ) ≤ 7768800) (le_max_left _ _)
  by_cases hn : (intMasks box).Nonempty
  · obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup' hn (capUnits box)
    have hc : fastCap box = capUnits box m := by rw [fastCap,dif_pos hn,he]
    have hzero : 0 ≤ fastCap box := by
      rw [hc]
      exact hu.trans (Finset.mem_filter.mp hm).2.1.le
    have hscore (n : ℕ) (hr : 8 ≤ n ∧ n < 16) :
        scalarScore box (u3Units box) n ≤ fastCap box := by
      rw [scalarScore_eq box n hr]
      by_cases h : n ∈ intMasks box
      · rw [if_pos h, fastCap,dif_pos hn]
        exact Finset.le_sup' _ h
      · rw [if_neg h]
        exact hzero
    apply le_antisymm
    · unfold scalarWinner
      exact max_le (hscore 8 (by decide)) (max_le (hscore 9 (by decide)) (max_le (hscore 10 (by decide)) (max_le (hscore 11 (by decide)) (max_le (hscore 12 (by decide)) (max_le (hscore 13 (by decide)) (max_le (hscore 14 (by decide)) (max_le (hscore 15 (by decide)) (hzero))))))))
    · rw [hc]
      have hr := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
      have hs := scalarScore_eq box m hr
      rw [if_pos hm] at hs
      rw [← hs]
      exact scalarScore_le_winner box _ m hr
  · have hscore (n : ℕ) (hr : 8 ≤ n ∧ n < 16) :
        scalarScore box (u3Units box) n ≤ 0 := by
      rw [scalarScore_eq box n hr,if_neg (fun h => hn ⟨n,h⟩)]
    rw [fastCap,dif_neg hn]
    apply le_antisymm
    · unfold scalarWinner
      exact max_le (hscore 8 (by decide)) (max_le (hscore 9 (by decide)) (max_le (hscore 10 (by decide)) (max_le (hscore 11 (by decide)) (max_le (hscore 12 (by decide)) (max_le (hscore 13 (by decide)) (max_le (hscore 14 (by decide)) (max_le (hscore 15 (by decide)) (le_rfl))))))))
    · unfold scalarWinner
      exact le_max_right _ _ |>.trans (le_max_right _ _) |>.trans (le_max_right _ _) |>.trans (le_max_right _ _) |>.trans (le_max_right _ _) |>.trans (le_max_right _ _) |>.trans (le_max_right _ _) |>.trans (le_max_right _ _)

/-- Same prepared row as before, plus a supplied U3 integer checked once. -/
def scalarPreparedCheck (p : PreparedRestore × ℤ) : Bool :=
  let r := p.1
  let u := p.2
  let box := decodeRestoreCode r.code
  decide (u = u3Units box ∧ intHistory box ∧ 0 < r.cap ∧
    r.cap = scalarWinner box u ∧ r.lo = max (aloUnits box) (u+1) ∧
    r.hi = fastClip1 box r.cap ∧ r.lo < r.hi ∧ r.floor = preparedFloor r)

theorem scalarPreparedCheck_sound (p : PreparedRestore × ℤ)
    (h : scalarPreparedCheck p = true) : preparedCheck p.1 = true := by
  let r := p.1
  let u := p.2
  let box := decodeRestoreCode r.code
  have hc : u = u3Units box ∧ intHistory box ∧ 0 < r.cap ∧
      r.cap = scalarWinner box u ∧ r.lo = max (aloUnits box) (u+1) ∧
      r.hi = fastClip1 box r.cap ∧ r.lo < r.hi ∧ r.floor = preparedFloor r := by
    unfold scalarPreparedCheck at h
    exact of_decide_eq_true h
  obtain ⟨hu,hh,hpos,hcap,hlo,hhi,hclip,hfloor⟩ := hc
  have hcap' : r.cap = fastCap box := by rw [hcap,hu,scalarWinner_eq]
  have hlo' : r.lo = fastClip0 box := by rw [hlo,hu]; rfl
  unfold preparedCheck
  exact decide_eq_true ⟨hh,hpos,hcap',hlo',hhi,hclip,hfloor⟩

def scalarPreparedRows (ps : List (PreparedRestore × ℤ)) : List PreparedRestore :=
  ps.map Prod.fst

def scalarBankCheck (ps : List (PreparedRestore × ℤ)) : Bool :=
  sparseRestoreCheck (preparedCodes (scalarPreparedRows ps)) && ps.all scalarPreparedCheck

theorem scalarBankCheck_sound (ps : List (PreparedRestore × ℤ))
    (h : scalarBankCheck ps = true) : preparedBankCheck (scalarPreparedRows ps) = true := by
  have hc : sparseRestoreCheck (preparedCodes (scalarPreparedRows ps)) = true ∧
      ps.all scalarPreparedCheck = true := by
    simpa only [scalarBankCheck,Bool.and_eq_true] using h
  unfold preparedBankCheck
  simp only [Bool.and_eq_true]
  refine ⟨hc.1,List.all_eq_true.mpr ?_⟩
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  exact scalarPreparedCheck_sound p (List.all_eq_true.mp hc.2 p hp)

theorem scalarPreparedTotal_le (ps : List (PreparedRestore × ℤ))
    (h : scalarBankCheck ps = true) :
    preparedTotal (scalarPreparedRows ps) ≤ sourceRestoreTotal :=
  preparedTotal_le _ (scalarBankCheck_sound ps h)

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

