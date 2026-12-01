import ImbalancedChen.P5OriginalRestoreLayerSum

/-! Exact integer units of the actual m800 bank. No separate archive
or approximate endpoint conversion: all identities are algebraic. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open scoped BigOperators
open Set MeasureTheory

private def lower5I (box : RestoreBox) : Fin 5 → ℤ :=
  ![(box 0:ℤ),(box 1:ℤ),(box 2:ℤ),0,0]
private def upper5I (box : RestoreBox) : Fin 5 → ℤ :=
  ![(box 0:ℤ)+1,(box 1:ℤ)+1,(box 2:ℤ)+1,0,0]

private theorem lower5I_eq (box : RestoreBox) (i : Fin 5) :
    qLo5 box i = (lower5I box i:ℚ)/800 := by
  fin_cases i <;> simp [qLo5,qLo,lower5I]

private theorem upper5I_eq (box : RestoreBox) (i : Fin 5) :
    qHi5 box i = (upper5I box i:ℚ)/800 := by
  fin_cases i <;> simp [qHi5,qHi,upper5I]

private def tentI (box : RestoreBox) (I : Finset (Fin 5)) : ℤ :=
  min 8353800 (min (6988800+8736*(∑ i ∈ I,upper5I box i))
    (12448800-26208*(∑ i ∈ I,lower5I box i)))

private theorem tentI_eq (box : RestoreBox) (I : Finset (Fin 5)) :
    (tentI box I:ℚ) = (13977600:ℚ) *
      qTentUpper (∑ i ∈ I,qLo5 box i) (∑ i ∈ I,qHi5 box i) := by
  have hlo : (∑ i ∈ I,qLo5 box i) = ((∑ i ∈ I,lower5I box i:ℤ):ℚ)/800 := by
    simp only [lower5I_eq,Int.cast_sum,Finset.sum_div]
  have hhi : (∑ i ∈ I,qHi5 box i) = ((∑ i ∈ I,upper5I box i:ℤ):ℚ)/800 := by
    simp only [upper5I_eq,Int.cast_sum,Finset.sum_div]
  rw [hlo,hhi]
  unfold tentI qTentUpper
  push_cast
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 13977600),
    mul_min_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 13977600)]
  congr 1
  · norm_num
  congr 1 <;> ring

private theorem qThirdMasks_ne : qThirdMasks.Nonempty := ⟨∅,by simp [qThirdMasks]⟩

def u3Units (box : RestoreBox) : ℤ :=
  max 7768800 (max (8353800-6552*(box 2:ℤ))
    (qThirdMasks.sup' qThirdMasks_ne (tentI box)))

theorem u3Units_eq (box : RestoreBox) :
    (u3Units box:ℚ) = (13977600:ℚ)*qU3 box := by
  unfold u3Units qU3
  push_cast
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 13977600),
    mul_max_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 13977600)]
  congr 1
  · norm_num
  congr 1
  · rw [lower5I_eq]
    change (8353800:ℚ)-6552*(box 2:ℚ) = 13977600*(153/256-3*((box 2:ℚ)/800)/8)
    ring
  · apply le_antisymm
    · obtain ⟨I,hI,he⟩ := Finset.exists_mem_eq_sup' qThirdMasks_ne (tentI box)
      rw [he,tentI_eq]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun I => qTentUpper (∑ i ∈ I,qLo5 box i) (∑ i ∈ I,qHi5 box i)) hI) (by norm_num)
    · obtain ⟨I,hI,he⟩ := Finset.exists_mem_eq_sup' qThirdMasks_ne
        (fun I => qTentUpper (∑ i ∈ I,qLo5 box i) (∑ i ∈ I,qHi5 box i))
      rw [he,← tentI_eq]
      exact_mod_cast Finset.le_sup' (tentI box) hI

def capUnits (box : RestoreBox) (m : ℕ) : ℤ :=
  min (6988800+8736*(∑ i ∈ qMask m,(box i:ℤ)))
    (min (11468800-15232*(∑ i ∈ qMask m,((box i:ℤ)+1)))
      (12448800-26208*(∑ i ∈ qMask m,((box i:ℤ)+1)))) - 1

theorem capUnits_eq (box : RestoreBox) (m : ℕ) :
    (capUnits box m:ℚ) = (13977600:ℚ)*qCap box m := by
  have hlo : (∑ i ∈ qMask m,qLo box i) =
      ((∑ i ∈ qMask m,(box i:ℤ)):ℚ)/800 := by
    simp [qLo,Finset.sum_div]
  have hhi : (∑ i ∈ qMask m,qHi box i) =
      ((∑ i ∈ qMask m,((box i:ℤ)+1)):ℚ)/800 := by
    calc
      _ = ∑ i ∈ qMask m, (((box i:ℤ)+1:ℤ):ℚ)/800 := by
        apply Finset.sum_congr rfl
        intro i _
        simp [qHi]
      _ = _ := by
        simpa only [Int.cast_add, Int.cast_one] using (Finset.sum_div (qMask m) (fun i => (((box i:ℤ)+1:ℤ):ℚ)) (800:ℚ)).symm
  unfold capUnits qCap
  rw [hlo,hhi]
  push_cast
  rw [mul_sub,mul_min_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 13977600),
    mul_min_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 13977600)]
  congr 1
  · congr 1
    · ring
    · congr 1 <;> ring
  · norm_num

def aloUnits (box : RestoreBox) : ℤ :=
  17472*((box 0:ℤ)+box 1+box 2+3*box 3)

def a0Units (box : RestoreBox) : ℤ := max (aloUnits box) (u3Units box+1)
def a1Units (box : RestoreBox) : ℤ :=
  min (aloUnits box+6*17472) (capUnits box (winningCode box)-1)

theorem aloUnits_eq (box : RestoreBox) :
    (aloUnits box:ℚ) = (13977600:ℚ)*qAlo box := by
  unfold aloUnits qAlo qLo
  push_cast
  ring

theorem a0Units_eq (box : RestoreBox) :
    (a0Units box:ℚ) = (13977600:ℚ)*qA0 box := by
  unfold a0Units qA0
  push_cast
  rw [aloUnits_eq,u3Units_eq,mul_max_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 13977600)]
  congr 1
  ring

theorem a1Units_eq (box : RestoreBox) :
    (a1Units box:ℚ) = (13977600:ℚ)*qA1 box := by
  unfold a1Units qA1
  push_cast
  rw [aloUnits_eq,capUnits_eq,mul_min_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 13977600)]
  congr 1
  · unfold qAlo qAhi qLo qHi
    ring
  · ring

def edgeUnits (box : RestoreBox) (j : ℕ) : ℤ :=
  8*a0Units box+(j:ℤ)*(a1Units box-a0Units box)

theorem edgeUnits_eq (box : RestoreBox) (j : ℕ) :
    (edgeUnits box j:ℝ) = (111820800:ℝ)*layerEdge box j := by
  have h0 := congrArg (fun x : ℚ => (x:ℝ)) (a0Units_eq box)
  have h1 := congrArg (fun x : ℚ => (x:ℝ)) (a1Units_eq box)
  push_cast at h0 h1
  unfold edgeUnits layerEdge
  push_cast
  rw [h0,h1]
  ring

theorem capUnits_real (box : RestoreBox) :
    (capUnits box (winningCode box):ℝ) = (13977600:ℝ)*restoreCap box := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (capUnits_eq box (winningCode box))
  push_cast at h
  exact h

theorem aloUnits_real (box : RestoreBox) :
    (aloUnits box:ℝ) = (13977600:ℝ)*primeTupleOwnCubeForm (k:=3) (m800Lo box) := by
  unfold aloUnits primeTupleOwnCubeForm m800Lo
  push_cast
  simp [Fin.sum_univ_four]
  ring

/-- Literal polynomial numerator in integer units, with signed inclusion
exclusion. Its layer difference is nonnegative by the real measure theorem. -/
def polyUnits (x : ℤ) : ℤ :=
  max x 0 ^ 4 - 3*max (x-139776) 0 ^ 4 + 3*max (x-2*139776) 0 ^ 4 -
  2*max (x-3*139776) 0 ^ 4 + 3*max (x-4*139776) 0 ^ 4 -
  3*max (x-5*139776) 0 ^ 4 + max (x-6*139776) 0 ^ 4

theorem polyUnits_real (x : ℤ) :
    (polyUnits x:ℝ) = restorePoly (x:ℝ) 139776 := by
  unfold polyUnits restorePoly
  push_cast
  norm_num

def sourceLayerB (box : RestoreBox) : ℕ := 139776*(box 3+1)

def sourceLayerA (box : RestoreBox) (j : Fin 8) : ℕ :=
  (2*(sourceLayerB box:ℤ)+8*capUnits box (winningCode box)-edgeUnits box (j.val+1)).toNat

def sourceLayerV (box : RestoreBox) (j : Fin 8) : ℕ :=
  (polyUnits (edgeUnits box (j.val+1)-8*aloUnits box)-
    polyUnits (edgeUnits box j.val-8*aloUnits box)).toNat

def sourceLayerP (box : RestoreBox) : ℕ :=
  (box 0+1)*(box 1+1)*(box 2+1)*(box 3+1)^2

def sourceLayerF (box : RestoreBox) (j : Fin 8) : ℕ :=
  restoreLayerFloor (sourceLayerA box j) (sourceLayerB box) (sourceLayerV box j) (sourceLayerP box)

def sourceBoxFloor (box : RestoreBox) : ℕ := ∑ j : Fin 8, sourceLayerF box j
def sourceRestoreTotal : ℕ := ∑ box ∈ sourceBank, sourceBoxFloor box

private theorem sourceLayer_cap_gap (box : RestoreBox) (hb : box ∈ sourceBank) (j : Fin 8) :
    layerEdge box (j.val+1) < restoreCap box := by
  have hc : (qA0 box:ℝ) < (qA1 box:ℝ) := by
    unfold sourceBank at hb
    exact Rat.cast_lt.mpr (Finset.mem_filter.mp hb).2.2.2
  have hj : (j.val:ℝ)+1 ≤ 8 := by exact_mod_cast (show j.val+1≤8 by omega)
  have hh := (sourceBank_row box hb).2.2.2.2.2.2.2.2
  change (qA1 box:ℝ) ≤ restoreCap box-(13977600:ℝ)⁻¹ at hh
  unfold layerEdge
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hc.le)]

private theorem sourceLayer_arg (box : RestoreBox) (hb : box ∈ sourceBank) (j : Fin 8) :
    0 < sourceLayerB box ∧ 2*sourceLayerB box < sourceLayerA box j ∧
    restoreLayerArg box (restoreCap box) (layerEdge box (j.val+1)) =
      (sourceLayerA box j:ℝ)/sourceLayerB box := by
  have hbpos : 0 < sourceLayerB box := by unfold sourceLayerB; positivity
  have hg := sourceLayer_cap_gap box hb j
  let Z := 2*(sourceLayerB box:ℤ)+8*capUnits box (winningCode box)-edgeUnits box (j.val+1)
  have hz : (Z:ℝ) = 2*(sourceLayerB box:ℝ) +
      111820800*(restoreCap box-layerEdge box (j.val+1)) := by
    unfold Z
    push_cast
    rw [capUnits_real,edgeUnits_eq]
    ring
  have hp : (0:ℝ) < sourceLayerB box := by exact_mod_cast hbpos
  have hzpos : 0 ≤ Z := by
    have : (0:ℝ) ≤ Z := by linarith [hz]
    exact_mod_cast this
  have ha : (sourceLayerA box j:ℝ) = (Z:ℝ) := by
    unfold sourceLayerA
    change (Z.toNat:ℝ) = (Z:ℝ)
    exact_mod_cast Int.toNat_of_nonneg hzpos
  refine ⟨hbpos,?_,?_⟩
  · have h : 2*(sourceLayerB box:ℝ) < (sourceLayerA box j:ℝ) := by
      linarith [ha,hz]
    exact_mod_cast h
  · rw [ha,hz]
    unfold restoreLayerArg sourceLayerB m800Hi
    push_cast
    have h : (box 3:ℝ)+1 ≠ 0 := by positivity
    field_simp [h]
    ring

private theorem sourceLayer_vol (box : RestoreBox) (hb : box ∈ sourceBank) (j : Fin 8) :
    volume.real (layerRegion box j) =
      (sourceLayerV box j:ℝ)/(72*(111820800:ℝ)^4) := by
  have hc : (qA0 box:ℝ) < (qA1 box:ℝ) := by
    unfold sourceBank at hb
    exact Rat.cast_lt.mpr (Finset.mem_filter.mp hb).2.2.2
  have hmono : layerEdge box j.val ≤ layerEdge box (j.val+1) := by
    unfold layerEdge
    push_cast
    linarith
  have hvol := m800Region_volume_scaled box (layerEdge box j.val)
    (layerEdge box (j.val+1)) 111820800 hmono (by norm_num)
  let Z := polyUnits (edgeUnits box (j.val+1)-8*aloUnits box)-
    polyUnits (edgeUnits box j.val-8*aloUnits box)
  have hz : (Z:ℝ) =
      restorePoly (111820800*(layerEdge box (j.val+1)-
        primeTupleOwnCubeForm (k:=3) (m800Lo box))) (111820800/800) -
      restorePoly (111820800*(layerEdge box j.val-
        primeTupleOwnCubeForm (k:=3) (m800Lo box))) (111820800/800) := by
    unfold Z
    push_cast
    rw [polyUnits_real,polyUnits_real]
    push_cast
    have he (k : ℕ) : (edgeUnits box k:ℝ)-8*(aloUnits box:ℝ) =
        111820800*(layerEdge box k-primeTupleOwnCubeForm (k:=3) (m800Lo box)) := by
      rw [edgeUnits_eq,aloUnits_real]
      ring
    rw [he,he]
    norm_num
  have hreal : volume.real (layerRegion box j) = (Z:ℝ)/(72*(111820800:ℝ)^4) := by
    rw [hz]
    exact hvol
  have hzpos : 0 ≤ Z := by
    have hh : 0 ≤ volume.real (layerRegion box j) := ENNReal.toReal_nonneg
    rw [hreal] at hh
    have hz' : (0:ℝ) ≤ Z :=
      by simpa using (le_div_iff₀ (by norm_num : (0:ℝ)<72*(111820800:ℝ)^4)).mp hh
    exact_mod_cast hz'
  have hcast : (sourceLayerV box j:ℝ) = (Z:ℝ) := by
    unfold sourceLayerV
    change (Z.toNat:ℝ) = (Z:ℝ)
    exact_mod_cast Int.toNat_of_nonneg hzpos
  rw [hcast]
  exact hreal

theorem sourceLayerF_sound (box : RestoreBox) (hb : box ∈ sourceBank) (j : Fin 8) :
    (sourceLayerF box j:ℝ)/(2^80:ℝ) ≤
      ∫ t in layerRegion box j, restoreKernel (restoreCap box) t := by
  obtain ⟨hB,hA,harg⟩ := sourceLayer_arg box hb j
  have hP : 0 < sourceLayerP box := by unfold sourceLayerP; positivity
  have hden : restoreUpperDenom box = (sourceLayerP box:ℝ)/(800:ℝ)^5 := by
    unfold restoreUpperDenom sourceLayerP m800Hi
    push_cast
    ring
  exact restoreLayerFloor_sound box hb j _ _ _ _ hB hA hP harg hden
    (sourceLayer_vol box hb j)

theorem sourceBoxFloor_sound (box : RestoreBox) (hb : box ∈ sourceBank) :
    (sourceBoxFloor box:ℝ)/(2^80:ℝ) ≤
      ∫ t in m800Region box (qA0 box) (qA1 box), restoreKernel (restoreCap box) t := by
  rw [sourceBank_eight_layer_integral box hb]
  unfold sourceBoxFloor
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_le_sum (fun j _ => sourceLayerF_sound box hb j)

theorem sourceRestoreTotal_sound :
    (sourceRestoreTotal:ℝ)/(2^80:ℝ) ≤
      ∑ box ∈ sourceBank, ∫ t in m800Region box (qA0 box) (qA1 box),
        restoreKernel (restoreCap box) t := by
  unfold sourceRestoreTotal
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_le_sum (fun box hb => sourceBoxFloor_sound box hb)

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

