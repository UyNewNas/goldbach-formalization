import ImbalancedChen.P5OriginalRestoreIntegerSource

/-! F073: integer-only evaluation of the existing sourceRestoreTotal.
The same cap is used regardless of which tied mask attains it.
No claim of a concrete total is made until a kernel computation passes. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open scoped BigOperators

def fullUnits (box : RestoreBox) (j : Fin 4) : ℤ :=
  17472*((∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i<j), ((box i:ℤ)+1)) +
    2*((box j:ℤ)+1))

def selectedUnits (box : RestoreBox) (m : ℕ) (j : Fin 4) : ℤ :=
  17472*((∑ i ∈ qMask m, ((box i:ℤ)+1)) +
    (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i<j ∧ i ∉ qMask m), ((box i:ℤ)+1)) +
    2*((box j:ℤ)+1))

theorem fullUnits_eq (box : RestoreBox) (j : Fin 4) :
    (fullUnits box j:ℚ) = (13977600:ℚ)*qFull box j := by
  unfold fullUnits qFull qHi
  push_cast
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  ring

theorem selectedUnits_eq (box : RestoreBox) (m : ℕ) (j : Fin 4) :
    (selectedUnits box m j:ℚ) = (13977600:ℚ)*qSelected box m j := by
  unfold selectedUnits qSelected qHi
  push_cast
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  ring

def intMasks (box : RestoreBox) : Finset ℕ :=
  (Finset.Ico 8 16).filter fun m =>
    u3Units box < capUnits box m ∧ (∀ j : Fin 4,fullUnits box j < capUnits box m) ∧
      (∀ j : Fin 4,j ∉ qMask m → selectedUnits box m j < capUnits box m)

private theorem scaled_lt_iff (x y : ℤ) (a b : ℚ)
    (hx : (x:ℚ)=13977600*a) (hy : (y:ℚ)=13977600*b) :
    x<y ↔ a<b := by
  rw [← Int.cast_lt (R:=ℚ),hx,hy]
  constructor <;> intro h <;> linarith

private theorem scaled_le_iff (x y : ℤ) (a b : ℚ)
    (hx : (x:ℚ)=13977600*a) (hy : (y:ℚ)=13977600*b) :
    x≤y ↔ a≤b := by
  rw [← Int.cast_le (R:=ℚ),hx,hy]
  exact mul_le_mul_iff_right₀ (by norm_num)

theorem intMasks_eq (box : RestoreBox) : intMasks box = eligibleMasks box := by
  ext m
  simp only [intMasks,eligibleMasks,Finset.mem_filter]
  rw [scaled_lt_iff _ _ _ _ (u3Units_eq box) (capUnits_eq box m)]
  simp only [scaled_lt_iff _ _ _ _ (fullUnits_eq box _) (capUnits_eq box m),
    scaled_lt_iff _ _ _ _ (selectedUnits_eq box m _) (capUnits_eq box m)]

def fastCap (box : RestoreBox) : ℤ :=
  if h : (intMasks box).Nonempty then (intMasks box).sup' h (capUnits box) else 0

theorem fastCap_eq (box : RestoreBox) (h : (intMasks box).Nonempty) :
    fastCap box = capUnits box (winningCode box) := by
  have hr : (eligibleMasks box).Nonempty := intMasks_eq box ▸ h
  unfold fastCap
  rw [dif_pos h]
  apply le_antisymm
  · apply Finset.sup'_le
    intro m hm
    have hm' : m ∈ eligibleMasks box := intMasks_eq box ▸ hm
    exact (scaled_le_iff _ _ _ _ (capUnits_eq box m)
      (capUnits_eq box (winningCode box))).mpr (winningCode_max box hr m hm')
  · apply Finset.le_sup'
    rw [intMasks_eq]
    exact (winningCode_mem box hr).1

/-- History check in the source integer units. -/
def intHistory (box : RestoreBox) : Prop :=
  17472*((box 0:ℤ)+1+3*((box 1:ℤ)+1)) < 7768800

instance (box : RestoreBox) : Decidable (intHistory box) := by
  unfold intHistory
  infer_instance

theorem intHistory_eq (box : RestoreBox) :
    intHistory box ↔ qHi box 0+3*qHi box 1 < 249/448 := by
  unfold intHistory
  apply scaled_lt_iff
  · unfold qHi
    push_cast
    ring
  · norm_num

def fastClip0 (box : RestoreBox) : ℤ := max (aloUnits box) (u3Units box+1)
def fastClip1 (box : RestoreBox) (c : ℤ) : ℤ := min (aloUnits box+6*17472) (c-1)

def fastLayer (box : RestoreBox) (c a0 a1 : ℤ) (j : Fin 8) : ℕ :=
  let e0 := 8*a0+(j.val:ℤ)*(a1-a0)
  let e1 := e0+(a1-a0)
  let b := sourceLayerB box
  let a := (2*(b:ℤ)+8*c-e1).toNat
  let V := (polyUnits (e1-8*aloUnits box)-polyUnits (e0-8*aloUnits box)).toNat
  restoreLayerFloor a b V (sourceLayerP box)

private theorem fastLayer_eq (box : RestoreBox) (j : Fin 8) :
    fastLayer box (capUnits box (winningCode box)) (a0Units box) (a1Units box) j =
      sourceLayerF box j := by
  have he : 8*a0Units box+(j.val:ℤ)*(a1Units box-a0Units box)+(a1Units box-a0Units box) =
      edgeUnits box (j.val+1) := by
    unfold edgeUnits
    push_cast
    ring
  unfold fastLayer sourceLayerF sourceLayerA sourceLayerV
  dsimp only
  rw [he]
  rfl

def fastBoxFloor (box : RestoreBox) : ℕ :=
  if intHistory box then
    if (intMasks box).Nonempty then
      let c := fastCap box
      let a0 := fastClip0 box
      let a1 := fastClip1 box c
      if a0<a1 then ∑ j : Fin 8, fastLayer box c a0 a1 j else 0
    else 0
  else 0

theorem fastBoxFloor_eq (box : RestoreBox) :
    fastBoxFloor box =
      if qHi box 0+3*qHi box 1 < 249/448 ∧ (eligibleMasks box).Nonempty ∧
        qA0 box < qA1 box then sourceBoxFloor box else 0 := by
  unfold fastBoxFloor
  by_cases hh : intHistory box
  · have hh' := (intHistory_eq box).mp hh
    rw [if_pos hh]
    by_cases hn : (intMasks box).Nonempty
    · have hn' : (eligibleMasks box).Nonempty := intMasks_eq box ▸ hn
      rw [if_pos hn,fastCap_eq box hn]
      change (if a0Units box < a1Units box then
        ∑ j : Fin 8, fastLayer box (capUnits box (winningCode box)) (a0Units box) (a1Units box) j
        else 0) = _
      have he := scaled_lt_iff _ _ _ _ (a0Units_eq box) (a1Units_eq box)
      by_cases hc : a0Units box < a1Units box
      · rw [if_pos hc,if_pos ⟨hh',hn',he.mp hc⟩]
        unfold sourceBoxFloor
        exact Finset.sum_congr rfl (fun j _ => fastLayer_eq box j)
      · rw [if_neg hc,if_neg (fun h => hc (he.mpr h.2.2))]
    · have hn' : ¬(eligibleMasks box).Nonempty := by rw [← intMasks_eq]; exact hn
      rw [if_neg hn,if_neg (fun h => hn' h.2.1)]
  · have hh' : ¬qHi box 0+3*qHi box 1 < 249/448 := fun h => hh ((intHistory_eq box).mpr h)
    rw [if_neg hh,if_neg (fun h => hh' h.1)]

theorem sourceRestoreTotal_integer :
    sourceRestoreTotal = ∑ box ∈ sourceGrid, fastBoxFloor box := by
  unfold sourceRestoreTotal sourceBank
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl (fun box _ => (fastBoxFloor_eq box).symm)

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

