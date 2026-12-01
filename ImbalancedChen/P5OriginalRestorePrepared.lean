import ImbalancedChen.P5OriginalRestoreSparse

/-! F073 prepared integer witnesses. The supplied maximum cap and the
two clipped endpoints are checked once per row, not recomputed in each
of the eight layers. The supplied floor is also checked against the
literal source layer formula; aggregation uses the checked numeral. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open scoped BigOperators
set_option maxRecDepth 1000

structure PreparedRestore where
  code : ℕ
  cap : ℤ
  lo : ℤ
  hi : ℤ
  floor : ℕ
  deriving Repr

def preparedFloor (r : PreparedRestore) : ℕ :=
  ∑ j : Fin 8, fastLayer (decodeRestoreCode r.code) r.cap r.lo r.hi j

def preparedCheck (r : PreparedRestore) : Bool :=
  let box := decodeRestoreCode r.code
  decide (intHistory box ∧ 0 < r.cap ∧ r.cap = fastCap box ∧
    r.lo = fastClip0 box ∧ r.hi = fastClip1 box r.cap ∧ r.lo < r.hi ∧
    r.floor = preparedFloor r)

/-- The checked row equals the existing fastBoxFloor, including the
same exact maximum cap and the same clipped endpoints. -/
theorem preparedCheck_sound (r : PreparedRestore) (h : preparedCheck r = true) :
    r.floor = fastBoxFloor (decodeRestoreCode r.code) := by
  let box := decodeRestoreCode r.code
  have hc : intHistory box ∧ 0 < r.cap ∧ r.cap = fastCap box ∧
    r.lo = fastClip0 box ∧ r.hi = fastClip1 box r.cap ∧ r.lo < r.hi ∧
    r.floor = preparedFloor r := by
    unfold preparedCheck at h
    exact of_decide_eq_true h
  obtain ⟨hh,hpos,hcap,hlo,hhi,hclip,hfloor⟩ := hc
  have hn : (intMasks box).Nonempty := by
    by_contra hnone
    have hz : fastCap box = 0 := by simp only [fastCap,dif_neg hnone]
    rw [hcap,hz] at hpos
    exact (lt_irrefl _ hpos)
  change r.floor = fastBoxFloor box
  unfold fastBoxFloor
  rw [if_pos hh,if_pos hn]
  dsimp only
  rw [← hcap,← hlo,← hhi,if_pos hclip]
  exact hfloor

attribute [local irreducible] fastBoxFloor

def preparedCodes (rows : List PreparedRestore) : List ℕ :=
  rows.map PreparedRestore.code

def preparedTotal (rows : List PreparedRestore) : ℕ :=
  (rows.map PreparedRestore.floor).sum

def preparedBankCheck (rows : List PreparedRestore) : Bool :=
  sparseRestoreCheck (preparedCodes rows) && rows.all preparedCheck

theorem preparedTotal_eq_sparse (rows : List PreparedRestore)
    (h : rows.all preparedCheck = true) :
    preparedTotal rows = sparseRestoreFloor (preparedCodes rows) := by
  have hm : rows.map PreparedRestore.floor =
      rows.map (fun r => fastBoxFloor (decodeRestoreCode r.code)) := by
    apply List.map_congr_left
    intro r hr
    exact preparedCheck_sound r ((List.all_eq_true.mp h) r hr)
  unfold preparedTotal sparseRestoreFloor preparedCodes
  calc
    _ = (rows.map (fun r => fastBoxFloor (decodeRestoreCode r.code))).sum :=
      congrArg List.sum hm
    _ = _ := by rw [List.map_map]; rfl

theorem preparedTotal_le (rows : List PreparedRestore)
    (h : preparedBankCheck rows = true) :
    preparedTotal rows ≤ sourceRestoreTotal := by
  have hc : sparseRestoreCheck (preparedCodes rows) = true ∧ rows.all preparedCheck = true := by
    simpa only [preparedBankCheck,Bool.and_eq_true] using h
  rw [preparedTotal_eq_sparse rows hc.2]
  exact sparseRestoreFloor_le _ hc.1

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

