import ImbalancedChen.P2HistoricQ80DefectLookup
import ImbalancedChen.P5OriginalU5H248ActiveCells

/-! The original Q80 correction uses the deployed H248 numerators.
Its closed slice is a lower bound for the adopted step function. -/

namespace ImbalancedChen.P5OriginalU5HistoricalCorrection

noncomputable section

open Set
open Certificates.P2HistoricQ80DefectLookup
open Part5OriginalUpsilon5CausalDictionary P5OriginalU5H248ActiveCells

set_option maxRecDepth 4096 in
/-- Verify the identity of all 200 serialized numerator entries in the kernel. -/
theorem bankLowerNumerators_eq_adopted :
    bankLowerNumerators = List.ofFn adoptedH248Numerators := by
  decide +kernel

theorem bankLowerTable_eq_adopted (i : Fin 200) :
    bankLowerTable (i.val : ℤ) = adoptedH248Numerators i := by
  simp only [bankLowerTable, Int.toNat_natCast, bankLowerNumerators_eq_adopted,
    List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]

private theorem scale_grid (n : ℤ) :
    ((n : ℚ) - Q) * 50 / Q = ((n : ℚ) / Q - 1) * 50 := by
  rw [mul_div_right_comm, sub_div, div_self Q_ne_zero]

/-- A passed Q80 lower guard keeps the full query in the adopted domain.
Each overlapping closed cell bounds the same decoded minimum, including
both neighbors when the query contains a knot. -/
theorem bankDefectLookup_le_adoptedFloor (x : I80) {s : ℝ}
    (hcontains : x.Contains s) (hguard : ¬ lookupGuard x true) :
    ((bankDefectLookup x).decodeLo : ℝ) ≤ adoptedH248Floor s := by
  change (x.decodeLo : ℝ) ≤ s ∧ s ≤ (x.decodeHi : ℝ) at hcontains
  have hleft : 2 * (Q : ℤ) ≤ x.lo :=
    le_of_not_gt (fun h => hguard (Or.inr (Or.inr ⟨rfl, h⟩)))
  have hright : x.hi ≤ 5 * (Q : ℤ) :=
    le_of_not_gt (fun h => hguard (Or.inr (Or.inl h)))
  have hleftQ : (2 : ℚ) ≤ x.decodeLo :=
    (le_div_iff₀ Q_pos).mpr (by exact_mod_cast hleft)
  have hrightQ : x.decodeHi ≤ (5 : ℚ) :=
    (div_le_iff₀ Q_pos).mpr (by exact_mod_cast hright)
  have hleftR : (2 : ℝ) ≤ x.decodeLo := by exact_mod_cast hleftQ
  have hrightR : (x.decodeHi : ℝ) ≤ 5 := by exact_mod_cast hrightQ
  refine le_adopted_floor_of_overlapping_closed_cells
    ⟨hleftR.trans hcontains.1, hcontains.2.trans hrightR⟩ hcontains ?_
  intro i hi hlo
  have hloQ : x.decodeLo ≤ 1 + ((i.val + 1 : ℕ) : ℚ) / 50 := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa [floorGrid] using hlo
  have hhiQ : 1 + (i.val : ℚ) / 50 ≤ x.decodeHi := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa [floorGrid] using hi
  have hloScaled : scaledLo 50 x ≤ ((i.val : ℤ) : ℚ) + 1 := by
    change ((x.lo : ℚ) - Q) * 50 / Q ≤ _
    rw [scale_grid]
    change (x.decodeLo - 1) * 50 ≤ _
    push_cast at hloQ ⊢
    linarith
  have hhiScaled : ((i.val : ℤ) : ℚ) ≤ scaledHi 50 x := by
    change _ ≤ ((x.hi : ℚ) - Q) * 50 / Q
    rw [scale_grid]
    change _ ≤ (x.decodeHi - 1) * 50
    push_cast
    linarith
  have hindex : (i.val : ℤ) ≤ 4 * ((50 : ℕ) : ℤ) - 1 := by
    have hi' := i.isLt
    omega
  have hnum := defectLookup_le_closed_cell 50 bankLowerTable x true hguard
    (i.val : ℤ) (Int.natCast_nonneg _) hindex hloScaled hhiScaled
  change (bankDefectLookup x).lo ≤ bankLowerTable (i.val : ℤ) at hnum
  rw [bankLowerTable_eq_adopted] at hnum
  have hcast : ((bankDefectLookup x).lo : ℝ) ≤ (adoptedH248Numerators i : ℝ) := by
    exact_mod_cast hnum
  have hQ : ((Q : ℚ) : ℝ) = (2 : ℝ) ^ 80 := by norm_num [Q]
  simpa only [I80.decodeLo, Rat.cast_div, Rat.cast_intCast, hQ, floorValue] using
    div_le_div_of_nonneg_right hcast (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 80)

set_option maxRecDepth 4096 in
private theorem bankLowerNumerators_all_nonneg :
    bankLowerNumerators.all (fun z => decide (0 ≤ z)) = true := by
  decide +kernel

private theorem bankLowerTable_nonneg (k : ℤ) : 0 ≤ bankLowerTable k := by
  unfold bankLowerTable
  cases hk : bankLowerNumerators[k.toNat]? with
  | none => exact le_rfl
  | some n =>
      exact of_decide_eq_true
        (List.all_eq_true.mp bankLowerNumerators_all_nonneg n (List.mem_of_getElem? hk))

theorem bankDefectLookup_lo_nonneg (x : I80) : 0 ≤ (bankDefectLookup x).lo := by
  unfold bankDefectLookup defectLookup
  split_ifs
  · exact le_rfl
  · unfold closedSliceMin
    apply le_foldr_min
    · exact bankLowerTable_nonneg _
    · intro z hz
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hz
      exact bankLowerTable_nonneg _

theorem bankDefectLookup_decodeLo_nonneg (x : I80) :
    0 ≤ ((bankDefectLookup x).decodeLo : ℝ) := by
  have hnum : (0 : ℚ) ≤ ((bankDefectLookup x).lo : ℚ) := by
    exact_mod_cast bankDefectLookup_lo_nonneg x
  have hdecode : 0 ≤ (bankDefectLookup x).decodeLo := div_nonneg hnum Q_pos.le
  exact_mod_cast hdecode

theorem adoptedH248Floor_nonneg {s : ℝ} (hs : s ∈ Icc (2 : ℝ) 5) :
    0 ≤ adoptedH248Floor s := by
  refine le_adopted_floor_of_overlapping_closed_cells hs
    (show s ∈ Icc s s from ⟨le_rfl, le_rfl⟩) ?_
  intro i _ _
  have hnum := bankLowerTable_nonneg (i.val : ℤ)
  rw [bankLowerTable_eq_adopted] at hnum
  exact div_nonneg (by exact_mod_cast hnum) (by positivity)

/-- The source's guard fallback is sound on the deployed floor domain. -/
theorem bankDefectLookup_le_adoptedFloor_on_domain (x : I80) {s : ℝ}
    (hs : s ∈ Icc (2 : ℝ) 5) (hcontains : x.Contains s) :
    ((bankDefectLookup x).decodeLo : ℝ) ≤ adoptedH248Floor s := by
  by_cases hguard : lookupGuard x true
  · rw [show bankDefectLookup x = I80.raw 0 from
      defectLookup_guard 50 bankLowerTable x true hguard]
    simpa [I80.raw, I80.decodeLo] using adoptedH248Floor_nonneg hs
  · exact bankDefectLookup_le_adoptedFloor x hcontains hguard

end

end ImbalancedChen.P5OriginalU5HistoricalCorrection
