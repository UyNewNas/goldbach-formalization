import ImbalancedChen.P2OriginalU5H248SuffixContraction
import ImbalancedChen.P2TableActionSoundness

/-! The archived H248 contraction for the actual Wu improvement functions.
The ordinary Buchstab inequalities apply to the same source functions in
both directions. They supply the last plateau ending at three from the
other 22 archived upper anchors. -/

namespace ImbalancedChen.P2OriginalU5H248WuAnchors

open Part5OriginalUpsilon5CausalDictionary P2OriginalU5H248SuffixContraction
open P2TableActionSourceOnly (H h buchstab_lower_integral_sound buchstab_upper_integral_sound)
open Set Wu2008DoubleSieve

/-- The archived upper numerators at the 23 right ends of the plateaux
must be licensed by the actual Wu upper improvement at the same argument. -/
def WuAnchors (δ : ℝ) : Prop :=
  ∀ i ∈ anchorCells, floorValue archivedUpperNumerators i ≤ H δ (floorGrid (i.val + 1))

/-- The 22 archived plateau endpoints left after the ordinary suffix pays
the upper cell ending at three. -/
def ReducedWuAnchors (δ : ℝ) : Prop :=
  ∀ i ∈ reducedAnchorCells, floorValue archivedUpperNumerators i ≤ H δ (floorGrid (i.val + 1))

private theorem lower_antitone {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) :
    AntitoneOn (h δ) (Icc (2 : ℝ) 5) :=
  (wuImprovementLimit_lower_antitone hδ hδhi).mono (Icc_subset_Icc_right (by norm_num))

theorem wu_archived_endpoints_from_reduced_anchors {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (ha : ReducedWuAnchors δ) :
    (∀ i : Fin 200, floorValue archivedUpperNumerators i ≤ H δ (floorGrid (i.val + 1))) ∧
    ∀ i : Fin 200, 50 ≤ i.val → floorValue adoptedH248Numerators i ≤ h δ (floorGrid (i.val + 1)) := by
  have hδhalf := hδhi.trans_lt (show (1 / 10 : ℝ) < 1 / 2 by norm_num)
  refine archived_endpoints_from_reduced_anchors (H δ) (h δ)
    ((wuImprovementLimit_upper_antitone hδ hδhi).mono (Icc_subset_Icc_right (by norm_num)))
    (lower_antitone hδ hδhi) ?_ ?_
    (wuImprovementLimit_div_intervalIntegrable true hδ hδhalf le_rfl (by norm_num) (by norm_num))
    (wuImprovementLimit_div_intervalIntegrable false hδ hδhalf (by norm_num) (by norm_num) (by norm_num))
    (fun s hs => buchstab_lower_integral_sound hδ hδhi hs.1 hs.2) ?_ ha
  · intro s hs
    exact wuImprovementLimit_nonneg true hδ hδhalf hs.1 (hs.2.trans (by norm_num))
  · intro s hs
    exact wuImprovementLimit_nonneg false hδ hδhalf ((by norm_num : (1 : ℝ) ≤ 2).trans hs.1)
      (hs.2.trans (by norm_num))
  · intro s hs
    have htwo : (2 : ℝ) ≤ s - 1 := by linarith only [hs.1]
    have hst : (2 : ℝ) ≤ s := (by norm_num : (2 : ℝ) ≤ 3).trans hs.1
    simpa only [max_eq_right htwo] using buchstab_upper_integral_sound hδ hδhi hst hs.2

theorem wu_archived_endpoints_from_anchors {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (ha : WuAnchors δ) :
    (∀ i : Fin 200, floorValue archivedUpperNumerators i ≤ H δ (floorGrid (i.val + 1))) ∧
    ∀ i : Fin 200, 50 ≤ i.val → floorValue adoptedH248Numerators i ≤ h δ (floorGrid (i.val + 1)) :=
  wu_archived_endpoints_from_reduced_anchors hδ hδhi (fun i hi => ha i (Finset.mem_erase.mp hi).2)

/-- The 22 retained upper anchors suffice for the actual lower improvement
on the original U5 triangle with its archived knot convention. -/
theorem wu_adopted_floor_le_from_reduced_anchors {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (ha : ReducedWuAnchors δ)
    {x : Fin 2 → ℝ} (hx : x ∈ triangle) : adoptedH248Floor (argument x) ≤ h δ (argument x) :=
  P5OriginalU5H248ActiveCells.adopted_floor_le_of_active_right_endpoints (lower_antitone hδ hδhi)
    (fun i hi => (wu_archived_endpoints_from_reduced_anchors hδ hδhi ha).2 i (by omega)) hx

/-- The actual lower improvement lies above the archived H248 lookup on
the original U5 triangle, including the same minimum at grid knots. -/
theorem wu_adopted_floor_le_from_anchors {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (ha : WuAnchors δ)
    {x : Fin 2 → ℝ} (hx : x ∈ triangle) : adoptedH248Floor (argument x) ≤ h δ (argument x) :=
  wu_adopted_floor_le_from_reduced_anchors hδ hδhi (fun i hi => ha i (Finset.mem_erase.mp hi).2) hx

end ImbalancedChen.P2OriginalU5H248WuAnchors
