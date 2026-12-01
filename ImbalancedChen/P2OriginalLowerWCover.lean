import ImbalancedChen.P2OriginalLowerBoxAuxiliary
import ImbalancedChen.P5OriginalRestoreThirdEnvelope

/-!
The lower-start W initialization on the complete local scale. The physical
level follows the existing coarse-box decision. The auxiliary level pays the
ordered endpoint enlargement and the moving-residue conditions from
`coefficient-appendix.tex` (frozen manuscript `b09e5791235ea2249`).
-/

namespace ImbalancedChen.P2OriginalLowerWCover

noncomputable section

open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerBoxAuxiliary
open P2OriginalLowerSelectedCapConstructor (Code strictSquareGates)
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2EnhancedLowerPhysicalNode (Slot selectedWord remainingWord)
open P2OriginalLowerWholeBoxBranchSelect (SelectedBranchData SourceForm bufferedCap)

private theorem W_auxiliary_cast (S : CompactStart) {mesh : ℕ} (code : Code mesh)
    (e : ℚ) (hW : auxiliary S code e = physical S code e + e) :
    (auxiliary S code e : ℝ) = (physical S code e : ℝ) + e := by
  rw [hW, Rat.cast_add]

private theorem whole_box_W_reserves (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (e : ℚ) (he : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh <
      (e : ℝ) / 10)
    (hW : auxiliary S code e = physical S code e + e)
    (kappa : ℝ) (hkappa : kappa ≤ (e : ℝ) / 4)
    (t : Fin 5 → ℝ) (ht : inBox (boxOfCode S code) t) :
    let ell : ℝ := auxiliary S code e
    (9 / 10 : ℝ) * e ≤ 2 * ell - 1 - t 0 ∧
      (e : ℝ) ≤ VariableEnvelope.B (t 2) - ell ∧
      (3 / 256 : ℝ) ≤ 1 - ell - 2 * t 1 ∧
      (235 / 96 : ℝ) * e ≤
        actualSelectedSubproductUpper (1 + 3 * kappa) ell - (2 * ell - 1) - t 2 := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hlevel := W_auxiliary_cast S code e hW
  obtain ⟨_, _, hd⟩ := whole_box_auxiliary_dichotomy S code e he hmesh kappa hkappa
  obtain ⟨_, hreserves⟩ := hd.resolve_left fun h => by
    have hquarter : (auxiliary S code e : ℝ) = (physical S code e : ℝ) + (e : ℝ) / 4 := h.1
    linarith
  obtain ⟨hfirst, hcap, hsecond, hthird⟩ := hreserves t ht
  dsimp only [VariableEnvelope.A] at hfirst
  exact ⟨by linarith, hcap, hsecond, hthird⟩

/-- The original local covering level `q * ell + 2 * zeta` pays all three
W initialization tests throughout the actual compact box. `tau` is the
local logarithmic enlargement of each endpoint. The two selected-product
constraints are both paid at `1 + 3 * kappa`. -/
theorem whole_box_local_W_initialization (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (e : ℚ) (he : 0 < e) (heSmall : (e : ℝ) ≤ 1 / 64)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh <
      (e : ℝ) / 10)
    (hW : auxiliary S code e = physical S code e + e)
    (q kappa zeta tau : ℝ) (hq : 1 ≤ q) (hqUpper : q ≤ 1 + kappa)
    (hkappa : kappa ≤ (e : ℝ) / 4)
    (hzeta : 0 ≤ zeta) (hzetaSmall : zeta ≤ (e : ℝ) / 64)
    (htauSmall : tau ≤ (e : ℝ) / 64)
    (t : Fin 5 → ℝ) (ht : inBox (boxOfCode S code) t) :
    let theta : ℝ := q * (auxiliary S code e : ℝ) + 2 * zeta
    q * t 0 + tau ≤ 2 * theta - 1 ∧
      2 * (q * t 1 + tau) ≤ 1 - theta - 2 * zeta ∧
      q * t 2 + tau ≤ actualSelectedSubproductUpper (1 + 3 * kappa) theta - (2 * theta - 1) := by
  let ell : ℝ := auxiliary S code e
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  obtain ⟨hfirst, hcap, hsecond, hthird⟩ :=
    whole_box_W_reserves S code e he hmesh hW kappa hkappa t ht
  change (9 / 10 : ℝ) * e ≤ 2 * ell - 1 - t 0 at hfirst
  change (e : ℝ) ≤ VariableEnvelope.B (t 2) - ell at hcap
  change (3 / 256 : ℝ) ≤ 1 - ell - 2 * t 1 at hsecond
  change (235 / 96 : ℝ) * e ≤
    actualSelectedSubproductUpper (1 + 3 * kappa) ell - (2 * ell - 1) - t 2 at hthird
  obtain ⟨ht2Pos, ht2Max⟩ := box_coordinate_bounds S code t ht 2
  have hellUpper : ell ≤ 1 := by
    dsimp [VariableEnvelope.B, VariableEnvelope.cap] at hcap
    linarith
  have hfirstScaled := mul_nonneg (sub_nonneg.mpr hq)
    (show 0 ≤ 2 * ell - 1 - t 0 by linarith)
  have hsecondScaled := mul_nonneg (sub_nonneg.mpr hq)
    (show 0 ≤ 1 - ell - 2 * t 1 by linarith)
  have ht2Scale : q * t 2 ≤ t 2 + kappa := by
    have h := mul_le_mul_of_nonneg_left (show t 2 ≤ 1 by linarith) (sub_nonneg.mpr hq)
    linarith
  have hthetaLe : q * ell + 2 * zeta ≤ ell + kappa + 2 * zeta := by
    have h := mul_le_mul_of_nonneg_left hellUpper (sub_nonneg.mpr hq)
    linarith
  have hthird1 : (235 / 96 : ℝ) * e ≤
      (32 - 39 * ell) / 34 - (2 * ell - 1) - t 2 := by
    unfold actualSelectedSubproductUpper at hthird
    linarith [min_le_left ((32 - 39 * ell) / 34)
      ((2 - 2 * ell - 7 * (1 + 3 * kappa) / 32) / 3)]
  have hthird2 : (235 / 96 : ℝ) * e ≤
      (2 - 2 * ell - 7 * (1 + 3 * kappa) / 32) / 3 - (2 * ell - 1) - t 2 := by
    unfold actualSelectedSubproductUpper at hthird
    linarith [min_le_right ((32 - 39 * ell) / 34)
      ((2 - 2 * ell - 7 * (1 + 3 * kappa) / 32) / 3)]
  change q * t 0 + tau ≤ 2 * (q * ell + 2 * zeta) - 1 ∧
    2 * (q * t 1 + tau) ≤ 1 - (q * ell + 2 * zeta) - 2 * zeta ∧ _
  refine ⟨by linarith [hfirstScaled], by linarith [hsecondScaled], ?_⟩
  unfold actualSelectedSubproductUpper
  have htheta1 : q * t 2 + tau + (2 * (q * ell + 2 * zeta) - 1) ≤
      (32 - 39 * (q * ell + 2 * zeta)) / 34 := by linarith
  have htheta2 : q * t 2 + tau + (2 * (q * ell + 2 * zeta) - 1) ≤
      (2 - 2 * (q * ell + 2 * zeta) - 7 * (1 + 3 * kappa) / 32) / 3 := by linarith
  linarith [le_min htheta1 htheta2]

/-- On a W box the same auxiliary level pays a full rank's fine enlargement
of the physical coefficient support, without changing the coefficient. -/
theorem W_cover_pays_full_rank (S : CompactStart) {mesh : ℕ} (code : Code mesh)
    (e : ℚ) (he : 0 < e) (hW : auxiliary S code e = physical S code e + e)
    (q tau : ℝ) (hq : 1 ≤ q) (rank : ℕ) (hwidth : tau * (rank + 1) ≤ (e : ℝ)) :
    q * (physical S code e : ℝ) + tau * (rank + 1) ≤ q * (auxiliary S code e : ℝ) := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hlevel := W_auxiliary_cast S code e hW
  have hreserve := mul_nonneg (sub_nonneg.mpr hq) heR.le
  rw [hlevel]
  linarith

/-- All three original full squares are already strict at the physical W
level for the actual third prefix, including the closed-box upper corner. -/
theorem whole_box_W_physical_head_squares (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (e : ℚ) (he : 0 < e) (heSmall : (e : ℝ) ≤ 1 / 64)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh <
      (e : ℝ) / 10)
    (hW : auxiliary S code e = physical S code e + e)
    (t : Fin 5 → ℝ) (ht : inBox (boxOfCode S code) t) :
    let lambda : ℝ := physical S code e
    2 * t 0 + 107 / 32000 ≤ lambda ∧
      t 0 + 2 * t 1 + 107 / 32000 ≤ lambda ∧
      t 0 + t 1 + 2 * t 2 + 107 / 32000 ≤ lambda := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hlevel := W_auxiliary_cast S code e hW
  obtain ⟨hfirst, hcap, _, _⟩ :=
    whole_box_W_reserves S code e he hmesh hW 0 (by positivity) t ht
  dsimp only at hfirst hcap ⊢
  dsimp [VariableEnvelope.B, VariableEnvelope.cap] at hcap
  obtain ⟨ht0Pos, ht0Max⟩ := box_coordinate_bounds S code t ht 0
  have ht1Max := (box_coordinate_bounds S code t ht 1).2
  have ht2Max := (box_coordinate_bounds S code t ht 2).2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Once the source has chosen W, the three original square tests and all
of the inherited marks pass on the actual compact box endpoints. -/
theorem whole_box_W_full_selected_prefix_gates (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (e : ℚ) (he : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh <
      (e : ℝ) / 10)
    (hW : auxiliary S code e = physical S code e + e) :
    let slots := P2OriginalLowerCompactStartCapConstructor.prefixSlots S 3 code
    strictSquareGates (physical S code e : ℝ) 0 (slots.map Slot.exponent) ∧
      strictSquareGates (physical S code e : ℝ) (selectedWord slots).sum (remainingWord slots) := by
  let t : Fin 5 → ℝ := fun i => cellUpper S mesh (code i).1
  have ht : inBox (boxOfCode S code) t := by
    obtain ⟨_, hy, _⟩ := (rescueFloor_isLeast S code).1
    intro i
    have hhi : ((boxOfCode S code).hi i : ℝ) = t i := qCellHi_cast S mesh (code i).1
    rw [← hhi]
    exact ⟨(hy i).1.trans (hy i).2, le_rfl⟩
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hlevel := W_auxiliary_cast S code e hW
  obtain ⟨hfirst, hcap, _, _⟩ :=
    whole_box_W_reserves S code e he hmesh hW 0 (by positivity) t ht
  dsimp [VariableEnvelope.B, VariableEnvelope.cap] at hcap
  obtain ⟨ht0Pos, ht0Max⟩ := box_coordinate_bounds S code t ht 0
  obtain ⟨ht1Pos, ht1Max⟩ := box_coordinate_bounds S code t ht 1
  obtain ⟨ht2Pos, ht2Max⟩ := box_coordinate_bounds S code t ht 2
  have h0 : 2 * t 0 + t 1 + t 2 + 107 / 32000 ≤ (physical S code e : ℝ) := by
    linarith
  have h1 : t 0 + 2 * t 1 + t 2 + 107 / 32000 ≤ (physical S code e : ℝ) := by
    linarith
  have h2 : t 0 + t 1 + 2 * t 2 + 107 / 32000 ≤ (physical S code e : ℝ) := by
    linarith
  refine ⟨?_, ?_⟩
  · change strictSquareGates (physical S code e : ℝ) 0 [t 0, t 1, t 2]
    simp only [strictSquareGates, zero_add, and_true]
    exact ⟨by linarith, by linarith, by linarith⟩
  · let slots (m0 m1 m2 : Bool) : List Slot := [⟨t 0, m0⟩, ⟨t 1, m1⟩, ⟨t 2, m2⟩]
    change strictSquareGates (physical S code e : ℝ)
      (selectedWord (slots (code 0).2 (code 1).2 (code 2).2)).sum
      (remainingWord (slots (code 0).2 (code 1).2 (code 2).2))
    generalize (code 0).2 = m0, (code 1).2 = m1, (code 2).2 = m2
    cases m0 <;> cases m1 <;> cases m2 <;>
      simp [slots, selectedWord, remainingWord, strictSquareGates]
    all_goals repeat' first | apply And.intro | linarith

/-- The physical cap on this W box is below the original third-prefix
envelope used by the slanted fourth-restore gate. -/
theorem W_physical_lt_restoreThirdEnvelope (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (e : ℚ) (he : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh <
      (e : ℝ) / 10)
    (hW : auxiliary S code e = physical S code e + e)
    (t lo hi : Fin 5 → ℝ) (ht : inBox (boxOfCode S code) t) (hlo : lo 2 ≤ t 2) :
    (physical S code e : ℝ) < P5OriginalRestoreThirdEnvelope.thirdBoxUpper lo hi := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hlevel := W_auxiliary_cast S code e hW
  obtain ⟨_, hcap, _, _⟩ :=
    whole_box_W_reserves S code e he hmesh hW 0 (by positivity) t ht
  have hplane : (physical S code e : ℝ) < 153 / 256 - 3 * t 2 / 8 := by
    dsimp [VariableEnvelope.B, VariableEnvelope.cap] at hcap
    linarith
  exact hplane.trans_le (P5OriginalRestoreThirdEnvelope.third_W_le_boxUpper lo hi (t 2) hlo)

/-- On the W side, the exact physical level is the existing literal third
slot W affine row buffered by `2e`. The identity is rational and uses the
same lower-start box as the native checked row. -/
theorem W_buffered_row_eq_physical (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (e : ℚ) (he : 0 < e)
    (hW : auxiliary S code e = physical S code e + e)
    (row : SelectedBranchData) (hrow : row.form = SourceForm.wSlot 2) :
    bufferedCap S code (2 * e) row = physical S code e := by
  have hside : ¬ physical S code e + e / 2 ≤ (1 + (boxOfCode S code).lo 0) / 2 := by
    intro h
    have haux : auxiliary S code e = physical S code e + e / 4 := by
      simp only [auxiliary, if_pos h]
    linarith
  have hleft : (1 + (boxOfCode S code).lo 0) / 2 < rescueFloor S code := by
    have hfail := lt_of_not_ge hside
    unfold physical at hfail
    linarith
  have hfloor : rescueFloor S code = 153/256 - 3 * (boxOfCode S code).hi 2 / 8 := by
    unfold rescueFloor at hleft ⊢
    exact max_eq_right ((lt_max_iff.mp hleft).resolve_left (lt_irrefl _)).le
  unfold bufferedCap physical
  rw [hfloor]
  simp only [SelectedBranchData.cap, hrow, SourceForm.affine]
  unfold P2OriginalLowerBufferedAffineBoxes.wholeBoxInfimum
  rw [Finset.sum_eq_single (2 : Fin 5)]
  · norm_num [P2OriginalLowerBufferedAffineBoxes.lowerVertex]
    ring
  · intro i _ hi
    simp [hi]
  · simp

/-- A literal W row that improves the incoming cap and passes the existing
historical cube check satisfies every native rank-three geometry gate. -/
theorem W_buffered_row_passes_native_geometry (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (e : ℚ) (he : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh <
      (e : ℝ) / 10)
    (hW : auxiliary S code e = physical S code e + e)
    (row : SelectedBranchData) (hrow : row.form = SourceForm.wSlot 2)
    (parent : ℝ) (hbetter : parent < (physical S code e : ℝ))
    (hhist : P2OriginalLowerCompactStartCapConstructor.historicalGate S 3 parent code) :
    P2OriginalLowerCompactStartCapConstructor.branchGates S 3 parent
      (bufferedCap S code (2 * e) row : ℝ) code := by
  rw [W_buffered_row_eq_physical S code e he hW row hrow]
  obtain ⟨t, ht, _⟩ := (rescueFloor_isLeast S code).1
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hlevel := W_auxiliary_cast S code e hW
  obtain ⟨_, hcap, _, _⟩ :=
    whole_box_W_reserves S code e he hmesh hW 0 (by positivity) t ht
  have ht2 := (box_coordinate_bounds S code t ht 2).1
  have htop : (physical S code e : ℝ) ≤ topCap := by
    dsimp [VariableEnvelope.B, VariableEnvelope.cap] at hcap
    unfold topCap
    linarith
  exact ⟨hbetter, htop, hhist, whole_box_W_full_selected_prefix_gates S code e he hmesh hW⟩

end

end ImbalancedChen.P2OriginalLowerWCover
