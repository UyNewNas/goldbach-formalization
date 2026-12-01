import ImbalancedChen.P2OriginalLowerBoxAuxiliary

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
open P2OriginalLowerSelectedCapConstructor (Code)
open P2OriginalLowerBufferedAffineBoxes (inBox)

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

end

end ImbalancedChen.P2OriginalLowerWCover
