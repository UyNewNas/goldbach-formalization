import ImbalancedChen.P5OriginalLowerGainThirdNumerator

/-! The constant-core cap checks of the original third-gain quadrature. -/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open Set
open P2OriginalLowerCompactStartCapConstructor (CompactStart)
open scoped Classical BigOperators

private theorem affine_le_on_interval {a b c d l r z : ℝ}
    (hz : z ∈ Icc l r) (hl : a + b * l ≤ c + d * l) (hr : a + b * r ≤ c + d * r) :
    a + b * z ≤ c + d * z := by
  by_cases h : b ≤ d
  · nlinarith only [hl, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz.1)]
  · nlinarith only [hr, mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hz.2)]

theorem lowerGainThree_mask_sum (S : CompactStart) (mask : Finset (Fin 5))
    (hm : ∀ i ∈ mask, i.val < 3) (x y z : ℝ) :
    (∑ i ∈ mask, lowerGainPoint S ![x, y, z] i) =
      (if (0 : Fin 5) ∈ mask then x else 0) +
      (if (1 : Fin 5) ∈ mask then y else 0) +
      (if (2 : Fin 5) ∈ mask then z else 0) := by
  have hf : Finset.univ.filter (fun i => i ∈ mask) = mask := by ext i; simp
  have h3 : (3 : Fin 5) ∉ mask := fun hi => by have h := hm 3 hi; norm_num at h
  have h4 : (4 : Fin 5) ∉ mask := fun hi => by have h := hm 4 hi; norm_num at h
  conv_lhs => rw [← hf, Finset.sum_filter]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two]
  change (if (0 : Fin 5) ∈ mask then x else 0) +
      ((if (1 : Fin 5) ∈ mask then y else 0) +
        ((if (2 : Fin 5) ∈ mask then z else 0) +
          ((if (3 : Fin 5) ∈ mask then _ else 0) + (if (4 : Fin 5) ∈ mask then _ else 0)))) = _
  simp only [if_neg h3, if_neg h4, add_zero, add_assoc]

/-- The endpoints of the W plane certify the entire constant-core slab. -/
theorem lowerGainThree_constantCore_W_le_ideal (S : CompactStart) {x y z a b l r : ℝ}
    (hz : z ∈ Icc l r) (hl : a + b * l ≤ 153 / 256 - 3 * l / 8)
    (hr : a + b * r ≤ 153 / 256 - 3 * r / 8) :
    a + b * z ≤ lowerGainIdealThird S ![x, y, z] := by
  have ha : a + b * z ≤ 153 / 256 + (-3 / 8) * z :=
    affine_le_on_interval hz (by linarith only [hl]) (by linarith only [hr])
  have hW := third_W_le_boxUpper (lowerGainPoint S ![x, y, z])
    (lowerGainPoint S ![x, y, z]) z (by rfl : lowerGainPoint S ![x, y, z] 2 ≤ z)
  exact (show a + b * z ≤ 153 / 256 - 3 * z / 8 by linarith only [ha]).trans hW

/-- For a fixed original mask, the increasing plane is checked at the lower
outer corner and the decreasing plane at the upper one. Each needs only
the two third-coordinate endpoints of the slab. -/
theorem lowerGainThree_constantCore_tent_le_ideal (S : CompactStart)
    (mask : Finset (Fin 5)) (hm : ∀ i ∈ mask, i.val < 3)
    {xl xr yl yr x y l r z a b : ℝ} (hx : x ∈ Icc xl xr) (hy : y ∈ Icc yl yr)
    (hz : z ∈ Icc l r)
    (hl : ∀ u ∈ ({l, r} : Set ℝ), a + b * u ≤
      (1 + ∑ i ∈ mask, lowerGainPoint S ![xl, yl, u] i) / 2)
    (hr : ∀ u ∈ ({l, r} : Set ℝ), a + b * u ≤
      57 / 64 - 3 * (∑ i ∈ mask, lowerGainPoint S ![xr, yr, u] i) / 2) :
    a + b * z ≤ lowerGainIdealThird S ![x, y, z] := by
  let low := (if (0 : Fin 5) ∈ mask then xl else 0) + (if (1 : Fin 5) ∈ mask then yl else 0)
  let high := (if (0 : Fin 5) ∈ mask then xr else 0) + (if (1 : Fin 5) ∈ mask then yr else 0)
  let slope : ℝ := if (2 : Fin 5) ∈ mask then 1 else 0
  have hsum (u v w : ℝ) : (∑ i ∈ mask, lowerGainPoint S ![u, v, w] i) =
      (if (0 : Fin 5) ∈ mask then u else 0) + (if (1 : Fin 5) ∈ mask then v else 0) + slope * w := by
    rw [lowerGainThree_mask_sum S mask hm]
    dsimp [slope]
    split_ifs <;> simp
  have hlo (u : ℝ) (hu : u ∈ ({l, r} : Set ℝ)) :
      a + b * u ≤ (1 + low) / 2 + slope / 2 * u := by
    have h := hl u hu
    rw [hsum] at h
    dsimp [low]
    linarith only [h]
  have hhi (u : ℝ) (hu : u ∈ ({l, r} : Set ℝ)) :
      a + b * u ≤ 57 / 64 - 3 * high / 2 + (-3 * slope / 2) * u := by
    have h := hr u hu
    rw [hsum] at h
    dsimp [high]
    linarith only [h]
  have hla := affine_le_on_interval hz (hlo l (by simp)) (hlo r (by simp))
  have hra := affine_le_on_interval hz (hhi l (by simp)) (hhi r (by simp))
  have hxl : (if (0 : Fin 5) ∈ mask then xl else 0) ≤ (if (0 : Fin 5) ∈ mask then x else 0) := by
    split_ifs <;> first | exact hx.1 | rfl
  have hxr : (if (0 : Fin 5) ∈ mask then x else 0) ≤ (if (0 : Fin 5) ∈ mask then xr else 0) := by
    split_ifs <;> first | exact hx.2 | rfl
  have hyl : (if (1 : Fin 5) ∈ mask then yl else 0) ≤ (if (1 : Fin 5) ∈ mask then y else 0) := by
    split_ifs <;> first | exact hy.1 | rfl
  have hyr : (if (1 : Fin 5) ∈ mask then y else 0) ≤ (if (1 : Fin 5) ∈ mask then yr else 0) := by
    split_ifs <;> first | exact hy.2 | rfl
  let p := lowerGainPoint S ![x, y, z]
  apply le_trans _ (third_tent_le_boxUpper p p p mask hm (fun _ _ => ⟨le_rfl, le_rfl⟩))
  dsimp only [p]
  rw [hsum]
  dsimp [low] at hla
  dsimp [high] at hra
  exact le_min (by linarith only [hla, hxl, hyl]) (by linarith only [hra, hxr, hyr])

end ImbalancedChen.P5OriginalRestoreThirdEnvelope
