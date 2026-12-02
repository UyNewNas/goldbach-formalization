import ImbalancedChen.P5OriginalLowerGainThirdSlab
import ImbalancedChen.P2ContinuousSieveRational

/-! A rational constant-core row supplies its credit to the full original
third gain, with either rectangular or strict diagonal outer integration. -/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open Set MeasureTheory
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff)
open P2ContinuousSieveRational (logLower log_bounds)
open OriginalThirdTriangleMomentsSourceOnly (xyWeight)
open OriginalThirdSymmetricJensenSourceOnly (finPrismEquiv finPrismEquiv_apply)
open scoped BigOperators

structure LowerGainThreeRow where
  xl : ℚ
  xr : ℚ
  yl : ℚ
  yr : ℚ
  l : ℚ
  r : ℚ
  a : ℚ
  b : ℚ
  diagonal : Bool
  mask : Option (Finset (Fin 5))

namespace LowerGainThreeRow

def oldCorner (d : LowerGainThreeRow) : ℚ := 249 / 448 - d.xl - d.yl
def newCorner (d : LowerGainThreeRow) : ℚ := d.a - d.xr - d.yr

def maskSum (M : Finset (Fin 5)) (x y z : ℚ) : ℚ :=
  (if (0 : Fin 5) ∈ M then x else 0) + (if (1 : Fin 5) ∈ M then y else 0) +
    (if (2 : Fin 5) ∈ M then z else 0)

def capEndpoint (d : LowerGainThreeRow) (z : ℚ) : Prop :=
  match d.mask with
  | none => d.a + d.b * z ≤ 153 / 256 - 3 * z / 8
  | some M => d.a + d.b * z ≤ (1 + maskSum M d.xl d.yl z) / 2 ∧
      d.a + d.b * z ≤ 57 / 64 - 3 * maskSum M d.xr d.yr z / 2

structure Valid (d : LowerGainThreeRow) (w : ℚ) : Prop where
  xl_pos : 0 < d.xl
  yl_pos : 0 < d.yl
  x_interval : d.xl ≤ d.xr
  y_interval : d.yl ≤ d.yr
  x_cutoff : d.xr ≤ w
  y_cutoff : d.yr ≤ w
  l_pos : 0 < d.l
  z_interval : d.l ≤ d.r
  z_below_y : d.r ≤ d.yl
  order : if d.diagonal then d.xl = d.yl ∧ d.xr = d.yr else d.yr ≤ d.xl
  history : d.xr + 3 * d.yr < 249 / 448
  new_pos : 0 < d.newCorner
  old_left : d.oldCorner / d.l ∈ Icc (2 : ℚ) 12
  old_right : d.oldCorner / d.r ∈ Icc (2 : ℚ) 12
  new_left : d.newCorner / d.l + d.b ∈ Icc (2 : ℚ) 12
  new_right : d.newCorner / d.r + d.b ∈ Ioc (2 : ℚ) 12
  mask_slots : ∀ M, d.mask = some M → ∀ i ∈ M, (i : Fin 5).val < 3
  cap_left : d.capEndpoint d.l
  cap_right : d.capEndpoint d.r

def outer (d : LowerGainThreeRow) : Set (ℝ × ℝ) :=
  if d.diagonal then lowerGainThreeDiagonal d.xl d.xr
  else Ioo (d.xl : ℝ) (d.xr : ℝ) ×ˢ Ioo (d.yl : ℝ) (d.yr : ℝ)

def region (d : LowerGainThreeRow) : Set (Fin 3 → ℝ) := lowerGainThreeSlab d.outer d.l d.r

theorem measurableSet_outer (d : LowerGainThreeRow) : MeasurableSet d.outer := by
  unfold outer
  split
  · exact measurableSet_lowerGainThreeDiagonal _ _
  · exact measurableSet_Ioo.prod measurableSet_Ioo

theorem measurableSet_region (d : LowerGainThreeRow) : MeasurableSet d.region :=
  measurableSet_lowerGainThreeSlab d.measurableSet_outer d.l d.r

theorem Valid.outer_bounds {d : LowerGainThreeRow} {w : ℚ} (hd : d.Valid w)
    {p : ℝ × ℝ} (hp : p ∈ d.outer) :
    p.1 ∈ Ioo (d.xl : ℝ) d.xr ∧ p.2 ∈ Ioo (d.yl : ℝ) d.yr ∧ p.2 < p.1 := by
  have h := hd.order
  by_cases hdiag : d.diagonal = true
  · rw [if_pos hdiag] at h
    rw [outer, if_pos hdiag] at hp
    exact ⟨hp.1.1, by simpa only [h.1, h.2] using hp.1.2, hp.2⟩
  · rw [if_neg hdiag] at h
    rw [outer, if_neg hdiag] at hp
    have hc : (d.yr : ℝ) ≤ (d.xl : ℝ) := by exact_mod_cast h
    exact ⟨hp.1, hp.2, hp.2.2.trans_le (hc.trans hp.1.1.le)⟩

private theorem Valid.cap_le {d : LowerGainThreeRow} {w : ℚ} (hd : d.Valid w)
    (S : CompactStart) {p : ℝ × ℝ} (hp : p ∈ d.outer) {z : ℝ} (hz : z ∈ Icc (d.l : ℝ) d.r) :
    (d.a : ℝ) + (d.b : ℝ) * z ≤ lowerGainIdealThird S ![p.1, p.2, z] := by
  obtain ⟨hx, hy, _⟩ := hd.outer_bounds hp
  have hl := hd.cap_left
  have hr := hd.cap_right
  cases hm : d.mask with
  | none =>
    simp only [capEndpoint, hm] at hl hr
    apply lowerGainThree_constantCore_W_le_ideal S hz
    · simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
        (Rat.cast_mono (K := ℝ) hl)
    · simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
        (Rat.cast_mono (K := ℝ) hr)
  | some M =>
    simp only [capEndpoint, hm] at hl hr
    have hm' := hd.mask_slots M hm
    have castMask (x y t : ℚ) :
        (∑ i ∈ M, lowerGainPoint S ![(x : ℝ), (y : ℝ), (t : ℝ)] i) = (maskSum M x y t : ℝ) := by
      rw [lowerGainThree_mask_sum S M hm']
      simp [maskSum, Rat.cast_add, apply_ite (fun q : ℚ => (q : ℝ))]
    apply lowerGainThree_constantCore_tent_le_ideal S M hm' (Ioo_subset_Icc_self hx)
      (Ioo_subset_Icc_self hy) hz
    · intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · rw [castMask]; exact_mod_cast hl.1
      · rw [Set.mem_singleton_iff.mp ht, castMask]; exact_mod_cast hr.1
    · intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · rw [castMask]
        simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
          (Rat.cast_mono (K := ℝ) hl.2)
      · rw [Set.mem_singleton_iff.mp ht, castMask]
        simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
          (Rat.cast_mono (K := ℝ) hr.2)

theorem Valid.region_subset {S : CompactStart} {d : LowerGainThreeRow}
    (hd : d.Valid (startCutoff S.start)) : d.region ⊆ lowerGainPositiveBox S 3 := by
  intro t ht
  change finPrismEquiv t ∈ d.outer ×ˢ Ioo (d.l : ℝ) d.r at ht
  rw [finPrismEquiv_apply] at ht
  obtain ⟨hx, hy, _⟩ := hd.outer_bounds ht.1
  have hx0 : (0 : ℝ) < (d.xl : ℝ) := by exact_mod_cast hd.xl_pos
  have hy0 : (0 : ℝ) < (d.yl : ℝ) := by exact_mod_cast hd.yl_pos
  have hz0 : (0 : ℝ) < (d.l : ℝ) := by exact_mod_cast hd.l_pos
  have hxw : (d.xr : ℝ) ≤ (startCutoff S.start : ℝ) := by exact_mod_cast hd.x_cutoff
  have hyw : (d.yr : ℝ) ≤ (startCutoff S.start : ℝ) := by exact_mod_cast hd.y_cutoff
  have hz_y : (d.r : ℝ) ≤ (d.yl : ℝ) := by exact_mod_cast hd.z_below_y
  have hy_le : (d.yl : ℝ) ≤ (d.yr : ℝ) := by exact_mod_cast hd.y_interval
  intro i _
  fin_cases i
  · exact ⟨hx0.trans hx.1, hx.2.trans_le hxw⟩
  · exact ⟨hy0.trans hy.1, hy.2.trans_le hyw⟩
  · exact ⟨hz0.trans ht.2.1, ht.2.2.trans_le (hz_y.trans (hy_le.trans hyw))⟩

def sliceFloor (d : LowerGainThreeRow) : ℚ :=
  lowerGainThreeCornerFloor d.oldCorner d.newCorner d.b d.l d.r

private theorem Valid.slice_le {d : LowerGainThreeRow} {w : ℚ} (hd : d.Valid w)
    (S : CompactStart) {p : ℝ × ℝ} (hp : p ∈ d.outer) :
    4 / (p.1 * p.2) * (d.sliceFloor : ℝ) ≤
      ∫ z in (d.l : ℝ)..(d.r : ℝ), lowerGainIdealThreeKernel S ![p.1, p.2, z] := by
  obtain ⟨hx, hy, ho⟩ := hd.outer_bounds hp
  have hr : (d.r : ℝ) ≤ (d.yl : ℝ) := by exact_mod_cast hd.z_below_y
  have hh : (d.xr : ℝ) + 3 * (d.yr : ℝ) < 249 / 448 := by
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_strictMono (K := ℝ) hd.history)
  have hold : (249 / 448 : ℝ) - p.1 - p.2 ≤ (d.oldCorner : ℝ) := by
    simp only [oldCorner, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]
    linarith only [hx.1, hy.1]
  have hnew : (d.newCorner : ℝ) ≤ (d.a : ℝ) - p.1 - p.2 := by
    simp only [newCorner, Rat.cast_sub]
    linarith only [hx.2, hy.2]
  apply lowerGainThreeCornerFloor_le_ideal S hd.new_pos hd.l_pos hd.z_interval
    (hr.trans_lt hy.1) ho (by linarith only [hh, hx.2, hy.2]) hold hnew
    hd.old_left hd.old_right hd.new_left hd.new_right
  intro z hz
  have hc := hd.cap_le S hp hz
  linarith only [hc]

def xLogFloor (d : LowerGainThreeRow) : ℚ := logLower 8 (d.xr / d.xl + 1)
def yLogFloor (d : LowerGainThreeRow) : ℚ := logLower 8 (d.yr / d.yl + 1)

def massFloor (d : LowerGainThreeRow) : ℚ :=
  if d.diagonal then d.xLogFloor ^ 2 / 2 else d.xLogFloor * d.yLogFloor

private theorem Valid.mass_le {d : LowerGainThreeRow} {w : ℚ} (hd : d.Valid w)
    (hx0 : 0 ≤ d.xLogFloor) (hy0 : 0 ≤ d.yLogFloor) :
    (d.massFloor : ℝ) ≤ ∫ p in d.outer, xyWeight p := by
  have hx : 2 ≤ d.xr / d.xl + 1 := by
    linarith only [(le_div_iff₀ hd.xl_pos).mpr (by simpa using hd.x_interval : 1 * d.xl ≤ d.xr)]
  have hy : 2 ≤ d.yr / d.yl + 1 := by
    linarith only [(le_div_iff₀ hd.yl_pos).mpr (by simpa using hd.y_interval : 1 * d.yl ≤ d.yr)]
  have hxl : (0 : ℝ) < (d.xl : ℝ) := by exact_mod_cast hd.xl_pos
  have hyl : (0 : ℝ) < (d.yl : ℝ) := by exact_mod_cast hd.yl_pos
  have hxr : (d.xl : ℝ) ≤ (d.xr : ℝ) := by exact_mod_cast hd.x_interval
  have hyr : (d.yl : ℝ) ≤ (d.yr : ℝ) := by exact_mod_cast hd.y_interval
  have hxL : (d.xLogFloor : ℝ) ≤ Real.log ((d.xr : ℝ) / (d.xl : ℝ)) := by
    simpa only [xLogFloor, Rat.cast_add, Rat.cast_div, Rat.cast_one, add_sub_cancel_right] using
      (log_bounds 8 _ hx).1
  have hyL : (d.yLogFloor : ℝ) ≤ Real.log ((d.yr : ℝ) / (d.yl : ℝ)) := by
    simpa only [yLogFloor, Rat.cast_add, Rat.cast_div, Rat.cast_one, add_sub_cancel_right] using
      (log_bounds 8 _ hy).1
  have hx0' : (0 : ℝ) ≤ (d.xLogFloor : ℝ) := by exact_mod_cast hx0
  have hy0' : (0 : ℝ) ≤ (d.yLogFloor : ℝ) := by exact_mod_cast hy0
  by_cases hdiag : d.diagonal = true
  · simp only [outer, massFloor, hdiag, if_true, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    rw [lowerGainThree_diagonal_mass hxl hxr]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0' hxL 2) (by norm_num)
  · simp only [outer, massFloor, if_neg hdiag, Rat.cast_mul]
    rw [lowerGainThree_rectangle_mass hxl hyl hxr hyr]
    exact mul_le_mul hxL hyL hy0' (hx0'.trans hxL)

/-- The rational row credit integrates into the original third-gain kernel. -/
theorem Valid.credit_le {S : CompactStart} {d : LowerGainThreeRow}
    (hd : d.Valid (startCutoff S.start)) (hx : 0 ≤ d.xLogFloor) (hy : 0 ≤ d.yLogFloor)
    (hf : 0 ≤ d.sliceFloor) :
    ((4 * d.sliceFloor * d.massFloor : ℚ) : ℝ) ≤ ∫ t in d.region, lowerGainIdealThreeKernel S t := by
  have hxl : (0 : ℝ) < (d.xl : ℝ) := by exact_mod_cast hd.xl_pos
  have hyl : (0 : ℝ) < (d.yl : ℝ) := by exact_mod_cast hd.yl_pos
  have hlr : (d.l : ℝ) ≤ (d.r : ℝ) := by exact_mod_cast hd.z_interval
  have hf' : (0 : ℝ) ≤ (d.sliceFloor : ℝ) := by exact_mod_cast hf
  push_cast
  refine (mul_le_mul_of_nonneg_left (hd.mass_le hx hy) (by positivity)).trans ?_
  exact lowerGainThree_slab_integral_ge S d.measurableSet_outer hxl hyl
    (fun _ hp => ⟨Ioo_subset_Icc_self (hd.outer_bounds hp).1, Ioo_subset_Icc_self (hd.outer_bounds hp).2.1⟩)
    hlr hd.region_subset (fun _ hp => hd.slice_le S hp)

/-- Interval separation used for distinct history boxes and for distinct
slabs of the same history box. Equality at an endpoint is permitted. -/
def Separate (d e : LowerGainThreeRow) : Prop :=
  d.xr ≤ e.xl ∨ e.xr ≤ d.xl ∨ d.yr ≤ e.yl ∨ e.yr ≤ d.yl ∨ d.r ≤ e.l ∨ e.r ≤ d.l

theorem Separate.disjoint {d e : LowerGainThreeRow} {w : ℚ} (h : d.Separate e)
    (hd : d.Valid w) (he : e.Valid w) : Disjoint d.region e.region := by
  apply Set.disjoint_left.mpr
  intro t hdt het
  change finPrismEquiv t ∈ d.outer ×ˢ Ioo (d.l : ℝ) d.r at hdt
  change finPrismEquiv t ∈ e.outer ×ˢ Ioo (e.l : ℝ) e.r at het
  rw [finPrismEquiv_apply] at hdt het
  obtain ⟨dx, dy, _⟩ := hd.outer_bounds hdt.1
  obtain ⟨ex, ey, _⟩ := he.outer_bounds het.1
  have noOverlap {a b c f z : ℝ} (hz : z ∈ Ioo a b) (hz' : z ∈ Ioo c f) (h : b ≤ c) : False :=
    (hz.2.trans_le h).not_ge hz'.1.le
  rcases h with h | h | h | h | h | h
  · exact noOverlap dx ex (by exact_mod_cast h)
  · exact noOverlap ex dx (by exact_mod_cast h)
  · exact noOverlap dy ey (by exact_mod_cast h)
  · exact noOverlap ey dy (by exact_mod_cast h)
  · exact noOverlap hdt.2 het.2 (by exact_mod_cast h)
  · exact noOverlap het.2 hdt.2 (by exact_mod_cast h)

/-- A finite collection of admitted rational credits bounds the manuscript
integral itself when each distinct pair is separated in a coordinate. -/
theorem sum_credit_le (S : CompactStart) {ι : Type*} (cells : Finset ι)
    (row : ι → LowerGainThreeRow)
    (hv : ∀ i ∈ cells, (row i).Valid (startCutoff S.start))
    (hx : ∀ i ∈ cells, 0 ≤ (row i).xLogFloor)
    (hy : ∀ i ∈ cells, 0 ≤ (row i).yLogFloor)
    (hf : ∀ i ∈ cells, 0 ≤ (row i).sliceFloor)
    (hs : (↑cells : Set ι).Pairwise (fun i j => (row i).Separate (row j))) :
    (∑ i ∈ cells, ((4 * (row i).sliceFloor * (row i).massFloor : ℚ) : ℝ)) ≤
      lowerGainFullThreeIntegral S := by
  exact lowerGainFullThreeIntegral_ge_disjoint S cells (fun i => (row i).region) _
    (fun i _ => (row i).measurableSet_region)
    (fun i hi j hj hij => (hs hi hj hij).disjoint (hv i hi) (hv j hj))
    (fun i hi => (hv i hi).region_subset)
    (fun i hi => (hv i hi).credit_le (hx i hi) (hy i hi) (hf i hi))

end LowerGainThreeRow
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
