import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf

namespace ImbalancedChen.P4AOriginalCompactPartitionGeometry

noncomputable section
open Set
open OriginalThirdCompactPartitionSourceOnly
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DLeaf

/-- Only the four path bounds; every region retains the original compact gate. -/
def xyRegion (a b c d : ℝ) : Set Point :=
  compactRegion ∩ {t | (a ≤ t 0 ∧ t 0 ≤ b) ∧ (c ≤ t 1 ∧ t 1 ≤ d)}

theorem xyRegion_eq_leafRegion (R : Rect) :
    xyRegion (R.x0 : ℝ) (R.x1 : ℝ) (R.y0 : ℝ) (R.y1 : ℝ) = leafRegion R := rfl

/-- The only order normalization needed by the original path witness. -/
theorem xyRegion_normalize (a b c d : ℝ) :
    xyRegion (max a c) b c (min d b) = xyRegion a b c d := by
  ext t
  change (t ∈ compactRegion ∧ (max a c ≤ t 0 ∧ t 0 ≤ b) ∧
    (c ≤ t 1 ∧ t 1 ≤ min d b)) ↔
    (t ∈ compactRegion ∧ (a ≤ t 0 ∧ t 0 ≤ b) ∧ (c ≤ t 1 ∧ t 1 ≤ d))
  constructor
  · rintro ⟨ht, ⟨hlo, hhi⟩, ⟨hcy, hdy⟩⟩
    exact ⟨ht, ⟨(le_max_left a c).trans hlo, hhi⟩,
      ⟨hcy, hdy.trans (min_le_left d b)⟩⟩
  · rintro ⟨ht, ⟨hax, hbx⟩, ⟨hcy, hdy⟩⟩
    have hyx : t 1 ≤ t 0 := ht.1.1.2.2.2.1
    exact ⟨ht, ⟨max_le hax (hcy.trans hyx), hbx⟩,
      ⟨hcy, le_min hdy (hyx.trans hbx)⟩⟩

theorem xyRegion_x_left (a b c d q : ℝ) :
    xyRegion a (min b q) c d = xyRegion a b c d ∩ {t : Point | t 0 ≤ q} := by
  ext t
  change (t ∈ compactRegion ∧ (a ≤ t 0 ∧ t 0 ≤ min b q) ∧
    (c ≤ t 1 ∧ t 1 ≤ d)) ↔
    ((t ∈ compactRegion ∧ (a ≤ t 0 ∧ t 0 ≤ b) ∧
      (c ≤ t 1 ∧ t 1 ≤ d)) ∧ t 0 ≤ q)
  constructor
  · rintro ⟨ht, ⟨ha, hbq⟩, hy⟩
    exact ⟨⟨ht, ⟨ha, hbq.trans (min_le_left b q)⟩, hy⟩,
      hbq.trans (min_le_right b q)⟩
  · rintro ⟨⟨ht, ⟨ha, hb⟩, hy⟩, hq⟩
    exact ⟨ht, ⟨ha, le_min hb hq⟩, hy⟩

theorem xyRegion_x_right (a b c d q : ℝ) :
    xyRegion (max a q) b c d = xyRegion a b c d ∩ {t : Point | q ≤ t 0} := by
  ext t
  change (t ∈ compactRegion ∧ (max a q ≤ t 0 ∧ t 0 ≤ b) ∧
    (c ≤ t 1 ∧ t 1 ≤ d)) ↔
    ((t ∈ compactRegion ∧ (a ≤ t 0 ∧ t 0 ≤ b) ∧
      (c ≤ t 1 ∧ t 1 ≤ d)) ∧ q ≤ t 0)
  constructor
  · rintro ⟨ht, ⟨haq, hb⟩, hy⟩
    exact ⟨⟨ht, ⟨(le_max_left a q).trans haq, hb⟩, hy⟩,
      (le_max_right a q).trans haq⟩
  · rintro ⟨⟨ht, ⟨ha, hb⟩, hy⟩, hq⟩
    exact ⟨ht, ⟨max_le ha hq, hb⟩, hy⟩

theorem xyRegion_y_left (a b c d q : ℝ) :
    xyRegion a b c (min d q) = xyRegion a b c d ∩ {t : Point | t 1 ≤ q} := by
  ext t
  change (t ∈ compactRegion ∧ (a ≤ t 0 ∧ t 0 ≤ b) ∧
    (c ≤ t 1 ∧ t 1 ≤ min d q)) ↔
    ((t ∈ compactRegion ∧ (a ≤ t 0 ∧ t 0 ≤ b) ∧
      (c ≤ t 1 ∧ t 1 ≤ d)) ∧ t 1 ≤ q)
  constructor
  · rintro ⟨ht, hx, ⟨hc, hdq⟩⟩
    exact ⟨⟨ht, hx, ⟨hc, hdq.trans (min_le_left d q)⟩⟩,
      hdq.trans (min_le_right d q)⟩
  · rintro ⟨⟨ht, hx, ⟨hc, hd⟩⟩, hq⟩
    exact ⟨ht, hx, ⟨hc, le_min hd hq⟩⟩

theorem xyRegion_y_right (a b c d q : ℝ) :
    xyRegion a b (max c q) d = xyRegion a b c d ∩ {t : Point | q ≤ t 1} := by
  ext t
  change (t ∈ compactRegion ∧ (a ≤ t 0 ∧ t 0 ≤ b) ∧
    (max c q ≤ t 1 ∧ t 1 ≤ d)) ↔
    ((t ∈ compactRegion ∧ (a ≤ t 0 ∧ t 0 ≤ b) ∧
      (c ≤ t 1 ∧ t 1 ≤ d)) ∧ q ≤ t 1)
  constructor
  · rintro ⟨ht, hx, ⟨hcq, hd⟩⟩
    exact ⟨⟨ht, hx, ⟨(le_max_left c q).trans hcq, hd⟩⟩,
      (le_max_right c q).trans hcq⟩
  · rintro ⟨⟨ht, hx, ⟨hc, hd⟩⟩, hq⟩
    exact ⟨ht, hx, ⟨max_le hc hq, hd⟩⟩

theorem xyRegion_root :
    xyRegion (1 / 100) (19 / 96) (1 / 100) (19 / 96) = compactRegion := by
  ext t
  constructor
  · exact fun ht => ht.1
  · intro ht
    have hcut : (1 / 100 : ℝ) ≤ t 2 := ht.2
    have hzy : t 2 ≤ t 1 := ht.1.1.2.2.1
    have hyx : t 1 ≤ t 0 := ht.1.1.2.2.2.1
    have hxr : t 0 ≤ (19 / 96 : ℝ) := by
      simpa only [thirdPrefixRho] using ht.1.1.2.2.2.2
    exact ⟨ht, ⟨hcut.trans (hzy.trans hyx), hxr⟩,
      ⟨hcut.trans hzy, hyx.trans hxr⟩⟩

/-- Original integer coordinates, without evaluating rational gcds per tree node. -/
def coord (a : ℤ) : ℝ := (a : ℝ) / coordinateDenominator

theorem coord_mono {a b : ℤ} (h : a ≤ b) : coord a ≤ coord b := by
  exact (div_le_div_iff_of_pos_right (by norm_num [coordinateDenominator])).2
    (by exact_mod_cast h)

theorem coord_max (a b : ℤ) : coord (max a b) = max (coord a) (coord b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (coord_mono h)]
  · rw [max_eq_left h, max_eq_left (coord_mono h)]

theorem coord_min (a b : ℤ) : coord (min a b) = min (coord a) (coord b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (coord_mono h)]
  · rw [min_eq_right h, min_eq_right (coord_mono h)]

theorem coord_eq_rat (a : ℤ) :
    coord a = (((a : ℚ) / 805306368000 : ℚ) : ℝ) := by
  norm_num [coord, coordinateDenominator]

end
end ImbalancedChen.P4AOriginalCompactPartitionGeometry
