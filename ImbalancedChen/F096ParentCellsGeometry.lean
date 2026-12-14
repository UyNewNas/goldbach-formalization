import ImbalancedChen.F096ParentProjectionKeys
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
V4 F096: geometry of the actual 48-bin four-prefix parent cells.
The parent key set is the finite 80,637-key union from the exact projection
replay. Cells are half-open, so boundary ownership is unique. This module
proves pairwise disjointness and a conditional coverage theorem: the only
mask-specific input is that the first two coordinates lie in one of the
frozen projected (x,y) keys.
-/
namespace ImbalancedChen.F096ParentCellsGeometry

open Set MeasureTheory
open ImbalancedChen.F096ParentProjectionKeys

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Coord := Fin 4 → ℝ

noncomputable section

def a : ℝ := 417 / 5000
def h : ℝ := 19 / 125
def d : ℝ := 59 / 250

def tLower (i : Bin) : ℝ := h + (d-h) * (i.val : ℝ) / 48
def tUpper (i : Bin) : ℝ := h + (d-h) * ((i.val : ℝ)+1) / 48
def uLower (i : Bin) : ℝ := a + (h-a) * (i.val : ℝ) / 48
def uUpper (i : Bin) : ℝ := a + (h-a) * ((i.val : ℝ)+1) / 48

def tBin (i : Bin) : Set ℝ := Ico (tLower i) (tUpper i)
def uBin (i : Bin) : Set ℝ := Ico (uLower i) (uUpper i)

/-- The actual four-dimensional half-open parent rectangle. -/
def parentBox (p : ParentKey) : Set Coord :=
  {x | x 0 ∈ tBin p.1 ∧
       x 1 ∈ uBin p.2.1 ∧
       x 2 ∈ uBin p.2.2.1 ∧
       x 3 ∈ uBin p.2.2.2}

def parentUnion : Set Coord := ⋃ p ∈ parentKeys, parentBox p

theorem d_gt_h : h < d := by norm_num [h,d]
theorem h_gt_a : a < h := by norm_num [a,h]

theorem t_upper_le_lower {i j : Bin} (hij : i.val < j.val) :
    tUpper i ≤ tLower j := by
  unfold tUpper tLower
  have hn : i.val + 1 ≤ j.val := by omega
  have hr : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hn
  have hc : 0 ≤ d-h := le_of_lt (sub_pos.mpr d_gt_h)
  nlinarith

theorem u_upper_le_lower {i j : Bin} (hij : i.val < j.val) :
    uUpper i ≤ uLower j := by
  unfold uUpper uLower
  have hn : i.val + 1 ≤ j.val := by omega
  have hr : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hn
  have hc : 0 ≤ h-a := le_of_lt (sub_pos.mpr h_gt_a)
  nlinarith

theorem tBin_disjoint {i j : Bin} (hij : i ≠ j) :
    Disjoint (tBin i) (tBin j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hv : i.val < j.val := by omega
    have hs := t_upper_le_lower hv
    exact (not_lt_of_ge (le_trans hs hy.1)) hx.2
  · have hv : j.val < i.val := by omega
    have hs := t_upper_le_lower hv
    exact (not_lt_of_ge (le_trans hs hx.1)) hy.2

theorem uBin_disjoint {i j : Bin} (hij : i ≠ j) :
    Disjoint (uBin i) (uBin j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hv : i.val < j.val := by omega
    have hs := u_upper_le_lower hv
    exact (not_lt_of_ge (le_trans hs hy.1)) hx.2
  · have hv : j.val < i.val := by omega
    have hs := u_upper_le_lower hv
    exact (not_lt_of_ge (le_trans hs hx.1)) hy.2

theorem parentBox_measurable (p : ParentKey) :
    MeasurableSet (parentBox p) := by
  have h0 : Measurable (fun x : Coord => x 0) := measurable_pi_apply 0
  have h1 : Measurable (fun x : Coord => x 1) := measurable_pi_apply 1
  have h2 : Measurable (fun x : Coord => x 2) := measurable_pi_apply 2
  have h3 : Measurable (fun x : Coord => x 3) := measurable_pi_apply 3
  exact (measurableSet_Ico.preimage h0).inter
    ((measurableSet_Ico.preimage h1).inter
      ((measurableSet_Ico.preimage h2).inter
        (measurableSet_Ico.preimage h3)))

theorem parentBox_disjoint {p q : ParentKey} (hpq : p ≠ q) :
    Disjoint (parentBox p) (parentBox q) := by
  have hdiff : p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1 ∨
      p.2.2.1 ≠ q.2.2.1 ∨ p.2.2.2 ≠ q.2.2.2 := by
    by_contra hn
    push_neg at hn
    apply hpq
    exact Prod.ext hn.1 (Prod.ext hn.2.1 (Prod.ext hn.2.2.1 hn.2.2.2))
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases hdiff with h0 | h1 | h2 | h3
  · exact Set.disjoint_left.mp (tBin_disjoint h0) hx.1 hy.1
  · exact Set.disjoint_left.mp (uBin_disjoint h1) hx.2.1 hy.2.1
  · exact Set.disjoint_left.mp (uBin_disjoint h2) hx.2.2.1 hy.2.2.1
  · exact Set.disjoint_left.mp (uBin_disjoint h3) hx.2.2.2 hy.2.2.2

theorem parentBoxes_pairwise_disjoint :
    Pairwise (fun p q : ParentKey => Disjoint (parentBox p) (parentBox q)) := by
  intro p q hpq
  exact parentBox_disjoint hpq

/-- The ordered bins inherit the order of their represented coordinates. -/
theorem uBin_index_monotone {x y : ℝ} {i j : Bin}
    (hx : x ∈ uBin i) (hy : y ∈ uBin j) (hxy : x < y) :
    i.val ≤ j.val := by
  by_contra hn
  have hv : j.val < i.val := by omega
  have hs := u_upper_le_lower hv
  have hle : uUpper j ≤ x := le_trans hs hx.1
  have hlt : y < uUpper j := hy.2
  linarith

/-- Every point whose first two bins are in the projected mask keys and
whose last two bins preserve the physical order belongs to one actual
parent cell. -/
theorem mem_parentUnion_of_bins
    (x : Coord) (xy : XY) (z w : Bin)
    (hxy : xy ∈ projectionKeys)
    (ht : x 0 ∈ tBin xy.1) (hu : x 1 ∈ uBin xy.2)
    (hz : x 2 ∈ uBin z) (hw : x 3 ∈ uBin w)
    (hzy : z.val ≤ xy.2.val) (hwz : w.val ≤ z.val) :
    x ∈ parentUnion := by
  let p : ParentKey := (xy.1, xy.2, z, w)
  have hzmem : z ∈ binsLE xy.2 := by
    simpa [binsLE] using hzy
  have hwmem : w ∈ binsLE z := by
    simpa [binsLE] using hwz
  have hp : p ∈ parentKeys := by
    apply Finset.mem_biUnion.mpr
    refine ⟨xy, hxy, ?_⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨z, hzmem, Finset.mem_image.mpr ⟨w, hwmem, rfl⟩⟩
  exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, ⟨ht,hu,hz,hw⟩⟩⟩

/-- The last two parent-bin indices are forced by the actual strict
ordering x₃ < x₂ < x₁; they are not independently chosen. -/
theorem mem_parentUnion_of_ordered_coordinates
    (x : Coord) (xy : XY) (z w : Bin)
    (hxy : xy ∈ projectionKeys)
    (ht : x 0 ∈ tBin xy.1) (hu : x 1 ∈ uBin xy.2)
    (hz : x 2 ∈ uBin z) (hw : x 3 ∈ uBin w)
    (h32 : x 3 < x 2) (h21 : x 2 < x 1) :
    x ∈ parentUnion := by
  have hzy := uBin_index_monotone hz hu h21
  have hwz := uBin_index_monotone hw hz h32
  exact mem_parentUnion_of_bins x xy z w hxy ht hu hz hw hzy hwz

end

end ImbalancedChen.F096ParentCellsGeometry
