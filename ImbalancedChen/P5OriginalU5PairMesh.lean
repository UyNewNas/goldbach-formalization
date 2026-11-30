import ImbalancedChen.P5OriginalU5H248ActiveCells
import ImbalancedChen.P5OriginalU5ResidualBoxBounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Set.Union

/-!
# Disjoint half-open mesh of the original U5 triangle

Indices are ordered by the smaller and larger prime coordinates. Off-diagonal
cells are rectangles. A diagonal cell keeps the strict order within its
single half-open square.
-/

namespace ImbalancedChen.P5OriginalU5PairMesh

open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary
open scoped BigOperators

noncomputable section

abbrev Index (m : ℕ) := Fin m × Fin m

def endpoint (m i : ℕ) : ℝ := a + (h - a) * (i : ℝ) / (m : ℝ)

def meshInterval (m : ℕ) (i : Fin m) : Set ℝ :=
  Ico (endpoint m i.val) (endpoint m (i.val + 1))

def rectangle (m : ℕ) (p : Index m) : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ meshInterval m p.1 ∧ x 1 ∈ meshInterval m p.2}

def cell (m : ℕ) (p : Index m) : Set (Fin 2 → ℝ) :=
  rectangle m p ∩ {x | x 0 < x 1}

def orderedIndices (m : ℕ) : Finset (Index m) :=
  Finset.univ.filter fun p => p.1 ≤ p.2

@[simp] theorem mem_orderedIndices {m : ℕ} {p : Index m} :
    p ∈ orderedIndices m ↔ p.1 ≤ p.2 := by
  simp [orderedIndices]

private theorem width_pos : 0 < h - a := by norm_num [a, h]

theorem endpoint_mono (m : ℕ) : Monotone (endpoint m) := by
  intro i j hij
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  unfold endpoint
  exact add_le_add (le_refl a) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hij' width_pos.le) (Nat.cast_nonneg m))

@[simp] theorem endpoint_zero (m : ℕ) : endpoint m 0 = a := by simp [endpoint]

theorem endpoint_last {m : ℕ} (hm : 0 < m) : endpoint m m = h := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold endpoint
  rw [mul_div_cancel_right₀ _ hmR]
  ring

theorem endpoint_bounds {m : ℕ} (hm : 0 < m) (i : Fin m) :
    a ≤ endpoint m i.val ∧ endpoint m i.val < endpoint m (i.val + 1) ∧
      endpoint m (i.val + 1) ≤ h := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_⟩
  · simpa only [endpoint_zero] using endpoint_mono m (Nat.zero_le i.val)
  · have hi : (i.val : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self i.val
    have hscale := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hi width_pos) hmR
    unfold endpoint
    linarith only [hscale]
  · simpa only [endpoint_last hm] using endpoint_mono m (Nat.succ_le_of_lt i.isLt)

private theorem mem_meshInterval_exists {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Ico a h) :
    ∃ i : Fin m, x ∈ meshInterval m i := by
  have hx' : x ∈ Ico (endpoint m 0) (endpoint m m) := by
    simpa only [endpoint_zero, endpoint_last hm] using hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (Ico_subset_biUnion_Ico m (endpoint m) hx')
  exact ⟨⟨i, Finset.mem_range.mp hi⟩, hxi⟩

private theorem point_lt_of_intervalIndex_lt {m : ℕ} {i j : Fin m} {x y : ℝ}
    (hij : i < j) (hi : x ∈ meshInterval m i) (hj : y ∈ meshInterval m j) : x < y :=
  hi.2.trans_le ((endpoint_mono m (Nat.succ_le_of_lt hij)).trans hj.1)

private theorem meshInterval_index_unique {m : ℕ} {i j : Fin m} {x : ℝ}
    (hi : x ∈ meshInterval m i) (hj : x ∈ meshInterval m j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (lt_irrefl x (point_lt_of_intervalIndex_lt h hi hj)).elim
  · exact h
  · exact (lt_irrefl x (point_lt_of_intervalIndex_lt h hj hi)).elim

theorem cell_eq_rectangle_of_lt {m : ℕ} {p : Index m} (hp : p.1 < p.2) :
    cell m p = rectangle m p := by
  apply Subset.antisymm inter_subset_left
  intro x hx
  exact ⟨hx, point_lt_of_intervalIndex_lt hp hx.1 hx.2⟩

theorem cell_subset_triangle {m : ℕ} (hm : 0 < m) (p : Index m) :
    cell m p ⊆ triangle := by
  intro x hx
  exact mem_triangle.mpr ⟨(endpoint_bounds hm p.1).1.trans hx.1.1.1, hx.2,
    hx.1.2.2.trans_le (endpoint_bounds hm p.2).2.2⟩

/-- The two opposite corners are valid enclosures even on a diagonal cell. -/
theorem cell_argument_bounds {m : ℕ} (hm : 0 < m) {p : Index m}
    {x : Fin 2 → ℝ} (hx : x ∈ cell m p) :
    argument x ∈ Icc
      (argument ![endpoint m (p.1.val + 1), endpoint m (p.2.val + 1)])
      (argument ![endpoint m p.1.val, endpoint m p.2.val]) := by
  have h₀ := endpoint_bounds hm p.1
  have h₁ := endpoint_bounds hm p.2
  apply argument_mem_Icc_of_coordinate_box
  · intro i _
    fin_cases i
    · exact ⟨h₀.1, h₀.2.1.le.trans h₀.2.2⟩
    · exact ⟨h₁.1, h₁.2.1.le.trans h₁.2.2⟩
  · intro i _
    fin_cases i
    · exact ⟨h₀.1.trans h₀.2.1.le, h₀.2.2⟩
    · exact ⟨h₁.1.trans h₁.2.1.le, h₁.2.2⟩
  · intro i
    fin_cases i
    · exact hx.1.1.1
    · exact hx.1.2.1
  · intro i
    fin_cases i
    · exact hx.1.1.2.le
    · exact hx.1.2.2.le

/-- A finite closed-table comparison supplies a pointwise correction
lower bound throughout the actual cell. -/
theorem le_adopted_floor_on_cell {m : ℕ} (hm : 0 < m) (p : Index m) {v : ℝ}
    (hbound : ∀ i : Fin 200,
      floorGrid i.val ≤ argument ![endpoint m p.1.val, endpoint m p.2.val] →
      argument ![endpoint m (p.1.val + 1), endpoint m (p.2.val + 1)] ≤ floorGrid (i.val + 1) →
      v ≤ floorValue adoptedH248Numerators i)
    {x : Fin 2 → ℝ} (hx : x ∈ cell m p) : v ≤ adoptedH248Floor (argument x) :=
  P5OriginalU5H248ActiveCells.le_adopted_floor_of_overlapping_closed_cells
    (argument_mem (cell_subset_triangle hm p hx)) (cell_argument_bounds hm hx) hbound

theorem cell_pairwiseDisjoint (m : ℕ) : Pairwise fun p q : Index m =>
    Disjoint (cell m p) (cell m q) := by
  intro p q hpq
  apply disjoint_left.mpr
  intro x hp hq
  exact hpq (Prod.ext (meshInterval_index_unique hp.1.1 hq.1.1)
    (meshInterval_index_unique hp.1.2 hq.1.2))

theorem measurableSet_cell (m : ℕ) (p : Index m) : MeasurableSet (cell m p) := by
  have h0 : MeasurableSet {x : Fin 2 → ℝ | x 0 ∈ meshInterval m p.1} :=
    measurableSet_Ico.preimage (continuous_apply 0).measurable
  have h1 : MeasurableSet {x : Fin 2 → ℝ | x 1 ∈ meshInterval m p.2} :=
    measurableSet_Ico.preimage (continuous_apply 1).measurable
  have horder : MeasurableSet {x : Fin 2 → ℝ | x 0 < x 1} :=
    (isOpen_lt (continuous_apply 0) (continuous_apply 1)).measurableSet
  exact (h0.inter h1).inter horder

/-- Exact partition, including all half-open grid seams in the strict triangle. -/
theorem triangle_eq_union {m : ℕ} (hm : 0 < m) :
    triangle = ⋃ p ∈ orderedIndices m, cell m p := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx0, horder, hx1⟩ := mem_triangle.mp hx
    obtain ⟨i, hi⟩ := mem_meshInterval_exists hm ⟨hx0, horder.trans hx1⟩
    obtain ⟨j, hj⟩ := mem_meshInterval_exists hm ⟨hx0.trans horder.le, hx1⟩
    have hij : i ≤ j := le_of_not_gt fun hji =>
      (not_lt_of_ge horder.le) (point_lt_of_intervalIndex_lt hji hj hi)
    exact mem_iUnion₂.mpr ⟨(i, j), mem_orderedIndices.mpr hij, ⟨⟨hi, hj⟩, horder⟩⟩
  · intro hx
    obtain ⟨p, _, hp⟩ := mem_iUnion₂.mp hx
    exact cell_subset_triangle hm p hp

theorem integral_eq_sum_cells {m : ℕ} (hm : 0 < m) {f : (Fin 2 → ℝ) → ℝ}
    (hf : IntegrableOn f triangle) :
    (∫ x in triangle, f x) = ∑ p ∈ orderedIndices m, ∫ x in cell m p, f x := by
  rw [triangle_eq_union hm]
  apply integral_biUnion_finset (orderedIndices m) (fun p _ => measurableSet_cell m p)
  · intro p _ q _ hpq
    exact cell_pairwiseDisjoint m hpq
  · intro p _
    exact hf.mono_set (cell_subset_triangle hm p)

/-- The integral in the adopted H248 harmonic limit is the sum of the very
same integrand over the pair mesh. -/
theorem adopted_integral_eq_sum_cells {m : ℕ} (hm : 0 < m) :
    (∫ x in triangle, canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i) =
      ∑ p ∈ orderedIndices m, ∫ x in cell m p,
        canonicalKernel adoptedH248Floor x * ∏ i, 1 / x i := by
  apply integral_eq_sum_cells hm
  apply integrableOn_adoptedH248Kernel.congr_fun _ measurableSet_triangle
  intro x hx
  change kernel adoptedH248Floor x * (∏ i, 1 / x i) =
    canonicalKernel adoptedH248Floor x * (∏ i, 1 / x i)
  rw [kernel_eq_canonical hx]

theorem orderedIndices_card (m : ℕ) :
    (orderedIndices m).card = ∑ j : Fin m, (j.val + 1) := by
  calc
    _ = ∑ _ ∈ orderedIndices m, (1 : ℕ) := Finset.card_eq_sum_ones _
    _ = ∑ j : Fin m, ∑ _ ∈ Finset.Iic j, (1 : ℕ) :=
      Finset.sum_finset_product_right (orderedIndices m) Finset.univ Finset.Iic
        (fun p => by simp)
    _ = _ := by simp

theorem orderedIndices_card_512 : (orderedIndices 512).card = 131328 := by
  rw [orderedIndices_card, Fin.sum_univ_eq_sum_range (fun j : ℕ => j + 1)]
  rw [Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  norm_num

end
end ImbalancedChen.P5OriginalU5PairMesh
