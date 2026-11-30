import ImbalancedChen.Part5OriginalUpsilon5FloorKernel
import Mathlib.Order.Interval.Set.Union

/-!
# Adopted H248 cells on the original U5 triangle

The original U5 argument stays in 87 open grid cells and their intervening
knots. The scalar comparison applies to an antitone lower improvement.
For the P2 function `P2TableActionSourceOnly.h δ`, native Wu antitonicity
provides this monotonicity condition. Its 87 right-endpoint inequalities
remain analytic inputs.
-/

namespace ImbalancedChen.P5OriginalU5H248ActiveCells

open Set
open Part5OriginalUpsilon5CausalDictionary
open scoped BigOperators

theorem argument_window {x : Fin 2 → ℝ} (hx : x ∈ triangle) :
    argument x ∈ Icc (1360 / 417 : ℝ) (2083 / 417) := by
  obtain ⟨hu, hut, ht⟩ := mem_triangle.mp hx
  obtain ⟨hlo, hhi⟩ := residual_bounds hu hut.le ht.le
  have ha : 0 < a := by norm_num [a]
  unfold argument
  constructor
  · apply (le_div_iff₀ ha).2
    rw [show (1360 / 417 : ℝ) * a = 34 / 125 by norm_num [a]]
    exact hlo
  · apply (div_le_iff₀ ha).2
    rw [show (2083 / 417 : ℝ) * a = 2083 / 5000 by norm_num [a]]
    exact hhi

private theorem floor_grid_mono : Monotone floorGrid := by
  intro i j hij
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  unfold floorGrid
  exact add_le_add (le_refl (1 : ℝ))
    (div_le_div_of_nonneg_right hij' (by norm_num))

/-- Every open cell or knot reached by the original U5 argument lies in
the indicated part of the adopted table. -/
theorem active_floor_atom_indices {x : Fin 2 → ℝ} (hx : x ∈ triangle) {b : FloorAtom}
    (hb : argument x ∈ floorAtomSet b) :
    match b with
    | .inl i => 113 ≤ i.val ∧ i.val ≤ 199
    | .inr j => 114 ≤ j.val ∧ j.val ≤ 199 := by
  have hw := argument_window hx
  have hlo : floorGrid 113 < argument x :=
    (show floorGrid 113 < (1360 / 417 : ℝ) by norm_num [floorGrid]).trans_le hw.1
  have hhi : argument x < floorGrid 200 :=
    hw.2.trans_lt (show (2083 / 417 : ℝ) < floorGrid 200 by norm_num [floorGrid])
  cases b with
  | inl i =>
    refine ⟨?_, by omega⟩
    by_contra! hi
    have hright : argument x < floorGrid (i.val + 1) := hb.2.2
    exact (not_lt_of_ge (hright.le.trans (floor_grid_mono (show i.val + 1 ≤ 113 by omega)))) hlo
  | inr j =>
    have hj : argument x = floorGrid j.val := hb.2
    rw [hj] at hlo hhi
    constructor
    · by_contra! hjlo
      exact (not_lt_of_ge (floor_grid_mono (show j.val ≤ 113 by omega))) hlo
    · by_contra! hjhi
      exact (not_lt_of_ge (floor_grid_mono (show 200 ≤ j.val by omega))) hhi

private theorem open_cell_excludes_knot {s : ℝ} {i : Fin 200} {j : Fin 201}
    (hi : s ∈ Ioo (floorGrid i.val) (floorGrid (i.val + 1))) (hj : s = floorGrid j.val) :
    False := by
  by_cases h : j.val ≤ i.val
  · exact (not_lt_of_ge (hj.le.trans (floor_grid_mono h))) hi.1
  · exact (not_lt_of_ge ((floor_grid_mono (show i.val + 1 ≤ j.val by omega)).trans hj.ge)) hi.2

private theorem floor_atom_unique {s : ℝ} {b c : FloorAtom}
    (hb : s ∈ floorAtomSet b) (hc : s ∈ floorAtomSet c) : b = c := by
  cases b with
  | inl i =>
    cases c with
    | inl j =>
      have hle (m n : Fin 200) (hm : s ∈ Ioo (floorGrid m.val) (floorGrid (m.val + 1)))
          (hn : s ∈ Ioo (floorGrid n.val) (floorGrid (n.val + 1))) : m.val ≤ n.val := by
        by_contra! h
        exact (not_lt_of_ge (hn.2.le.trans (floor_grid_mono (show n.val + 1 ≤ m.val by omega))))
          hm.1
      exact congrArg Sum.inl (Fin.ext (le_antisymm (hle i j hb.2 hc.2) (hle j i hc.2 hb.2)))
    | inr j => exact (open_cell_excludes_knot (i := i) (j := j) hb.2 hc.2).elim
  | inr i =>
    cases c with
    | inl j => exact (open_cell_excludes_knot (i := j) (j := i) hc.2 hb.2).elim
    | inr j =>
      have hgrid : floorGrid i.val = floorGrid j.val := hb.2.symm.trans hc.2
      have hcast : (i.val : ℝ) = (j.val : ℝ) := by unfold floorGrid at hgrid; linarith only [hgrid]
      exact congrArg Sum.inr (Fin.ext (by exact_mod_cast hcast))

private theorem exists_floor_atom {s : ℝ} (hs : s ∈ Icc (2 : ℝ) 5) :
    ∃ b : FloorAtom, s ∈ floorAtomSet b := by
  have hlast : floorGrid 200 = (5 : ℝ) := by norm_num [floorGrid]
  rcases hs.2.lt_or_eq with hlt | heq
  · have hs' : s ∈ Ico (floorGrid 0) (floorGrid 200) :=
      ⟨(show floorGrid 0 ≤ (2 : ℝ) by norm_num [floorGrid]).trans hs.1,
        hlast.symm ▸ hlt⟩
    obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.mp (Ico_subset_biUnion_Ico 200 floorGrid hs')
    rcases hsi.1.lt_or_eq with hlo | heq'
    · exact ⟨.inl ⟨i, Finset.mem_range.mp hi⟩, hs, hlo, hsi.2⟩
    · exact ⟨.inr ⟨i, (Finset.mem_range.mp hi).trans (Nat.lt_succ_self 200)⟩, hs, heq'.symm⟩
  · exact ⟨.inr 200, hs, heq.trans hlast.symm⟩

private theorem adopted_floor_eq_atom {s : ℝ} {b : FloorAtom} (hb : s ∈ floorAtomSet b) :
    adoptedH248Floor s = floorAtomValue adoptedH248Numerators b := by
  classical
  unfold adoptedH248Floor floorStep
  rw [Finset.sum_eq_single b (fun c _ hcb => indicator_of_notMem
    (fun hc => hcb (floor_atom_unique hc hb)) _) (by simp), indicator_of_mem hb]

/-- A lower bound for all closed cells meeting the query interval holds
for the actual lookup, including both cells at a shared endpoint. -/
theorem le_adopted_floor_of_overlapping_closed_cells {lo hi v s : ℝ}
    (hs : s ∈ Icc (2 : ℝ) 5) (hinterval : s ∈ Icc lo hi)
    (hbound : ∀ i : Fin 200, floorGrid i.val ≤ hi → lo ≤ floorGrid (i.val + 1) →
      v ≤ floorValue adoptedH248Numerators i) :
    v ≤ adoptedH248Floor s := by
  obtain ⟨b, hb⟩ := exists_floor_atom hs
  rw [adopted_floor_eq_atom hb]
  have hcell (i : Fin 200) (hlo : floorGrid i.val ≤ s) (hhi : s ≤ floorGrid (i.val + 1)) :
      v ≤ floorValue adoptedH248Numerators i :=
    hbound i (hlo.trans hinterval.2) (hinterval.1.trans hhi)
  cases b with
  | inl i => exact hcell i hb.2.1.le hb.2.2.le
  | inr j =>
      have hj : s = floorGrid j.val := hb.2
      change v ≤ floorKnotValue adoptedH248Numerators j
      rw [floorKnotValue]
      split_ifs with hz hl
      · rw [hz] at hj
        exact hcell 0 hj.ge (hj.le.trans (floor_grid_mono (by omega)))
      · rw [hl] at hj
        exact hcell 199 ((floor_grid_mono (by omega)).trans hj.ge) hj.le
      · apply le_min
        · refine hcell ⟨j.val - 1, by omega⟩ ((floor_grid_mono (Nat.sub_le _ _)).trans hj.ge) ?_
          simpa only [show j.val - 1 + 1 = j.val by omega] using hj.le
        · exact hcell ⟨j.val, by omega⟩ hj.ge (hj.le.trans (floor_grid_mono (Nat.le_succ _)))

/-- The adopted scalar floor on the actual U5 argument is bounded by an
antitone lower improvement if the 87 active right endpoints are licensed.
The pointwise lookup retains the original minimum of the two neighbors at
every interior knot. -/
theorem adopted_floor_le_of_active_right_endpoints {h : ℝ → ℝ}
    (hanti : AntitoneOn h (Icc (2 : ℝ) 5))
    (hendpoints : ∀ i : Fin 200, 113 ≤ i.val →
      floorValue adoptedH248Numerators i ≤ h (floorGrid (i.val + 1)))
    {x : Fin 2 → ℝ} (hx : x ∈ triangle) :
    adoptedH248Floor (argument x) ≤ h (argument x) := by
  classical
  have hcell (i : Fin 200) (hi : 113 ≤ i.val)
      (hs : argument x ≤ floorGrid (i.val + 1)) :
      floorValue adoptedH248Numerators i ≤ h (argument x) := by
    have hlo : (2 : ℝ) ≤ floorGrid (i.val + 1) :=
      (show (2 : ℝ) ≤ floorGrid 113 by norm_num [floorGrid]).trans
        (floor_grid_mono (show 113 ≤ i.val + 1 by omega))
    have hhi : floorGrid (i.val + 1) ≤ (5 : ℝ) :=
      (floor_grid_mono (show i.val + 1 ≤ 200 by omega)).trans
        (show floorGrid 200 ≤ (5 : ℝ) by norm_num [floorGrid])
    exact (hendpoints i hi).trans (hanti (argument_mem hx) ⟨hlo, hhi⟩ hs)
  obtain ⟨b, hb⟩ := exists_floor_atom (argument_mem hx)
  rw [adopted_floor_eq_atom hb]
  cases b with
  | inl i =>
    have hi : 113 ≤ i.val ∧ i.val ≤ 199 := active_floor_atom_indices hx hb
    exact hcell i hi.1 hb.2.2.le
  | inr j =>
    have hj : 114 ≤ j.val ∧ j.val ≤ 199 := active_floor_atom_indices hx hb
    let i : Fin 200 := ⟨j.val, by omega⟩
    have hi : 113 ≤ i.val := by
      change 113 ≤ j.val
      omega
    have hs : argument x = floorGrid i.val := hb.2
    change floorKnotValue adoptedH248Numerators j ≤ _
    rw [floorKnotValue, dif_neg (show j.val ≠ 0 by omega), dif_neg (show j.val ≠ 200 by omega)]
    exact (min_le_right _ (floorValue adoptedH248Numerators i)).trans
      (hcell i hi (hs.le.trans (floor_grid_mono (Nat.le_succ _))))

end ImbalancedChen.P5OriginalU5H248ActiveCells
