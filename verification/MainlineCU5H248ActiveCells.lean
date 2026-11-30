import ImbalancedChen.P5OriginalU5H248ActiveCells

open Set
open ImbalancedChen
open ImbalancedChen.Part5OriginalUpsilon5CausalDictionary
open ImbalancedChen.P5OriginalU5H248ActiveCells

example {x : Fin 2 → ℝ} (hx : x ∈ triangle) :
    argument x ∈ Icc (1360 / 417 : ℝ) (2083 / 417) :=
  argument_window hx

example {x : Fin 2 → ℝ} (hx : x ∈ triangle) {b : FloorAtom}
    (hb : argument x ∈ floorAtomSet b) :
    match b with
    | .inl i => 113 ≤ i.val ∧ i.val ≤ 199
    | .inr j => 114 ≤ j.val ∧ j.val ≤ 199 :=
  active_floor_atom_indices hx hb

example {h : ℝ → ℝ} (hanti : AntitoneOn h (Icc (2 : ℝ) 5))
    (hendpoints : ∀ i : Fin 200, 113 ≤ i.val →
      floorValue adoptedH248Numerators i ≤ h (floorGrid (i.val + 1)))
    {x : Fin 2 → ℝ} (hx : x ∈ triangle) :
    adoptedH248Floor (argument x) ≤ h (argument x) :=
  adopted_floor_le_of_active_right_endpoints hanti hendpoints hx

example {lo hi v s : ℝ} (hs : s ∈ Icc (2 : ℝ) 5) (hint : s ∈ Icc lo hi)
    (hbound : ∀ i : Fin 200, floorGrid i.val ≤ hi → lo ≤ floorGrid (i.val + 1) →
      v ≤ floorValue adoptedH248Numerators i) : v ≤ adoptedH248Floor s :=
  le_adopted_floor_of_overlapping_closed_cells hs hint hbound

#print axioms argument_window
#print axioms active_floor_atom_indices
#print axioms adopted_floor_le_of_active_right_endpoints
#print axioms le_adopted_floor_of_overlapping_closed_cells
