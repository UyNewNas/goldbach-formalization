import ImbalancedChen.F076V4RectangleMass

/-! F076.mass.domain: disjoint union of literal ordered prime
rectangles and the finite true-wall union payment. The grid carrier
contains ordered tuples, not products B, and does not remove collisions. -/
namespace ImbalancedChen.F076V4GridUnion
open F076V4ProductMesh F076V4MeshSigns F076V4RectangleMass F076V4BoxEnvelope
open scoped BigOperators
noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def gridPrimes {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (N : ℕ) (a h : ℝ) (cells : Finset (I → Fin n)) : Finset (I → ℕ) := by
  classical
  exact cells.biUnion (boxPrimes N a h)

theorem boxes_disjoint {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (N : ℕ) (a h : ℝ) (hN : 1<N) (hh : 0<h)
    {j k : I → Fin n} (hne : j≠k) :
    Disjoint (boxPrimes N a h j) (boxPrimes N a h k) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hpk
  have hj := prime_coordinates_in_box N a h j p hN hp
  have hk := prime_coordinates_in_box N a h k p hN hpk
  apply hne
  funext i
  exact Fin.ext (cell_unique hh (hj i) (hk i))

/-- The same ordered tuple occurs in exactly one selected cell.
This equality is valid for any weight on the tuple. -/
theorem grid_sum_eq_union {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (N : ℕ) (a h : ℝ) (cells : Finset (I → Fin n)) (f : (I → ℕ) → ℝ)
    (hN : 1<N) (hh : 0<h) :
    (∑ j ∈ cells, ∑ p ∈ boxPrimes N a h j,f p) =
      ∑ p ∈ gridPrimes N a h cells,f p := by
  classical
  unfold gridPrimes
  symm
  apply Finset.sum_biUnion
  intro j _ k _ hne
  exact boxes_disjoint N a h hN hh hne

/-- An unresolved cell is paid by a particular genuine nonconstant
wall. The witness is chosen from the original finite wall type. -/
theorem unresolved_point {I W : Type*} [Fintype I] {n : ℕ}
    (c : W → I → ℝ) (b : W → ℝ) (a h : ℝ)
    (j : I → Fin n) (x : I → ℝ)
    (hx : inBox a h j x)
    (hbad : ¬good c b h (fun i => upper a h (j i).val)) :
    ∃ w : W,(∃ i,c w i≠0) ∧
      |affineValue (c w) (b w) x|≤2*radius (c w) h := by
  classical
  let y : I → ℝ := fun i => upper a h (j i).val
  have hn : ¬ ∀ w,resolved (c w) (b w) h y := hbad
  obtain ⟨w,hw⟩ := not_forall.mp hn
  rcases classify_box (c w) y (b w) h with hc | hp | hneg | hamb
  · exact (hw (Or.inl hc)).elim
  · exact (hw (Or.inr (Or.inl hp))).elim
  · exact (hw (Or.inr (Or.inr hneg))).elim
  · exact ⟨w,hamb.1,ambiguous_box_strip (c w) y x (b w) h
      (box_center_distance a h j x hx) hamb.2⟩

/-- Each bad tuple is covered by at least one wall strip, counted
only once on the left and safely overcounted on the right. -/
theorem bad_mass_le_strips {I W : Type*} [Fintype I] [DecidableEq I]
    [Fintype W] {n : ℕ} (N : ℕ) (a h : ℝ)
    (cells : Finset (I → Fin n)) (c : W → I → ℝ) (b : W → ℝ)
    (hN : 1<N) (hh : 0<h) :
    let bad := cells.filter (fun j => ¬good c b h (fun i => upper a h (j i).val))
    let strip := fun (w : W) (p : I → ℕ) =>
      (∃ i,c w i≠0) ∧
      |affineValue (c w) (b w) (fun i => Real.log (p i:ℝ)/Real.log (N:ℝ))|
        ≤2*radius (c w) h
    (∑ j ∈ bad,rectangleMass N a h j) ≤
      ∑ w : W, ∑ p ∈ (gridPrimes N a h cells).filter (strip w),tupleWeight p := by
  classical
  dsimp only
  let bad := cells.filter (fun j => ¬good c b h (fun i => upper a h (j i).val))
  let strip := fun (w : W) (p : I → ℕ) =>
    (∃ i,c w i≠0) ∧
    |affineValue (c w) (b w) (fun i => Real.log (p i:ℝ)/Real.log (N:ℝ))|
      ≤2*radius (c w) h
  change (∑ j ∈ bad,rectangleMass N a h j) ≤
    ∑ w : W, ∑ p ∈ (gridPrimes N a h cells).filter (strip w),tupleWeight p
  have hmem : ∀ p ∈ gridPrimes N a h bad,
      p ∈ gridPrimes N a h cells ∧ ∃ w : W,strip w p := by
    intro p hp
    obtain ⟨j,hj,hpj⟩ := Finset.mem_biUnion.mp hp
    have hb := Finset.mem_filter.mp hj
    refine ⟨Finset.mem_biUnion.mpr ⟨j,hb.1,hpj⟩,?_⟩
    exact unresolved_point c b a h j _
      (prime_coordinates_in_box N a h j p hN hpj) hb.2
  have hsub : gridPrimes N a h bad ⊆ gridPrimes N a h cells :=
    fun p hp => (hmem p hp).1
  have hpos : ∀ p : I → ℕ,0≤tupleWeight p :=
    fun _ => Finset.prod_nonneg fun _ _ => by positivity
  unfold rectangleMass
  rw [grid_sum_eq_union N a h bad tupleWeight hN hh]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ p ∈ gridPrimes N a h bad,
        ∑ w : W,if strip w p then tupleWeight p else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨w,hw⟩ := (hmem p hp).2
      have hn : ∀ v ∈ (Finset.univ : Finset W),
          0 ≤ (if strip v p then tupleWeight p else 0) := by
        intro v _
        by_cases hv : strip v p
        · rw [if_pos hv]
          exact hpos p
        · rw [if_neg hv]
      calc
        tupleWeight p = (if strip w p then tupleWeight p else 0) := by rw [if_pos hw]
        _ ≤ _ := Finset.single_le_sum hn (Finset.mem_univ w)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
      Finset.sum_nonneg fun w _ => by
        split
        · exact hpos p
        · exact (le_refl (0 : ℝ)))

#print axioms boxes_disjoint
#print axioms grid_sum_eq_union
#print axioms unresolved_point
#print axioms bad_mass_le_strips
end
end ImbalancedChen.F076V4GridUnion
