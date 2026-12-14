import ImbalancedChen.F096ParentCellsGeometry
import ImbalancedChen.P1AdoptedE0E1Geometry

/-!
V4 F096: the finite parent family is represented by the subtype of the
exact 80,637-key projection union. This module binds the generic geometric
parent cells to one finite family and isolates the remaining mask-specific
projection theorem as an explicit hypothesis.
-/
namespace ImbalancedChen.F096ActualParentFamily

open Set MeasureTheory
open ImbalancedChen.F096ParentProjectionKeys
open ImbalancedChen.F096ParentCellsGeometry
open ImbalancedChen.Certificates.PairedV2.FullMask.P1E0E1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev ActualParent := {p : ParentKey // p ∈ parentKeys}

/-- The actual half-open parent cell indexed by its unique frozen key. -/
def cell (p : ActualParent) : Set Coord := parentBox p.1

/-- The finite union of the 80,637 actual parent cells. -/
def union : Set Coord := ⋃ p : ActualParent, cell p

/-- The deleted U11 domain uses the original full-domain walls and the
literal adopted paired-v2 mask. -/
def deletedDomain : Set Coord :=
  {x | (a : ℝ) ≤ x 3 ∧ x 3 < x 2 ∧ x 2 < x 1 ∧
    x 1 < h ∧ h ≤ x 0 ∧ x 0 < d ∧ (x 0, x 1) ∈ pairRegion}

theorem cell_measurable (p : ActualParent) : MeasurableSet (cell p) :=
  parentBox_measurable p.1

theorem cells_pairwise_disjoint :
    Pairwise (fun p q : ActualParent => Disjoint (cell p) (cell q)) := by
  intro p q hpq
  apply parentBox_disjoint
  intro h
  exact hpq (Subtype.ext h)

theorem union_eq_parentUnion : union = parentUnion := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨p.1,
      Set.mem_iUnion.mpr ⟨p.2, hp⟩⟩
  · intro hx
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hpMem, hpX⟩ := Set.mem_iUnion.mp hp
    exact Set.mem_iUnion.mpr ⟨⟨p, hpMem⟩, hpX⟩

/-- Once the first two coordinates are assigned to an actual projected
mask key and the last two coordinates to their ordinary u-bins, the
physical order forces the unique parent cell. -/
theorem deletedDomain_subset_union_of_projected_pair
    (hproj : ∀ t u : ℝ, (t,u) ∈ pairRegion →
      ∃ xy : XY, xy ∈ projectionKeys ∧
        t ∈ tBin xy.1 ∧ u ∈ uBin xy.2)
    (hz : ∀ x ∈ deletedDomain, ∃ z : Bin, x 2 ∈ uBin z)
    (hw : ∀ x ∈ deletedDomain, ∃ w : Bin, x 3 ∈ uBin w) :
    deletedDomain ⊆ union := by
  intro x hx
  obtain ⟨h3lo, h32, h21, h1hi, h0lo, h0hi, hpair⟩ := hx
  have hdel : x ∈ deletedDomain := ⟨h3lo, h32, h21, h1hi, h0lo, h0hi, hpair⟩
  obtain ⟨xy, hxy, ht, hu⟩ := hproj (x 0) (x 1) hpair
  obtain ⟨z, hzmem⟩ := hz x hdel
  obtain ⟨w, hwmem⟩ := hw x hdel
  have hparent : x ∈ parentUnion :=
    mem_parentUnion_of_ordered_coordinates x xy z w hxy ht hu hzmem hwmem h32 h21
  rw [← union_eq_parentUnion] at hparent
  exact hparent

end ImbalancedChen.F096ActualParentFamily
