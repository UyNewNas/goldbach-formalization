import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-!
V4 F096: exact 48-bin projections of the frozen 17,572-cell paired mask.
The key arrays are the independently replayed exact integer projections
stored in verification/f096-additive/v4_parent_projection_keys.json.
Each projected (x,y) owns exactly the ordered third/fourth bin labels
0 <= w <= z <= y. This file certifies finite key cardinalities only;
the binding to pairRegion and the analytic parent estimates are separate.
-/
namespace ImbalancedChen.F096ParentProjectionKeys

abbrev Bin := Fin 48
abbrev XY := Bin × Bin
abbrev ParentKey := Bin × Bin × Bin × Bin

def e0ProjectionKeyList : List XY := [
  (43, 47), (44, 44), (44, 45), (44, 46), (44, 47), (45, 41), (45, 42), (45, 43), (45, 44), (45, 45), (45, 46), (45, 47), (46, 38), (46, 39), (46, 40), (46, 41), (46, 42), (46, 43), (46, 44), (46, 45), (46, 46), (46, 47), (47, 35), (47, 36), (47, 37), (47, 38), (47, 39), (47, 40), (47, 41), (47, 42), (47, 43), (47, 44), (47, 45), (47, 46), (47, 47)
]

def e1ProjectionKeyList : List XY := [
  (39, 47), (40, 45), (40, 46), (40, 47), (41, 42), (41, 43), (41, 44), (41, 45), (41, 46), (41, 47), (42, 40), (42, 41), (42, 42), (42, 43), (42, 44), (42, 45), (42, 46), (42, 47), (43, 38), (43, 39), (43, 40), (43, 41), (43, 42), (43, 43), (43, 44), (43, 45), (43, 46), (43, 47), (44, 36), (44, 37), (44, 38), (44, 39), (44, 40), (44, 41), (44, 42), (44, 43), (44, 44), (44, 45), (44, 46), (44, 47), (45, 34), (45, 35), (45, 36), (45, 37), (45, 38), (45, 39), (45, 40), (45, 41), (45, 42), (45, 43), (45, 44), (46, 32), (46, 33), (46, 34), (46, 35), (46, 36), (46, 37), (46, 38), (46, 39), (46, 40), (46, 41), (47, 30), (47, 31), (47, 32), (47, 33), (47, 34), (47, 35), (47, 36), (47, 37), (47, 38)
]

def e0ProjectionKeys : Finset XY := e0ProjectionKeyList.toFinset
def e1ProjectionKeys : Finset XY := e1ProjectionKeyList.toFinset
def sharedProjectionKeys : Finset XY := e0ProjectionKeys ∩ e1ProjectionKeys
def projectionKeys : Finset XY := e0ProjectionKeys ∪ e1ProjectionKeys

/-- The bin indices from zero through a given index, without requiring a
locally-finite-order instance for Fin 48. -/
def binsLE (i : Bin) : Finset Bin :=
  Finset.univ.filter (fun j : Bin => j.val ≤ i.val)

/-- All actual four-prefix labels over one projected first/second pair. -/
def parentsOver (xy : XY) : Finset ParentKey :=
  (binsLE xy.2).biUnion fun z =>
    (binsLE z).image fun w => (xy.1, xy.2, z, w)

def parentCount (y : Bin) : ℕ := (y.val+1)*(y.val+2)/2

def parentKeysFrom (s : Finset XY) : Finset ParentKey :=
  s.biUnion parentsOver

def e0ParentKeys : Finset ParentKey := parentKeysFrom e0ProjectionKeys
def e1ParentKeys : Finset ParentKey := parentKeysFrom e1ProjectionKeys
def sharedParentKeys : Finset ParentKey := parentKeysFrom sharedProjectionKeys
def parentKeys : Finset ParentKey := parentKeysFrom projectionKeys

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem e0_projection_count : e0ProjectionKeys.card = 35 := by decide +kernel
theorem e1_projection_count : e1ProjectionKeys.card = 70 := by decide +kernel
theorem shared_projection_count : sharedProjectionKeys.card = 17 := by decide +kernel
theorem projection_union_count : projectionKeys.card = 88 := by decide +kernel

theorem parentsOver_fst {xy : XY} {p : ParentKey}
    (hp : p ∈ parentsOver xy) : p.1 = xy.1 := by
  unfold parentsOver at hp
  obtain ⟨z, hz, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
  rfl

theorem parentsOver_snd {xy : XY} {p : ParentKey}
    (hp : p ∈ parentsOver xy) : p.2.1 = xy.2 := by
  unfold parentsOver at hp
  obtain ⟨z, hz, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
  rfl

theorem parentsOver_disjoint {xy xy' : XY} (hne : xy ≠ xy') :
    Disjoint (parentsOver xy) (parentsOver xy') := by
  apply Finset.disjoint_left.mpr
  intro p hp hp'
  have h0 := parentsOver_fst hp
  have h0' := parentsOver_fst hp'
  have h1 := parentsOver_snd hp
  have h1' := parentsOver_snd hp'
  exact hne (Prod.ext (h0.symm.trans h0') (h1.symm.trans h1'))

theorem binsLE_card (i : Bin) : (binsLE i).card = i.val + 1 := by
  fin_cases i <;> decide +kernel

theorem parentsOver_card (xy : XY) :
    (parentsOver xy).card = parentCount xy.2 := by
  unfold parentsOver
  rw [Finset.card_biUnion]
  · have he : ∀ z : Bin, ((binsLE z).image (fun w => (xy.1, xy.2, z, w))).card = z.val+1 := by
      intro z
      rw [Finset.card_image_of_injective _ (by
        intro w w' hw
        exact congrArg (fun p : ParentKey => p.2.2.2) hw)]
      exact binsLE_card z
    simp_rw [he]
    rcases xy with ⟨x0,y⟩
    simp only [Prod.snd]
    fin_cases y <;> decide +kernel
  · intro z hz z' hz' hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w', hw', he⟩ := Finset.mem_image.mp hp'
    exact hne ((congrArg (fun p : ParentKey => p.2.2.1) he).symm)

theorem parentKeysFrom_card (s : Finset XY) :
    (parentKeysFrom s).card = ∑ xy ∈ s, parentCount xy.2 := by
  unfold parentKeysFrom
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro xy hxy
    exact parentsOver_card xy
  · intro xy hxy xy' hxy' hne
    exact parentsOver_disjoint hne

theorem e0_parent_count : e0ParentKeys.card = 34405 := by
  unfold e0ParentKeys
  rw [parentKeysFrom_card]
  decide +kernel

theorem e1_parent_count : e1ParentKeys.card = 61956 := by
  unfold e1ParentKeys
  rw [parentKeysFrom_card]
  decide +kernel

theorem shared_parent_count : sharedParentKeys.card = 15724 := by
  unfold sharedParentKeys
  rw [parentKeysFrom_card]
  decide +kernel

theorem parent_union_count : parentKeys.card = 80637 := by
  unfold parentKeys
  rw [parentKeysFrom_card]
  decide +kernel

theorem parent_count_inclusion_exclusion :
    e0ParentKeys.card + e1ParentKeys.card =
      parentKeys.card + sharedParentKeys.card := by
  norm_num [e0_parent_count, e1_parent_count,
    parent_union_count, shared_parent_count]

end ImbalancedChen.F096ParentProjectionKeys
