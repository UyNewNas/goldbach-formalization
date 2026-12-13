import ImbalancedChen.F076V4GridUnion
import ImbalancedChen.F076V4OuterMass

/-! F076.mass.domain: literal coordinate fibres of ordered prime tuples.
The erased coordinate is replaced by 1 in the outer carrier only;
the original tuple and its weight are recovered in the inner sum. -/
namespace ImbalancedChen.F076V4WallFibre
open Filter Topology
open F076V4RectangleMass F076V4MeshSigns F076V4OuterMass
open F076V4UniformMesh
open scoped BigOperators
noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def eraseSlot {I : Type*} [DecidableEq I] (j : I) (p : I → ℕ) : I → ℕ :=
  fun i => if i=j then 1 else p i

def outerTuples {I : Type*} [Fintype I] [DecidableEq I]
    (P : Finset (I → ℕ)) (j : I) : Finset (I → ℕ) :=
  P.image (eraseSlot j)

def innerPrimes {I : Type*} [Fintype I] [DecidableEq I]
    (P : Finset (I → ℕ)) (j : I) (q : I → ℕ) : Finset ℕ :=
  (P.filter fun p => eraseSlot j p=q).image fun p => p j

theorem erase_injective_with_slot {I : Type*} [DecidableEq I]
    (j : I) {p q : I → ℕ} (he : eraseSlot j p=eraseSlot j q)
    (hj : p j=q j) : p=q := by
  funext i
  by_cases hi : i=j
  · simpa [hi] using hj
  · simpa [eraseSlot,hi] using congrFun he i

theorem tuple_weight_split {I : Type*} [Fintype I] [DecidableEq I]
    (j : I) (p : I → ℕ) :
    tupleWeight p=tupleWeight (eraseSlot j p)*(1/(p j:ℝ)) := by
  unfold tupleWeight
  have he : (∏ i ∈ Finset.univ.erase j,1/(eraseSlot j p i:ℝ)) =
      ∏ i ∈ Finset.univ.erase j,1/(p i:ℝ) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [eraseSlot,(Finset.mem_erase.mp hi).1]
  rw [← Finset.prod_erase_mul Finset.univ
    (fun i => 1/(eraseSlot j p i:ℝ)) (Finset.mem_univ j),he]
  have hu : 1/(eraseSlot j p j:ℝ)=1 := by simp [eraseSlot]
  rw [hu,mul_one]
  exact (Finset.prod_erase_mul Finset.univ (fun i => 1/(p i:ℝ))
    (Finset.mem_univ j)).symm

theorem fibre_mass_identity {I : Type*} [Fintype I] [DecidableEq I]
    (P : Finset (I → ℕ)) (j : I) :
    (∑ p ∈ P,tupleWeight p)=
      ∑ q ∈ outerTuples P j,tupleWeight q*
        (∑ r ∈ innerPrimes P j q,1/(r:ℝ)) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s:=P) (t:=outerTuples P j) (g:=eraseSlot j)
    (fun p hp => Finset.mem_image_of_mem _ hp) tupleWeight]
  apply Finset.sum_congr rfl
  intro q _
  unfold innerPrimes
  rw [Finset.sum_image]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [tuple_weight_split j p,(Finset.mem_filter.mp hp).2]
  · intro p hp r hr hpr
    exact erase_injective_with_slot j
      ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hr).2.symm) hpr

def coord {I : Type*} (N : ℕ) (p : I → ℕ) : I → ℝ :=
  fun i => Real.log (p i:ℝ)/Real.log (N:ℝ)

def offset {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (j : I) (c : I → ℝ) (b : ℝ) (q : I → ℕ) : ℝ :=
  b+∑ i ∈ Finset.univ.erase j,c i*coord N q i

theorem affine_split {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (j : I) (c : I → ℝ) (b : ℝ) (p : I → ℕ) :
    affineValue c b (coord N p)=
      c j*coord N p j+offset N j c b (eraseSlot j p) := by
  unfold affineValue offset
  have he : (∑ i ∈ Finset.univ.erase j,c i*coord N (eraseSlot j p) i)=
      ∑ i ∈ Finset.univ.erase j,c i*coord N p i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [coord,eraseSlot,(Finset.mem_erase.mp hi).1]
  rw [he,← Finset.sum_erase_add Finset.univ
    (fun i => c i*coord N p i) (Finset.mem_univ j)]
  ring

/-- Actual arbitrary finite subset of ordered prime tuples inside a
true affine strip. The only extra mass premise is the outer carrier
bound, which is supplied by a fixed Cartesian prime rectangle. -/
theorem strip_absolute {I : Type*} [Fintype I] [DecidableEq I]
    (j : I) (c : I → ℝ) (b a A C reserve : ℝ)
    (ha : 0<a) (hc : c j≠0) (hC : 0≤C) (hr : 0<reserve) :
    ∃ eta : ℝ, 0<eta ∧ ∀ᶠ N : ℕ in atTop,
      ∀ P : Finset (I → ℕ),
        (∀ p ∈ P,∀ i,(p i).Prime ∧ a≤coord N p i ∧ coord N p i≤A ∧
          (p i:ℝ)=(N:ℝ)^(coord N p i)) →
        (∀ p ∈ P,|affineValue c b (coord N p)|≤eta) →
        (∑ q ∈ outerTuples P j,tupleWeight q)≤C →
        (∑ p ∈ P,tupleWeight p)≤reserve := by
  obtain ⟨eta,heta,ht⟩ := wall_absolute (I:=I → ℕ) (a:=a) (b:=A)
    (c:=c j) (C:=C) (reserve:=reserve) ha hc hC hr
  refine ⟨eta,heta,?_⟩
  filter_upwards [ht] with N hN
  intro P hp hw houter
  rw [fibre_mass_identity P j]
  apply hN (outerTuples P j) (innerPrimes P j) tupleWeight
    (offset N j c b) (fun _ r => Real.log (r:ℝ)/Real.log (N:ℝ))
  · intro q _
    exact Finset.prod_nonneg fun _ _ => by positivity
  · exact houter
  · intro q _ r hr'
    obtain ⟨p,hp',he⟩ := Finset.mem_image.mp hr'
    obtain ⟨hP,hq⟩ := Finset.mem_filter.mp hp'
    subst r
    have hs := hp p hP j
    refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,?_⟩
    change |c j*coord N p j+offset N j c b q|≤eta
    rw [← hq,← affine_split N j c b p]
    exact hw p hP

#print axioms fibre_mass_identity
#print axioms affine_split
#print axioms strip_absolute
end
end ImbalancedChen.F076V4WallFibre
