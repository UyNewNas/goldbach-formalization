import ImbalancedChen.P2OriginalSaving16Cell00Integral
import ImbalancedChen.AffinePrimeGates

/-!
Only the eight ORIGINAL cell00 supports occur below. Seven affine walls
separate the consecutive groups of these same original rows. Their finite
vertex inequalities are checked in the kernel, and barycentric positivity
extends them to the actual supports. Proper-wall nullity and ordinary
finite integral additivity then give the same original cell00 lower bound.

No full triangulation or coverage of the cell is asserted. The original
parsed-archive equality and the full G16 endpoint remain separate goals.
-/
namespace ImbalancedChen.P2OriginalSaving16Cell00OwnedIntegral

noncomputable section
open Set MeasureTheory
open scoped BigOperators
open P2OriginalAscendingEighthCapDictionary
open P2OriginalSaving16FourteenPhysicalAtlas
open P2OriginalSaving16CellOwnership
open P2OriginalSaving16JensenFloor
open P2OriginalSaving16Cell00Numerics
open P2OriginalSaving16Cell00Integral

/-- Untrusted integer proposals for the seven shared-face walls.
Coefficient order is constant, followed by coordinates 0 through 7.
Cut k separates every row <= k from every row > k. -/
def separator : Fin 7 → Fin 9 → ℚ := ![
  ![1499997, -1500000, -3000000, -3000000, -3000000, -3000000,
    93718000000, -93724000000, -10500000],
  ![-762807129, 3905765625, -93750, -93750, -93750, -93750,
    2928687500, -2928875000, 3905484375],
  ![-12207648439, 62492250000, 12500000, 9000000, 2000000, 2000000,
    46862500000, -46862000000, 62487750000],
  ![-12207648439, 62492250000, 10750000, 10750000, 2000000, 2000000,
    46862500000, -46862000000, 62487750000],
  ![0, 93733, -93733, -93733, 4, 4, 93725, -93724, 93724],
  ![0, 93733, -93733, -93733, 4, -4, 93733, -93724, 93724],
  ![0, 93733, -93733, -93733, 0, 0, 93733, -93724, 93724]
]

/-- These are exact rational checks on the already accepted original
vertices and row order. No disjointness statement is supplied as data. -/
theorem original_separator_checks :
    (∀ (c : Fin 7) (s : Fin 8), s.val ≤ c.val →
      ∀ k : Fin 9, evalQ (separator c) (rowVertices s k) ≤ 0) ∧
    (∀ (c : Fin 7) (s : Fin 8), c.val < s.val →
      ∀ k : Fin 9, 0 ≤ evalQ (separator c) (rowVertices s k)) ∧
    (∀ c : Fin 7, separator c 1 ≠ 0) := by
  decide +kernel

/-- The original affine row evaluator commutes with the already accepted
nine-vertex barycentric interpolation. -/
theorem evalRow_interpolate (a : Fin 9 → ℚ) (v : Fin 9 → Point) (x : Point) :
    evalRow a (Bary.pointInterpolate v x) =
      Bary.interpolate (fun k => evalRow a (v k)) x := by
  simp only [evalRow, P4AOriginalSeed7Unequal15Literal.evalAffine,
    Bary.pointInterpolate_apply]
  rw [Bary.interpolate_add, Bary.interpolate_const, Bary.interpolate_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [Bary.interpolate, Finset.mul_sum, mul_left_comm]

theorem rowSupport_eval_nonpos (s : Fin 8) (a : Fin 9 → ℚ)
    (ha : ∀ k : Fin 9, evalQ a (rowVertices s k) ≤ 0)
    {x : Point} (hx : x ∈ rowSupport s) : evalRow a x ≤ 0 := by
  obtain ⟨y, hy, rfl⟩ := hx
  change evalRow a (rowBase s + rowMap s y) ≤ 0
  rw [← Bary.vertices_interpolate (rowMap s) (rowBase s) y, evalRow_interpolate]
  apply Finset.sum_nonpos
  intro k _
  apply mul_nonpos_of_nonneg_of_nonpos (Bary.bary_nonneg hy k)
  rw [row_vertices]
  change evalRow a (Affine.realPoint (rowVertices s k)) ≤ 0
  rw [evalQ_cast]
  exact_mod_cast ha k

theorem rowSupport_eval_nonneg (s : Fin 8) (a : Fin 9 → ℚ)
    (ha : ∀ k : Fin 9, 0 ≤ evalQ a (rowVertices s k))
    {x : Point} (hx : x ∈ rowSupport s) : 0 ≤ evalRow a x := by
  obtain ⟨y, hy, rfl⟩ := hx
  change 0 ≤ evalRow a (rowBase s + rowMap s y)
  rw [← Bary.vertices_interpolate (rowMap s) (rowBase s) y, evalRow_interpolate]
  apply Finset.sum_nonneg
  intro k _
  apply mul_nonneg (Bary.bary_nonneg hy k)
  rw [row_vertices]
  change 0 ≤ evalRow a (Affine.realPoint (rowVertices s k))
  rw [evalQ_cast]
  exact_mod_cast ha k

def separatorLinear (c : Fin 7) : Point →L[ℝ] ℝ :=
  ∑ j : Fin 8, (separator c j.succ : ℝ) • ContinuousLinearMap.proj j

theorem separator_eval_eq_affine (c : Fin 7) (x : Point) :
    evalRow (separator c) x = (separator c 0 : ℝ) + separatorLinear c x := by
  simp [evalRow, P4AOriginalSeed7Unequal15Literal.evalAffine, separatorLinear]

theorem separatorLinear_ne_zero (c : Fin 7) : separatorLinear c ≠ 0 := by
  intro h
  have hc : (separator c 1 : ℝ) ≠ 0 := by
    exact_mod_cast original_separator_checks.2.2 c
  apply hc
  have he := congrArg
    (fun L : Point →L[ℝ] ℝ => L (Pi.single 0 1)) h
  simpa [separatorLinear, Pi.single_apply] using he

theorem separator_zero_volume (c : Fin 7) :
    (volume : Measure Point) {x | evalRow (separator c) x = 0} = 0 := by
  have he : {x : Point | evalRow (separator c) x = 0} =
      {x | separatorLinear c x = -(separator c 0 : ℝ)} := by
    ext x
    simp only [mem_ofPred_eq, separator_eval_eq_affine]
    constructor <;> intro hx <;> linarith
  rw [he]
  exact affinePrimeWall_volume_zero (separatorLinear c) (separatorLinear_ne_zero c) _

theorem rowSupport_null_overlap_of_lt (s t : Fin 8) (hst : s < t) :
    (volume : Measure Point) (rowSupport s ∩ rowSupport t) = 0 := by
  let c : Fin 7 := ⟨s.val, by omega⟩
  have hs : ∀ k : Fin 9, evalQ (separator c) (rowVertices s k) ≤ 0 :=
    original_separator_checks.1 c s (le_refl _)
  have ht : ∀ k : Fin 9, 0 ≤ evalQ (separator c) (rowVertices t k) :=
    original_separator_checks.2.1 c t hst
  apply measure_mono_null (t := {x : Point | evalRow (separator c) x = 0})
  · rintro x ⟨hxs, hxt⟩
    exact le_antisymm (rowSupport_eval_nonpos s (separator c) hs hxs)
      (rowSupport_eval_nonneg t (separator c) ht hxt)
  · exact separator_zero_volume c

theorem original_within_cell_null_overlap (s t : Fin 8) (hst : s ≠ t) :
    (volume : Measure Point) (rowSupport s ∩ rowSupport t) = 0 := by
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · exact rowSupport_null_overlap_of_lt s t hlt
  · simpa only [Set.inter_comm] using rowSupport_null_overlap_of_lt t s hgt

theorem rowSupport_measurable (s : Fin 8) : MeasurableSet (rowSupport s) :=
  Bary.support_measurable _ _

def overlapSet : Set Point :=
  ⋃ s : Fin 8, ⋃ t : Fin 8, if s = t then ∅ else rowSupport s ∩ rowSupport t

def exceptionalSet : Set Point := frontier (cell sourceCell) ∪ overlapSet

def ownedSupport (s : Fin 8) : Set Point := rowSupport s \ exceptionalSet

theorem overlapSet_null : (volume : Measure Point) overlapSet = 0 := by
  apply measure_iUnion_null
  intro s
  apply measure_iUnion_null
  intro t
  by_cases hst : s = t
  · simp [hst]
  · simp only [if_neg hst]
    exact original_within_cell_null_overlap s t hst

theorem exceptionalSet_null : (volume : Measure Point) exceptionalSet = 0 :=
  measure_union_null (volume_frontier_cell sourceCell) overlapSet_null

theorem exceptionalSet_measurable : MeasurableSet exceptionalSet := by
  apply isClosed_frontier.measurableSet.union
  apply MeasurableSet.iUnion
  intro s
  apply MeasurableSet.iUnion
  intro t
  by_cases hst : s = t
  · simp [hst]
  · simp only [if_neg hst]
    exact (rowSupport_measurable s).inter (rowSupport_measurable t)

theorem ownedSupport_measurable (s : Fin 8) : MeasurableSet (ownedSupport s) :=
  (rowSupport_measurable s).diff exceptionalSet_measurable

theorem ownedSupport_subset_cell (s : Fin 8) :
    ownedSupport s ⊆ cell sourceCell := by
  rintro x ⟨hx, hn⟩
  have hcl := rowSupport_subset_closure s hx
  by_contra hnot
  apply hn
  left
  exact ⟨hcl, by simpa only [(isOpen_cell sourceCell).interior_eq] using hnot⟩

theorem ownedSupport_integrable (s : Fin 8) :
    IntegrableOn sourceDensity (ownedSupport s) :=
  integrableOn_sourceDensity_region.mono_set
    ((ownedSupport_subset_cell s).trans (subset_iUnion cell sourceCell))

theorem ownedSupport_pairwise_disjoint :
    Pairwise (fun s t : Fin 8 => Disjoint (ownedSupport s) (ownedSupport t)) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  rintro x ⟨hxs, he⟩ ⟨hxt, _⟩
  apply he
  right
  apply mem_iUnion.mpr
  refine ⟨s, mem_iUnion.mpr ⟨t, ?_⟩⟩
  simpa only [if_neg hst, Set.mem_inter_iff] using And.intro hxs hxt

theorem ownedSupport_ae_eq (s : Fin 8) :
    ownedSupport s =ᵐ[volume] rowSupport s := by
  have hn : ∀ᵐ x : Point ∂volume, x ∉ exceptionalSet := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using exceptionalSet_null
  filter_upwards [hn] with x hx
  change (x ∈ rowSupport s \ exceptionalSet) = (x ∈ rowSupport s)
  apply propext
  rw [Set.mem_sdiff]
  exact and_iff_left hx

theorem ownedSupport_integral (s : Fin 8) :
    (∫ x in ownedSupport s, sourceDensity x) =
      ∫ x in rowSupport s, sourceDensity x :=
  setIntegral_congr_set (ownedSupport_ae_eq s)

def ownedUnion : Set Point := ⋃ s : Fin 8, ownedSupport s

theorem ownedUnion_subset_cell : ownedUnion ⊆ cell sourceCell := by
  intro x hx
  obtain ⟨s, hs⟩ := mem_iUnion.mp hx
  exact ownedSupport_subset_cell s hs

theorem ownedUnion_integral :
    (∫ x in ownedUnion, sourceDensity x) =
      ∑ s : Fin 8, ∫ x in rowSupport s, sourceDensity x := by
  rw [ownedUnion, integral_iUnion_fintype ownedSupport_measurable
    ownedSupport_pairwise_disjoint ownedSupport_integrable]
  simp_rw [ownedSupport_integral]

/-- Only an inner union is needed: no cell triangulation coverage or
unproved whole-cell volume equality is assumed. -/
theorem original_simplex_integral_sum_le_cell_integral :
    (∑ s : Fin 8, ∫ x in rowSupport s, sourceDensity x) ≤
      ∫ x in cell sourceCell, sourceDensity x := by
  rw [← ownedUnion_integral]
  apply setIntegral_mono_set
    (integrableOn_sourceDensity_region.mono_set (subset_iUnion cell sourceCell))
  · filter_upwards [ae_restrict_mem (isOpen_cell sourceCell).measurableSet] with x hx
    exact (sourceDensity_pos_on_region ((subset_iUnion cell sourceCell) hx)).le
  · exact Filter.Eventually.of_forall ownedUnion_subset_cell

theorem cell00_floor_le_cell_integral :
    (13236428172062120 : ℝ) / (2 : ℝ) ^ 96 ≤
      ∫ x in cell sourceCell, sourceDensity x :=
  cell00_floor_le_sum_simplex_integrals.trans
    original_simplex_integral_sum_le_cell_integral

/-- The exact original cell00 Q96 credit is now a lower bound on the
original fourteen-cell source integral. The full G16 numerator is unchanged
and is not asserted here. -/
theorem cell00_floor_le_source_integral :
    (13236428172062120 : ℝ) / (2 : ℝ) ^ 96 ≤
      ∫ x in region, sourceDensity x := by
  apply cell00_floor_le_cell_integral.trans
  apply setIntegral_mono_set integrableOn_sourceDensity_region
  · filter_upwards [ae_restrict_mem measurableSet_region] with x hx
    exact (sourceDensity_pos_on_region hx).le
  · exact Filter.Eventually.of_forall (subset_iUnion cell sourceCell)

end
end ImbalancedChen.P2OriginalSaving16Cell00OwnedIntegral

#print axioms ImbalancedChen.P2OriginalSaving16Cell00OwnedIntegral.original_separator_checks
#print axioms ImbalancedChen.P2OriginalSaving16Cell00OwnedIntegral.original_within_cell_null_overlap
#print axioms ImbalancedChen.P2OriginalSaving16Cell00OwnedIntegral.cell00_floor_le_cell_integral
#print axioms ImbalancedChen.P2OriginalSaving16Cell00OwnedIntegral.cell00_floor_le_source_integral

