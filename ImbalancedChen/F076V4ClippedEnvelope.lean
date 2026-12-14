import ImbalancedChen.F076V4ClippedGrid
import ImbalancedChen.F076V4BoxEnvelope

/-! F076.mass.domain: pointwise envelope and finite-grid squeeze on the
exact clipped compact carrier (a,A]^I. The central prime sum is over
precisely the original compact tuple set; no padded-cell tuples occur. -/
namespace ImbalancedChen.F076V4ClippedEnvelope

open Filter Topology
open F076V4ClippedGrid F076V4RectangleMass F076V4UniformMesh F076V4BoxEnvelope
open scoped BigOperators
noncomputable section

def corner {I : Type*} (a A h : ℝ)
    (j : I → Fin (count a A h)) : I → ℝ :=
  fun i => right a A h (j i).val

def rectangleMass {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h : ℝ) (j : I → Fin (count a A h)) : ℝ :=
  ∑ p ∈ boxPrimes N a A h j,tupleWeight p

def rectangleLimit {I : Type*} [Fintype I] [DecidableEq I]
    (a A h : ℝ) (j : I → Fin (count a A h)) : ℝ :=
  ∏ i,Real.log (right a A h (j i).val/left a h (j i).val)

def weightedBox {I W : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h : ℝ) (j : I → Fin (count a A h))
    (c : W → I → ℝ) (b : W → ℝ) (sigma : (W → ℤ) → ℝ)
    (ell lam : ℝ) : ℝ :=
  ∑ p ∈ boxPrimes N a A h j,
    kernel c b sigma ell lam (fun i => coord N (p i))*tupleWeight p


/-- The clipped rectangle mass factors exactly into one-dimensional
reciprocal-prime masses. -/
theorem clipped_rectangle_mass_product
    {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h : ℝ) (j : I → Fin (count a A h)) :
    rectangleMass N a A h j =
      ∏ i,F076V4UniformMesh.mass N
        (left a h (j i).val) (right a A h (j i).val) := by
  unfold rectangleMass boxPrimes tupleWeight
  change (∑ p ∈ Fintype.piFinset
      (fun i => primeInterval N (left a h (j i).val)
        (right a A h (j i).val)),
      ∏ i,1/(p i:ℝ)) = _
  unfold F076V4UniformMesh.mass
  exact (Finset.prod_univ_sum
    (fun i : I => primeInterval N (left a h (j i).val)
      (right a A h (j i).val))
    (fun (_ : I) (p : ℕ) => 1/(p:ℝ))).symm

/-- Fixed clipped rectangle masses converge to the product logarithmic
measure. Every cell has strictly positive lower and upper endpoints. -/
theorem clipped_rectangle_mass_limit
    {I : Type*} [Fintype I] [DecidableEq I]
    (a A h : ℝ) (j : I → Fin (count a A h))
    (ha : 0<a) (hA : a<A) (hh : 0<h) :
    Tendsto (fun N => rectangleMass N a A h j) atTop
      (nhds (rectangleLimit a A h j)) := by
  have ht : ∀ i : I, Tendsto
      (fun N => F076V4UniformMesh.mass N
        (left a h (j i).val) (right a A h (j i).val))
      atTop (nhds (Real.log
        (right a A h (j i).val/left a h (j i).val))) := by
    intro i
    have he := cell_edges ha hA hh (j i)
    exact F076V4UniformMesh.mass_limit he.1 he.2.1
  simpa only [clipped_rectangle_mass_product,rectangleLimit] using
    (tendsto_finsetProd Finset.univ fun i _ => ht i)

/-- The product logarithmic mass is exactly the product of the
one-dimensional integrals over the clipped cell. -/
theorem clipped_rectangle_limit_integrals
    {I : Type*} [Fintype I] [DecidableEq I]
    (a A h : ℝ) (j : I → Fin (count a A h))
    (ha : 0<a) (hA : a<A) (hh : 0<h) :
    rectangleLimit a A h j =
      ∏ i,(∫ t : ℝ in left a h (j i).val..right a A h (j i).val,1/t) := by
  unfold rectangleLimit
  apply Finset.prod_congr rfl
  intro i _
  have he := cell_edges ha hA hh (j i)
  rw [integral_one_div_of_pos he.1 (he.1.trans he.2.1)]

/-- Any fixed finite collection of clipped cells has the expected
weighted logarithmic-integral limit. -/
theorem clipped_weighted_rectangles_limit
    {I : Type*} [Fintype I] [DecidableEq I]
    (a A h : ℝ) (cells : Finset (I → Fin (count a A h)))
    (w : (I → Fin (count a A h)) → ℝ)
    (ha : 0<a) (hA : a<A) (hh : 0<h) :
    Tendsto (fun N => ∑ j ∈ cells,w j*rectangleMass N a A h j)
      atTop (nhds (∑ j ∈ cells,w j*rectangleLimit a A h j)) := by
  apply tendsto_finsetSum
  intro j hj
  exact (clipped_rectangle_mass_limit a A h j ha hA hh).const_mul (w j)

theorem tupleWeight_nonneg {I : Type*} [Fintype I] (p : I → ℕ) :
    0≤tupleWeight p := by
  unfold tupleWeight
  exact Finset.prod_nonneg fun i _ => by positivity

/-- Every point of a clipped cell lies within one mesh width of its
clipped upper corner, including the shortened final cell. -/
theorem box_center_distance {I : Type*}
    (a A h : ℝ) (j : I → Fin (count a A h)) (x : I → ℝ)
    (hx : ∀ i,inCell a A h (j i).val (x i)) :
    ∀ i,|right a A h (j i).val-x i|≤h := by
  intro i
  have hl := (hx i).1
  have hr := (hx i).2
  have hwidth : right a A h (j i).val-left a h (j i).val≤h := by
    unfold right left
    have hm : min A (a+h*((j i).val:ℝ+1))≤a+h*((j i).val:ℝ+1) :=
      min_le_right _ _
    nlinarith
  have hnonneg : 0≤right a A h (j i).val-x i := sub_nonneg.mpr hr
  rw [abs_of_nonneg hnonneg]
  linarith

/-- The actual kernel is sandwiched on each exact clipped prime box
by the checked lower and upper envelope values at that cell's corner. -/
theorem clipped_weighted_box_sandwich
    {I W : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h ell lam S : ℝ)
    (j : I → Fin (count a A h))
    (c : W → I → ℝ) (b : W → ℝ) (sigma : (W → ℤ) → ℝ)
    (hN : 1<N) (hell : 0<ell)
    (hs : ∀ s,0≤sigma s ∧ sigma s≤S) :
    lowerWeight c b sigma ell lam S h (corner a A h j)*
        rectangleMass N a A h j ≤
      weightedBox N a A h j c b sigma ell lam ∧
    weightedBox N a A h j c b sigma ell lam ≤
      upperWeight c b sigma ell lam S h (corner a A h j)*
        rectangleMass N a A h j := by
  have hpoint : ∀ p ∈ boxPrimes N a A h j,
      lowerWeight c b sigma ell lam S h (corner a A h j) ≤
        kernel c b sigma ell lam (fun i => coord N (p i)) ∧
      kernel c b sigma ell lam (fun i => coord N (p i)) ≤
        upperWeight c b sigma ell lam S h (corner a A h j) := by
    intro p hp
    have hcoords : ∀ i,inCell a A h (j i).val (coord N (p i)) := by
      intro i
      have hpi := Fintype.mem_piFinset.mp hp i
      have hprime := (Finset.mem_filter.mp hpi).2
      exact ((prime_cell_iff N a A h (j i).val (p i) hN hprime).mp hpi).2
    have hxy := box_center_distance a A h j
      (fun i => coord N (p i)) hcoords
    have henv := envelope_pointwise c b sigma ell lam S h
      (fun i => coord N (p i)) (corner a A h j) hell hs
      (fun i => by simpa [corner] using (hxy i))
    exact ⟨henv.2.1,henv.2.2⟩
  unfold rectangleMass weightedBox
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_right (hpoint p hp).1 (tupleWeight_nonneg p)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_right (hpoint p hp).2 (tupleWeight_nonneg p)

/-- Sum the cellwise envelope over any finite disjoint collection of
clipped cells. -/
theorem clipped_grid_sandwich
    {I W : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h ell lam S : ℝ)
    (cells : Finset (I → Fin (count a A h)))
    (c : W → I → ℝ) (b : W → ℝ) (sigma : (W → ℤ) → ℝ)
    (hN : 1<N) (hell : 0<ell)
    (hs : ∀ s,0≤sigma s ∧ sigma s≤S) :
    (∑ j ∈ cells,lowerWeight c b sigma ell lam S h (corner a A h j)*
      rectangleMass N a A h j) ≤
      (∑ j ∈ cells,weightedBox N a A h j c b sigma ell lam) ∧
    (∑ j ∈ cells,weightedBox N a A h j c b sigma ell lam) ≤
      ∑ j ∈ cells,upperWeight c b sigma ell lam S h (corner a A h j)*
        rectangleMass N a A h j := by
  constructor
  · exact Finset.sum_le_sum fun j _ =>
      (clipped_weighted_box_sandwich N a A h ell lam S j c b sigma hN hell hs).1
  · exact Finset.sum_le_sum fun j _ =>
      (clipped_weighted_box_sandwich N a A h ell lam S j c b sigma hN hell hs).2

theorem clipped_grid_sum_eq_union
    {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h : ℝ)
    (cells : Finset (I → Fin (count a A h)))
    (f : (I → ℕ) → ℝ) (hN : 1<N) (hh : 0<h) :
    (∑ j ∈ cells,∑ p ∈ boxPrimes N a A h j,f p) =
      ∑ p ∈ gridPrimes N a A h cells,f p := by
  classical
  unfold gridPrimes
  symm
  apply Finset.sum_biUnion
  intro j _ k _ hne
  exact boxes_disjoint N a A h hN hh hne

/-- The middle sum in the finite-grid squeeze is exactly the original
kernel sum over all ordered prime tuples in the compact exponent box
(a,A]^I. This is the exact support binding missing from the padded grid. -/
theorem compact_kernel_sandwich
    {I W : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h ell lam S : ℝ)
    (c : W → I → ℝ) (b : W → ℝ) (sigma : (W → ℤ) → ℝ)
    (hN : 1<N) (ha : a<A) (hh : 0<h) (hell : 0<ell)
    (hs : ∀ s,0≤sigma s ∧ sigma s≤S) :
    (∑ j ∈ (Finset.univ : Finset (I → Fin (count a A h))),
      lowerWeight c b sigma ell lam S h (corner a A h j)*
        rectangleMass N a A h j) ≤
      (∑ p ∈ compactPrimes N a A,
        kernel c b sigma ell lam (fun i => coord N (p i))*tupleWeight p) ∧
    (∑ p ∈ compactPrimes N a A,
        kernel c b sigma ell lam (fun i => coord N (p i))*tupleWeight p) ≤
      ∑ j ∈ (Finset.univ : Finset (I → Fin (count a A h))),
        upperWeight c b sigma ell lam S h (corner a A h j)*
          rectangleMass N a A h j := by
  have hgrid := clipped_grid_sandwich N a A h ell lam S
    (Finset.univ : Finset (I → Fin (count a A h))) c b sigma hN hell hs
  have hmiddle :
      (∑ j ∈ (Finset.univ : Finset (I → Fin (count a A h))),
        weightedBox N a A h j c b sigma ell lam) =
      ∑ p ∈ compactPrimes N a A,
        kernel c b sigma ell lam (fun i => coord N (p i))*tupleWeight p := by
    unfold weightedBox
    rw [clipped_grid_sum_eq_union N a A h
      (Finset.univ : Finset (I → Fin (count a A h)))
      (fun p => kernel c b sigma ell lam (fun i => coord N (p i))*tupleWeight p)
      hN hh,
      gridPrimes_eq_compactPrimes N a A h hN ha hh]
    rfl
  exact ⟨hgrid.1.trans_eq hmiddle,
    hmiddle ▸ hgrid.2⟩

#print axioms clipped_rectangle_mass_product
#print axioms clipped_rectangle_mass_limit
#print axioms clipped_rectangle_limit_integrals
#print axioms clipped_weighted_rectangles_limit
#print axioms tupleWeight_nonneg
#print axioms clipped_weighted_box_sandwich
#print axioms clipped_grid_sandwich
#print axioms clipped_grid_sum_eq_union
#print axioms compact_kernel_sandwich
end
end ImbalancedChen.F076V4ClippedEnvelope
