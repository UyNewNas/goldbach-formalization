import ImbalancedChen.F076V4RectangleMass

/-! F076.mass.domain: pointwise checked sign-piece envelopes
summed against the actual ordered prime tuple masses. All fixed
rectangles and envelope weights are chosen independently of N. -/
namespace ImbalancedChen.F076V4EnvelopeMass
open Filter Topology
open F076V4BoxEnvelope F076V4ProductMesh F076V4RectangleMass
open scoped BigOperators
noncomputable section

def coordinates {I : Type*} (N : ℕ) (p : I → ℕ) : I → ℝ :=
  fun i => Real.log (p i:ℝ)/Real.log (N:ℝ)

def corner {I : Type*} {n : ℕ} (a h : ℝ) (j : I → Fin n) : I → ℝ :=
  fun i => upper a h (j i).val

def weightedBox {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (N : ℕ) (a h : ℝ) (j : I → Fin n) (K : (I → ℝ) → ℝ) : ℝ :=
  ∑ p ∈ boxPrimes N a h j,K (coordinates N p)*tupleWeight p

theorem weighted_box_sandwich {I W : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} (N : ℕ) (a h ell lam S : ℝ) (j : I → Fin n)
    (c : W → I → ℝ) (b : W → ℝ) (sigma : (W → ℤ) → ℝ)
    (hN : 1<N) (hell : 0<ell) (hs : ∀ s,0≤sigma s ∧ sigma s≤S) :
    lowerWeight c b sigma ell lam S h (corner a h j)*rectangleMass N a h j ≤
      weightedBox N a h j (kernel c b sigma ell lam) ∧
    weightedBox N a h j (kernel c b sigma ell lam) ≤
      upperWeight c b sigma ell lam S h (corner a h j)*rectangleMass N a h j := by
  have hpoint : ∀ p ∈ boxPrimes N a h j,
      lowerWeight c b sigma ell lam S h (corner a h j) ≤
        kernel c b sigma ell lam (coordinates N p) ∧
      kernel c b sigma ell lam (coordinates N p) ≤
        upperWeight c b sigma ell lam S h (corner a h j) := by
    intro p hp
    have hx := prime_coordinates_in_box N a h j p hN hp
    exact (envelope_pointwise c b sigma ell lam S h (coordinates N p)
      (corner a h j) hell hs (box_center_distance a h j _ hx)).2
  unfold weightedBox rectangleMass
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_right (hpoint p hp).1
      (Finset.prod_nonneg fun _ _ => by positivity)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_right (hpoint p hp).2
      (Finset.prod_nonneg fun _ _ => by positivity)

/-- Sum the actual per-cell comparison, without substituting any
limiting integral for a finite prime mass. -/
theorem grid_sandwich {I W : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} (N : ℕ) (a h ell lam S : ℝ) (cells : Finset (I → Fin n))
    (c : W → I → ℝ) (b : W → ℝ) (sigma : (W → ℤ) → ℝ)
    (hN : 1<N) (hell : 0<ell) (hs : ∀ s,0≤sigma s ∧ sigma s≤S) :
    (∑ j ∈ cells,lowerWeight c b sigma ell lam S h (corner a h j)*
      rectangleMass N a h j) ≤
      (∑ j ∈ cells,weightedBox N a h j (kernel c b sigma ell lam)) ∧
    (∑ j ∈ cells,weightedBox N a h j (kernel c b sigma ell lam)) ≤
      ∑ j ∈ cells,upperWeight c b sigma ell lam S h (corner a h j)*
        rectangleMass N a h j := by
  constructor
  · exact Finset.sum_le_sum fun j _ =>
      (weighted_box_sandwich N a h ell lam S j c b sigma hN hell hs).1
  · exact Finset.sum_le_sum fun j _ =>
      (weighted_box_sandwich N a h ell lam S j c b sigma hN hell hs).2

/-- The envelope gap has two different prices: a small uniform
oscillation charge and the mass of unresolved cells. The latter
must be controlled by the actual true-wall strips. -/
theorem grid_gap {J : Type*} (cells : Finset J) (goodCell : J → Prop)
    [DecidablePred goodCell] (lo hi m : J → ℝ) (d C : ℝ)
    (hm : ∀ j ∈ cells,0≤m j)
    (hd : 0≤d) (hgap : ∀ j ∈ cells,hi j-lo j≤
      if goodCell j then d else C) :
    (∑ j ∈ cells,hi j*m j)-(∑ j ∈ cells,lo j*m j) ≤
      d*(∑ j ∈ cells,m j)+C*(∑ j ∈ cells.filter (fun j => ¬goodCell j),m j) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ j ∈ cells,(hi j-lo j)*m j := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ j ∈ cells,(d*m j + if goodCell j then 0 else C*m j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hh := mul_le_mul_of_nonneg_right (hgap j hj) (hm j hj)
      by_cases hg : goodCell j
      · simpa [hg] using hh
      · simp only [if_neg hg] at hh ⊢
        linarith [mul_nonneg hd (hm j hj)]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.mul_sum (cells.filter (fun j => ¬goodCell j)),Finset.sum_filter]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hg : goodCell j <;> simp [hg]

#print axioms weighted_box_sandwich
#print axioms grid_sandwich
#print axioms grid_gap
end
end ImbalancedChen.F076V4EnvelopeMass
