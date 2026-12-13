import ImbalancedChen.F076V4AffineWall

/-! F076.mass.domain: fixed mesh sign classification for genuine affine
pieces. Constant walls are evaluated exactly (including equality).
Only true-wall ambiguous boxes are charged to enlarged thin strips. -/
namespace ImbalancedChen.F076V4MeshSigns
open scoped BigOperators
noncomputable section

def affineValue {I : Type*} [Fintype I] (c : I → ℝ) (b : ℝ)
    (x : I → ℝ) : ℝ := b + ∑ i,c i*x i

def radius {I : Type*} [Fintype I] (c : I → ℝ) (h : ℝ) : ℝ :=
  h*(∑ i,|c i|)

theorem affine_difference_le {I : Type*} [Fintype I]
    (c x y : I → ℝ) (b h : ℝ) (hxy : ∀ i, |x i-y i|≤h) :
    |affineValue c b x-affineValue c b y|≤radius c h := by
  unfold affineValue radius
  have he : (b+∑ i,c i*x i)-(b+∑ i,c i*y i)=∑ i,c i*(x i-y i) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    ring
  rw [he]
  calc
    _ ≤ ∑ i,|c i*(x i-y i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,h*|c i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,mul_comm h]
      exact mul_le_mul_of_nonneg_left (hxy i) (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

/-- Uniform sign on boxes whose center is separated from the wall
by more than the affine oscillation radius. -/
theorem stable_positive {I : Type*} [Fintype I]
    (c x y : I → ℝ) (b h : ℝ)
    (hxy : ∀ i, |x i-y i|≤h)
    (hx : radius c h<affineValue c b x) :
    0<affineValue c b y := by
  have hd := (abs_le.mp (affine_difference_le c x y b h hxy)).2
  linarith

theorem stable_negative {I : Type*} [Fintype I]
    (c x y : I → ℝ) (b h : ℝ)
    (hxy : ∀ i, |x i-y i|≤h)
    (hx : affineValue c b x< -radius c h) :
    affineValue c b y<0 := by
  have hd := (abs_le.mp (affine_difference_le c x y b h hxy)).1
  linarith

/-- For an undecided center every point of its mesh box belongs to
a true-wall strip with twice the affine oscillation radius. -/
theorem ambiguous_box_strip {I : Type*} [Fintype I]
    (c x y : I → ℝ) (b h : ℝ)
    (hxy : ∀ i, |x i-y i|≤h)
    (hx : |affineValue c b x|≤radius c h) :
    |affineValue c b y|≤2*radius c h := by
  have he : affineValue c b y=affineValue c b x+
      (affineValue c b y-affineValue c b x) := by ring
  calc
    _ = |affineValue c b x+(affineValue c b y-affineValue c b x)| :=
      congrArg abs he
    _ ≤ |affineValue c b x|+|affineValue c b y-affineValue c b x| :=
      abs_add_le _ _
    _ ≤ radius c h+radius c h := add_le_add hx (by
      rw [abs_sub_comm]
      exact affine_difference_le c x y b h hxy)
    _ = _ := by ring

/-- Constant affine walls, including identically zero walls, are
resolved exactly, never discarded as boundary strips. -/
theorem constant_wall {I : Type*} [Fintype I]
    (c x : I → ℝ) (b : ℝ) (hc : ∀ i,c i=0) :
    affineValue c b x=b := by
  simp [affineValue,hc]

/-- Classification used by finite fixed mesh boxes. The last alternative
has a nonzero coefficient, so its thin strip is eligible for the
already checked true-wall fibre estimate. -/
theorem classify_box {I : Type*} [Fintype I]
    (c x : I → ℝ) (b h : ℝ) :
    (∀ i,c i=0) ∨ radius c h<affineValue c b x ∨
      affineValue c b x< -radius c h ∨
      ((∃ i,c i≠0) ∧ |affineValue c b x|≤radius c h) := by
  classical
  by_cases hc : ∀ i,c i=0
  · exact Or.inl hc
  · right
    by_cases hp : radius c h<affineValue c b x
    · exact Or.inl hp
    · right
      by_cases hn : affineValue c b x< -radius c h
      · exact Or.inl hn
      · exact Or.inr ⟨not_forall.mp hc,abs_le.mpr
          ⟨le_of_not_gt hn,le_of_not_gt hp⟩⟩

#print axioms affine_difference_le
#print axioms stable_positive
#print axioms stable_negative
#print axioms ambiguous_box_strip
#print axioms constant_wall
#print axioms classify_box
end
end ImbalancedChen.F076V4MeshSigns
