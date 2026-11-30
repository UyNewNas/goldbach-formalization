import ImbalancedChen.P5OriginalU5PairMesh

/-! Finite endpoint tests for the actual affine queries used in the U5
cell lower bounds. The chosen plane uses the original max/min circuit. -/

namespace ImbalancedChen.P5OriginalU5CellAffineQueries

noncomputable section

open Set
open Part5OriginalUpsilon5CausalDictionary P5OriginalU5PairMesh

def lowerEndpoint (m : ℕ) (p : Index m) (c b d : ℝ) : ℝ :=
  c + min (b * endpoint m p.1.val) (b * endpoint m (p.1.val + 1)) +
    min (d * endpoint m p.2.val) (d * endpoint m (p.2.val + 1))

def upperEndpoint (m : ℕ) (p : Index m) (c b d : ℝ) : ℝ :=
  c + max (b * endpoint m p.1.val) (b * endpoint m (p.1.val + 1)) +
    max (d * endpoint m p.2.val) (d * endpoint m (p.2.val + 1))

private theorem mul_mem_closed_range (b : ℝ) {l u t : ℝ} (ht : t ∈ Icc l u) :
    b * t ∈ Icc (min (b * l) (b * u)) (max (b * l) (b * u)) := by
  rcases le_total 0 b with hb | hb
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left ht.1 hb),
      (mul_le_mul_of_nonneg_left ht.2 hb).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left ht.2 hb),
      (mul_le_mul_of_nonpos_left ht.1 hb).trans (le_max_left _ _)⟩

theorem affine_mem_cell_bounds {m : ℕ} {p : Index m} {x : Fin 2 → ℝ}
    (hx : x ∈ cell m p) (c b d : ℝ) :
    c + b * x 0 + d * x 1 ∈ Icc (lowerEndpoint m p c b d) (upperEndpoint m p c b d) := by
  have h₀ := mul_mem_closed_range b ⟨hx.1.1.1, hx.1.1.2.le⟩
  have h₁ := mul_mem_closed_range d ⟨hx.1.2.1, hx.1.2.2.le⟩
  exact ⟨add_le_add (add_le_add le_rfl h₀.1) h₁.1, add_le_add (add_le_add le_rfl h₀.2) h₁.2⟩

def firstCoeff : Fin 4 → ℝ := ![-1, -1 / 2, -5 / 2, -1]
def secondCoeff : Fin 4 → ℝ := ![-1 / 2, -1 / 2, -5 / 2, -1]

theorem residualAffine_eq_coeffs (j : Fin 4) (x : Fin 2 → ℝ) :
    residualAffine j x = residualOffset j + firstCoeff j * x 0 + secondCoeff j * x 1 := by
  fin_cases j <;>
    simp [residualAffine, residualOffset, residualSlope, firstCoeff, secondCoeff] <;> ring

private def rival (j : Fin 4) : Fin 4 := if j = 1 then 2 else 1

/-- A plane inside the minimum is admissible when the upper endpoint of
its difference from the competing plane is nonpositive. -/
def planeCheck {m : ℕ} (p : Index m) (j : Fin 4) : Prop :=
  j = 1 ∨ j = 2 →
    upperEndpoint m p (residualOffset j - residualOffset (rival j))
      (firstCoeff j - firstCoeff (rival j)) (secondCoeff j - secondCoeff (rival j)) ≤ 0

theorem residual_plane_le_on_cell {m : ℕ} (hm : 0 < m) {p : Index m} {j : Fin 4}
    (hcheck : planeCheck p j) {x : Fin 2 → ℝ} (hx : x ∈ cell m p) :
    residualAffine j x ≤ residual x := by
  have hmid (hj : j = 1 ∨ j = 2) : residualAffine j x ≤ residualAffine (rival j) x := by
    have h := (affine_mem_cell_bounds hx (residualOffset j - residualOffset (rival j))
      (firstCoeff j - firstCoeff (rival j)) (secondCoeff j - secondCoeff (rival j))).2.trans (hcheck hj)
    rw [residualAffine_eq_coeffs, residualAffine_eq_coeffs]
    nlinarith only [h]
  have hcube : x ∈ currentCube := (triangle_subset_closedTriangle (cell_subset_triangle hm p hx)).1
  rw [residual_eq_affine_circuit hcube]
  fin_cases j
  · exact le_max_left _ _
  · have hj : residualAffine 1 x ≤ residualAffine 2 x := by
      simpa [rival] using hmid (Or.inl rfl)
    exact (le_min le_rfl hj).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hj : residualAffine 2 x ≤ residualAffine 1 x := by
      simpa [rival] using hmid (Or.inr rfl)
    exact (le_min hj le_rfl).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The three affine query coefficients passed to the chord integral
are certified by the finite endpoint and plane comparisons. -/
theorem residual_plane_query_on_cell {m : ℕ} (hm : 0 < m) {p : Index m} {j : Fin 4}
    (hcheck : planeCheck p j) {lo hi : ℝ}
    (hlo : lo ≤ lowerEndpoint m p (residualOffset j / a) (firstCoeff j / a) (secondCoeff j / a))
    (hhi : upperEndpoint m p (residualOffset j / a) (firstCoeff j / a) (secondCoeff j / a) ≤ hi)
    {x : Fin 2 → ℝ} (hx : x ∈ cell m p) :
    residualOffset j / a + (firstCoeff j / a) * x 0 + (secondCoeff j / a) * x 1 ∈ Icc lo hi ∧
      residualOffset j / a + (firstCoeff j / a) * x 0 + (secondCoeff j / a) * x 1 ≤ argument x := by
  have h := affine_mem_cell_bounds hx
    (residualOffset j / a) (firstCoeff j / a) (secondCoeff j / a)
  refine ⟨⟨hlo.trans h.1, h.2.trans hhi⟩, ?_⟩
  have ha : 0 < a := by norm_num [a]
  calc
    _ = residualAffine j x / a := by rw [residualAffine_eq_coeffs]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (residual_plane_le_on_cell hm hcheck hx) ha.le

end

end ImbalancedChen.P5OriginalU5CellAffineQueries
