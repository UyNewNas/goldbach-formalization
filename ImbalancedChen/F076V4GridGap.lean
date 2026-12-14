import ImbalancedChen.F076V4GridCompact

/-! F076.mass.domain: close the finite actual-grid envelope gap using
the same fixed compact mass cap and the same true-wall bad-cell payment.
No limiting integral or manuscript label identification is smuggled in. -/
namespace ImbalancedChen.F076V4GridGap

open Filter Topology
open scoped BigOperators
noncomputable section

theorem rectangle_mass_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} (N : ℕ) (a h : ℝ) (j : I → Fin n) :
    0 ≤ F076V4RectangleMass.rectangleMass N a h j := by
  unfold F076V4RectangleMass.rectangleMass
  apply Finset.sum_nonneg
  intro p _hp
  unfold F076V4RectangleMass.tupleWeight
  exact Finset.prod_nonneg fun i _hi => by positivity

/-- The upper-minus-lower envelope on the actual finite covering grid
is paid by a small uniform oscillation term plus the already controlled
true-wall bad-cell mass. The grid and both mass payments are identical
to those in F076V4GridCompact.actual_grid_bounds. -/
theorem actual_envelope_gap_bound
    {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W]
    (c : W → I → ℝ) (b : W → ℝ) (sigma : (W → ℤ) → ℝ)
    (a A reserve ell lam S : ℝ)
    (ha : 0 < a) (hA : a < A) (hr : 0 < reserve)
    (hell : 0 < ell) (hS : 0 ≤ S) :
    ∃ h0 : ℝ, 0 < h0 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ h : ℝ, 0 < h → h ≤ h0 →
      let cells := (Finset.univ :
        Finset (I → Fin (F076V4GridCompact.meshCount a A h)))
      (∑ j ∈ cells,
        F076V4BoxEnvelope.upperWeight c b sigma ell lam S h
          (F076V4EnvelopeMass.corner a h j) *
          F076V4RectangleMass.rectangleMass N a h j) -
      (∑ j ∈ cells,
        F076V4BoxEnvelope.lowerWeight c b sigma ell lam S h
          (F076V4EnvelopeMass.corner a h j) *
          F076V4RectangleMass.rectangleMass N a h j) ≤
        2 * (S * ((Fintype.card I : ℝ) * h) / ell^2) *
          F076V4WallOuterBound.outerCap (a/2) (A+a/2) (Fintype.card I) +
        (S/ell) * reserve := by
  obtain ⟨h0, hh0, hbounds⟩ :=
    F076V4GridCompact.actual_grid_bounds c b a A reserve ha hA hr
  refine ⟨h0, hh0, ?_⟩
  filter_upwards [hbounds] with N hN
  intro h hh hle
  let cells : Finset (I → Fin (F076V4GridCompact.meshCount a A h)) :=
    Finset.univ
  let d : ℝ := 2 * (S * ((Fintype.card I : ℝ) * h) / ell^2)
  let C : ℝ := S / ell
  have hd : 0 ≤ d := by
    dsimp [d]
    positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hmass : ∀ j ∈ cells,
      0 ≤ F076V4RectangleMass.rectangleMass N a h j := by
    intro j _hj
    exact rectangle_mass_nonneg N a h j
  have hgap : ∀ j ∈ cells,
      F076V4BoxEnvelope.upperWeight c b sigma ell lam S h
          (F076V4EnvelopeMass.corner a h j) -
        F076V4BoxEnvelope.lowerWeight c b sigma ell lam S h
          (F076V4EnvelopeMass.corner a h j) ≤
        if F076V4BoxEnvelope.good c b h
            (F076V4EnvelopeMass.corner a h j) then d else C := by
    intro j _hj
    simpa [d, C] using
      F076V4BoxEnvelope.envelope_gap c b sigma ell lam S h
        (F076V4EnvelopeMass.corner a h j)
  have hgrid := F076V4EnvelopeMass.grid_gap cells
    (fun j => F076V4BoxEnvelope.good c b h
      (F076V4EnvelopeMass.corner a h j))
    (fun j => F076V4BoxEnvelope.lowerWeight c b sigma ell lam S h
      (F076V4EnvelopeMass.corner a h j))
    (fun j => F076V4BoxEnvelope.upperWeight c b sigma ell lam S h
      (F076V4EnvelopeMass.corner a h j))
    (fun j => F076V4RectangleMass.rectangleMass N a h j)
    d C hmass hd hgap
  have hmassBounds :
      (∑ j ∈ cells, F076V4RectangleMass.rectangleMass N a h j) ≤
        F076V4WallOuterBound.outerCap (a/2) (A+a/2) (Fintype.card I) ∧
      (∑ j ∈ cells.filter (fun j => ¬ F076V4BoxEnvelope.good c b h
          (F076V4EnvelopeMass.corner a h j)),
        F076V4RectangleMass.rectangleMass N a h j) ≤ reserve := by
    simpa [cells] using hN h hh hle
  calc
    _ ≤ d * (∑ j ∈ cells, F076V4RectangleMass.rectangleMass N a h j) +
        C * (∑ j ∈ cells.filter (fun j => ¬ F076V4BoxEnvelope.good c b h
          (F076V4EnvelopeMass.corner a h j)),
          F076V4RectangleMass.rectangleMass N a h j) := hgrid
    _ ≤ d * F076V4WallOuterBound.outerCap (a/2) (A+a/2)
          (Fintype.card I) + C * reserve :=
      add_le_add
        (mul_le_mul_of_nonneg_left hmassBounds.1 hd)
        (mul_le_mul_of_nonneg_left hmassBounds.2 hC)
    _ = 2 * (S * ((Fintype.card I : ℝ) * h) / ell^2) *
          F076V4WallOuterBound.outerCap (a/2) (A+a/2) (Fintype.card I) +
        (S/ell) * reserve := by rfl

#print axioms rectangle_mass_nonneg
#print axioms actual_envelope_gap_bound
end
end ImbalancedChen.F076V4GridGap
