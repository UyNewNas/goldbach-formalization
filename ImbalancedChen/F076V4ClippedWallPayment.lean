import ImbalancedChen.F076V4ClippedEnvelope
import ImbalancedChen.F076V4AllWallPayment
import ImbalancedChen.F076V4GridCompact
import ImbalancedChen.F076V4EnvelopeMass

/-! F076.mass.domain: finite true-wall payment on the exact clipped
compact carrier. The ordered prime tuple union is exactly (a,A]^I;
there are no padded tuples below a or above A. -/
namespace ImbalancedChen.F076V4ClippedWallPayment

open Filter Topology
open F076V4ClippedGrid F076V4ClippedEnvelope F076V4RectangleMass
open F076V4BoxEnvelope F076V4MeshSigns F076V4WallFibre
open F076V4AllWallPayment F076V4GridCompact F076V4WallOuterBound
open MathlibNt.SieveTheory.MertensTheorem
open scoped BigOperators
noncomputable section

/-- A clipped cell which is not sign-resolved is charged to one
genuine nonconstant affine wall. -/
theorem clipped_unresolved_point
    {I W : Type*} [Fintype I]
    (c : W → I → ℝ) (b : W → ℝ)
    (a A h : ℝ) (j : I → Fin (count a A h)) (x : I → ℝ)
    (hx : ∀ i,inCell a A h (j i).val (x i))
    (hbad : ¬good c b h (corner a A h j)) :
    ∃ w : W,(∃ i,c w i≠0) ∧
      |affineValue (c w) (b w) x|≤2*radius (c w) h := by
  classical
  let y : I → ℝ := corner a A h j
  have hn : ¬∀ w,resolved (c w) (b w) h y := hbad
  obtain ⟨w,hw⟩ := not_forall.mp hn
  rcases classify_box (c w) y (b w) h with hc | hp | hneg | hamb
  · exact (hw (Or.inl hc)).elim
  · exact (hw (Or.inr (Or.inl hp))).elim
  · exact (hw (Or.inr (Or.inr hneg))).elim
  · exact ⟨w,hamb.1,ambiguous_box_strip (c w) y x (b w) h
      (fun i => by simpa [y] using
        (F076V4ClippedEnvelope.box_center_distance a A h j x hx i))
      hamb.2⟩

/-- The total reciprocal mass of bad clipped cells is bounded by the
sum of the original true-wall strips over the exact compact tuple union. -/
theorem clipped_bad_mass_le_strips
    {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W]
    (N : ℕ) (a A h : ℝ)
    (cells : Finset (I → Fin (count a A h)))
    (c : W → I → ℝ) (b : W → ℝ)
    (hN : 1<N) (hh : 0<h) :
    let bad := cells.filter (fun j => ¬good c b h (corner a A h j))
    (∑ j ∈ bad,rectangleMass N a A h j) ≤
      ∑ w : W,∑ p ∈ (gridPrimes N a A h cells).filter
        (F076V4AllWallPayment.stripTest c b N h w),tupleWeight p := by
  classical
  dsimp only
  let bad := cells.filter (fun j => ¬good c b h (corner a A h j))
  let strip := fun (w : W) (p : I → ℕ) =>
    F076V4AllWallPayment.stripTest c b N h w p
  change (∑ j ∈ bad,rectangleMass N a A h j) ≤
    ∑ w : W,∑ p ∈ (gridPrimes N a A h cells).filter (strip w),tupleWeight p
  have hmem : ∀ p ∈ gridPrimes N a A h bad,
      p∈gridPrimes N a A h cells ∧ ∃ w : W,strip w p := by
    intro p hp
    obtain ⟨j,hj,hpj⟩ := Finset.mem_biUnion.mp hp
    have hb := Finset.mem_filter.mp hj
    refine ⟨Finset.mem_biUnion.mpr ⟨j,hb.1,hpj⟩,?_⟩
    have hcoords : ∀ i,inCell a A h (j i).val (F076V4ClippedGrid.coord N (p i)) := by
      intro i
      have hpi := Fintype.mem_piFinset.mp hpj i
      have hprime := (Finset.mem_filter.mp hpi).2
      exact ((prime_cell_iff N a A h (j i).val (p i) hN hprime).mp hpi).2
    obtain ⟨w,hw,hstrip⟩ := clipped_unresolved_point c b a A h j
      (fun i => F076V4ClippedGrid.coord N (p i)) hcoords hb.2
    refine ⟨w,hw,?_⟩
    simpa [F076V4WallFibre.coord,F076V4AllWallPayment.stripTest,
      F076V4MeshSigns.affineValue,F076V4MeshSigns.radius] using hstrip
  have hsub : gridPrimes N a A h bad⊆gridPrimes N a A h cells :=
    fun p hp => (hmem p hp).1
  have hpos : ∀ p : I → ℕ,0≤tupleWeight p :=
    fun p => tupleWeight_nonneg p
  unfold rectangleMass
  rw [clipped_grid_sum_eq_union N a A h bad tupleWeight hN hh]
  calc
    _ ≤ ∑ p ∈ gridPrimes N a A h bad,
        ∑ w : W,if strip w p then tupleWeight p else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨w,hw⟩ := (hmem p hp).2
      have hnonneg : ∀ w ∈ (Finset.univ : Finset W),
          0≤(if strip w p then tupleWeight p else 0) := by
        intro v _
        by_cases hv : strip v p
        · simp [hv]
          exact hpos p
        · simp [hv]
      calc
        tupleWeight p = (if strip w p then tupleWeight p else 0) := by
          simp [hw]
        _ ≤ ∑ w : W,if strip w p then tupleWeight p else 0 :=
          Finset.single_le_sum hnonneg (Finset.mem_univ w)
    _ ≤ ∑ p ∈ gridPrimes N a A h cells,
        ∑ w : W,if strip w p then tupleWeight p else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
        Finset.sum_nonneg fun w _ => by
          by_cases hw : strip w p <;> simp [hw,hpos p])
    _ = ∑ w : W,∑ p ∈ (gridPrimes N a A h cells).filter (strip w),
        tupleWeight p := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      simp [strip,Finset.sum_filter]

/-- Uniform total and bad-cell mass bounds on the exact clipped grid. -/
theorem clipped_actual_grid_bounds
    {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W]
    (c : W → I → ℝ) (b : W → ℝ)
    (a A reserve : ℝ) (ha : 0<a) (hA : a<A) (hr : 0<reserve) :
    ∃ h0 : ℝ,0<h0 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ h : ℝ,0<h → h≤h0 →
      let cells := (Finset.univ : Finset (I → Fin (count a A h)))
      (∑ j ∈ cells,rectangleMass N a A h j)≤
        outerCap a A (Fintype.card I) ∧
      (∑ j ∈ cells.filter (fun j => ¬good c b h (corner a A h j)),
        rectangleMass N a A h j)≤reserve := by
  obtain ⟨h0,hh0,hwall⟩ :=
    finite_strip_control c b a A reserve ha hA hr
  have hmass := F076V4GridCompact.compact_tuple_mass
    (I:=I) a A ha hA
  refine ⟨h0,hh0,?_⟩
  filter_upwards [hwall,hmass,eventually_gt_atTop (1:ℕ)] with N hw hm hN
  intro h hh hle
  let cells : Finset (I → Fin (count a A h)) := Finset.univ
  have hcoord : ∀ p∈gridPrimes N a A h cells,∀ i,
      (p i).Prime ∧ a≤F076V4WallFibre.coord N p i ∧
        F076V4WallFibre.coord N p i≤A := by
    intro p hp i
    obtain ⟨j,_,hpj⟩ := Finset.mem_biUnion.mp hp
    have hpi := Fintype.mem_piFinset.mp hpj i
    have hprime := (Finset.mem_filter.mp hpi).2
    have hc := (prime_cell_iff N a A h (j i).val (p i) hN hprime).mp hpi
    have hleft : a≤left a h (j i).val := by
      unfold left
      exact le_add_of_nonneg_right (mul_nonneg hh.le (Nat.cast_nonneg _))
    have hright : right a A h (j i).val≤A := min_le_left _ _
    have hlo : a<F076V4WallFibre.coord N p i := by
      simpa [F076V4WallFibre.coord,F076V4ClippedGrid.coord] using
        hleft.trans_lt hc.2.1
    have hhi : F076V4WallFibre.coord N p i≤A := by
      simpa [F076V4WallFibre.coord,F076V4ClippedGrid.coord] using
        hc.2.2.trans hright
    exact ⟨hprime,le_of_lt hlo,hhi⟩
  have htotal : (∑ j ∈ cells,rectangleMass N a A h j)≤
      outerCap a A (Fintype.card I) := by
    have hsum := F076V4ClippedGrid.grid_sum_eq_compact N a A h
      tupleWeight hN hA hh
    have hcompact' := hm (compactPrimes N a A) (by
      intro p hp i
      have hpi := Fintype.mem_piFinset.mp hp i
      have hprime := (Finset.mem_filter.mp hpi).2
      have hc := (compact_prime_iff N a A (p i) hN hprime).mp hpi
      exact ⟨hc.1,le_of_lt hc.2.1,hc.2.2⟩)
    have hsum' : (∑ j ∈ cells,rectangleMass N a A h j) =
        ∑ p ∈ compactPrimes N a A,tupleWeight p := by
      simpa [cells,rectangleMass] using hsum
    exact hsum'.symm ▸ hcompact'
  have hbad := clipped_bad_mass_le_strips N a A h cells c b hN hh
  have hstrip := hw h hh hle (gridPrimes N a A h cells) hcoord
  constructor
  · exact htotal
  · exact hbad.trans hstrip


theorem clipped_rectangle_mass_nonneg
    {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h : ℝ) (j : I → Fin (count a A h)) :
    0≤rectangleMass N a A h j := by
  unfold rectangleMass
  apply Finset.sum_nonneg
  intro p hp
  exact tupleWeight_nonneg p

/-- Exact compact-grid envelope gap: the uniform oscillation charge
uses the total Mertens mass on [a,A], while the unresolved-cell charge
uses the actual true-wall strips on that same compact carrier. -/
theorem clipped_actual_envelope_gap_bound
    {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W]
    (c : W → I → ℝ) (b : W → ℝ) (sigma : (W → ℤ) → ℝ)
    (a A reserve ell lam S : ℝ)
    (ha : 0<a) (hA : a<A) (hr : 0<reserve)
    (hell : 0<ell) (hS : 0≤S) :
    ∃ h0 : ℝ,0<h0 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ h : ℝ,0<h → h≤h0 →
      let cells := (Finset.univ : Finset (I → Fin (count a A h)))
      (∑ j ∈ cells,
        upperWeight c b sigma ell lam S h (corner a A h j)*
          rectangleMass N a A h j) -
      (∑ j ∈ cells,
        lowerWeight c b sigma ell lam S h (corner a A h j)*
          rectangleMass N a A h j) ≤
        2*(S*((Fintype.card I:ℝ)*h)/ell^2)*
          outerCap a A (Fintype.card I)+(S/ell)*reserve := by
  obtain ⟨h0,hh0,hbounds⟩ :=
    clipped_actual_grid_bounds c b a A reserve ha hA hr
  refine ⟨h0,hh0,?_⟩
  filter_upwards [hbounds] with N hN
  intro h hh hle
  let cells : Finset (I → Fin (count a A h)) := Finset.univ
  let d : ℝ := 2*(S*((Fintype.card I:ℝ)*h)/ell^2)
  let C : ℝ := S/ell
  have hd : 0≤d := by dsimp [d]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hmass : ∀ j∈cells,0≤rectangleMass N a A h j := by
    intro j hj
    exact clipped_rectangle_mass_nonneg N a A h j
  have hgap : ∀ j∈cells,
      upperWeight c b sigma ell lam S h (corner a A h j)-
        lowerWeight c b sigma ell lam S h (corner a A h j)≤
        if good c b h (corner a A h j) then d else C := by
    intro j hj
    simpa [d,C] using
      F076V4BoxEnvelope.envelope_gap c b sigma ell lam S h (corner a A h j)
  have hmassBounds :
      (∑ j∈cells,rectangleMass N a A h j)≤outerCap a A (Fintype.card I) ∧
      (∑ j∈cells.filter (fun j => ¬good c b h (corner a A h j)),
        rectangleMass N a A h j)≤reserve := by
    simpa [cells] using hN h hh hle
  have hgrid := F076V4EnvelopeMass.grid_gap cells
    (fun j => good c b h (corner a A h j))
    (fun j => lowerWeight c b sigma ell lam S h (corner a A h j))
    (fun j => upperWeight c b sigma ell lam S h (corner a A h j))
    (fun j => rectangleMass N a A h j) d C hmass hd hgap
  calc
    _ ≤ d*(∑ j∈cells,rectangleMass N a A h j)+
        C*(∑ j∈cells.filter (fun j => ¬good c b h (corner a A h j)),
          rectangleMass N a A h j) := hgrid
    _ ≤ d*outerCap a A (Fintype.card I)+C*reserve :=
      add_le_add
        (mul_le_mul_of_nonneg_left hmassBounds.1 hd)
        (mul_le_mul_of_nonneg_left hmassBounds.2 hC)
    _ = 2*(S*((Fintype.card I:ℝ)*h)/ell^2)*
        outerCap a A (Fintype.card I)+(S/ell)*reserve := by rfl

/-- For every tolerance, first choose the true-wall reserve and then
shrink the mesh. The exact clipped compact carrier has arbitrarily
small total envelope gap. -/
theorem clipped_actual_envelope_gap_small
    {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W]
    (c : W → I → ℝ) (b : W → ℝ) (sigma : (W → ℤ) → ℝ)
    (a A ell lam S eps : ℝ)
    (ha : 0<a) (hA : a<A) (hell : 0<ell)
    (hS : 0≤S) (heps : 0<eps) :
    ∃ reserve h0 : ℝ,0<reserve ∧ 0<h0 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ h : ℝ,0<h → h≤h0 →
      let cells := (Finset.univ : Finset (I → Fin (count a A h)))
      (∑ j∈cells,
        upperWeight c b sigma ell lam S h (corner a A h j)*
          rectangleMass N a A h j) -
      (∑ j∈cells,
        lowerWeight c b sigma ell lam S h (corner a A h j)*
          rectangleMass N a A h j)≤eps := by
  let cap := outerCap a A (Fintype.card I)
  let C : ℝ := S/ell
  let coeff : ℝ := 2*(S*(Fintype.card I:ℝ)/ell^2)*cap
  have hC : 0≤C := by dsimp [C]; positivity
  have hcap : 0≤cap := by
    dsimp [cap]
    unfold F076V4WallOuterBound.outerCap
    positivity
  have hcoeff : 0≤coeff := by dsimp [coeff]; positivity
  let reserve : ℝ := eps/(2*(C+1))
  have hreserve : 0<reserve := by dsimp [reserve]; positivity
  obtain ⟨hMass,hhMass,hbound⟩ :=
    clipped_actual_envelope_gap_bound c b sigma a A reserve ell lam S
      ha hA hreserve hell hS
  let hOsc : ℝ := eps/(2*(coeff+1))
  have hhOsc : 0<hOsc := by dsimp [hOsc]; positivity
  refine ⟨reserve,min hMass hOsc,hreserve,lt_min hhMass hhOsc,?_⟩
  filter_upwards [hbound] with N hN
  intro h hh hle
  have hMassle : h≤hMass := le_trans hle (min_le_left _ _)
  have hOscle : h≤hOsc := le_trans hle (min_le_right _ _)
  have hraw := hN h hh hMassle
  have hosc :
      2*(S*((Fintype.card I:ℝ)*h)/ell^2)*cap≤eps/2 := by
    have heq :
        2*(S*((Fintype.card I:ℝ)*h)/ell^2)*cap=coeff*h := by
      dsimp [coeff]
      ring
    rw [heq]
    calc
      coeff*h≤coeff*hOsc := mul_le_mul_of_nonneg_left hOscle hcoeff
      _=coeff*eps/(2*(coeff+1)) := by dsimp [hOsc]; ring
      _≤eps/2 := by
        apply (div_le_iff₀ (by positivity : 0<2*(coeff+1))).2
        nlinarith [hcoeff,heps]
  have hbad : C*reserve≤eps/2 := by
    calc
      C*reserve=C*eps/(2*(C+1)) := by dsimp [reserve]; ring
      _≤eps/2 := by
        apply (div_le_iff₀ (by positivity : 0<2*(C+1))).2
        nlinarith [hC,heps]
  have hraw' :
      (∑ j∈(Finset.univ : Finset (I → Fin (count a A h))),
        upperWeight c b sigma ell lam S h (corner a A h j)*
          rectangleMass N a A h j) -
      (∑ j∈(Finset.univ : Finset (I → Fin (count a A h))),
        lowerWeight c b sigma ell lam S h (corner a A h j)*
          rectangleMass N a A h j)≤
        2*(S*((Fintype.card I:ℝ)*h)/ell^2)*cap+C*reserve := by
    simpa [C,cap] using hraw
  exact hraw'.trans (add_le_add hosc hbad)

#print axioms clipped_unresolved_point
#print axioms clipped_bad_mass_le_strips
#print axioms clipped_actual_grid_bounds
#print axioms clipped_actual_envelope_gap_bound
#print axioms clipped_actual_envelope_gap_small
end
end ImbalancedChen.F076V4ClippedWallPayment
