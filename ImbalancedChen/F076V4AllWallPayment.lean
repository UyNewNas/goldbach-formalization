import ImbalancedChen.F076V4WallOuterBound

/-! F076.mass.domain: simultaneous absolute payment of the finite
collection of true affine walls. All tolerances precede N and are
uniform over finite ordered prime subsets of the compact exponent box. -/
namespace ImbalancedChen.F076V4AllWallPayment
open Filter Topology
open F076V4WallFibre F076V4WallOuterBound F076V4RectangleMass
open F076V4GridUnion F076V4MeshSigns F076V4BoxEnvelope F076V4ProductMesh
open scoped BigOperators
noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def stripTest {I W : Type*} [Fintype I] (c : W → I → ℝ)
    (b : W → ℝ) (N : ℕ) (h : ℝ) (w : W) (p : I → ℕ) : Prop :=
  (∃ i,c w i≠0) ∧ |affineValue (c w) (b w) (coord N p)|≤2*radius (c w) h

theorem finite_strip_control {I W : Type*} [Fintype I] [DecidableEq I]
    [Fintype W] (c : W → I → ℝ) (b : W → ℝ)
    (a A reserve : ℝ) (ha : 0<a) (hA : a<A) (hr : 0<reserve) :
    ∃ h0 : ℝ,0<h0 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ h : ℝ,0<h → h≤h0 →
      ∀ P : Finset (I → ℕ),
        (∀ p ∈ P,∀ i,(p i).Prime ∧ a≤coord N p i ∧ coord N p i≤A) →
        (∑ w : W,∑ p ∈ P.filter (stripTest c b N h w),tupleWeight p)≤reserve := by
  classical
  let e : ℝ := reserve/((Fintype.card W:ℝ)+1)
  have he : 0<e := div_pos hr (by positivity)
  have hwall : ∀ w : W,∃ eta : ℝ,0<eta ∧ ∀ᶠ N : ℕ in atTop,
      ∀ P : Finset (I → ℕ),
        (∀ p ∈ P,∀ i,(p i).Prime ∧ a≤coord N p i ∧ coord N p i≤A) →
        (∀ p ∈ P,(∃ i,c w i≠0) ∧
          |affineValue (c w) (b w) (coord N p)|≤eta) →
        (∑ p ∈ P,tupleWeight p)≤e := by
    intro w
    by_cases ht : ∃ i,c w i≠0
    · obtain ⟨j,hj⟩ := ht
      obtain ⟨eta,heta,hstrip⟩ := compact_strip_absolute j (c w) (b w) a A e ha hA hj he
      refine ⟨eta,heta,?_⟩
      filter_upwards [hstrip] with N hN
      intro P hp hw
      exact hN P hp (fun p hpP => (hw p hpP).2)
    · refine ⟨1,by norm_num,Filter.Eventually.of_forall ?_⟩
      intro N P _ hw
      have hp : P=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact ht (hw p hp).1
      rw [hp,Finset.sum_empty]
      exact he.le
  choose eta heta hstrip using hwall
  let K : W → ℝ := fun w => 2*(∑ i,|c w i|)/eta w
  have hK : ∀ w,0≤K w := by
    intro w
    unfold K
    exact div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (heta w).le
  let D : ℝ := 1+∑ w,K w
  have hD : 0<D := by
    unfold D
    have hsum : 0 ≤ ∑ w : W,K w := Finset.sum_nonneg fun w _ => hK w
    linarith
  refine ⟨1/D,one_div_pos.mpr hD,?_⟩
  have hall : ∀ᶠ N : ℕ in atTop,∀ w : W,∀ P : Finset (I → ℕ),
        (∀ p ∈ P,∀ i,(p i).Prime ∧ a≤coord N p i ∧ coord N p i≤A) →
        (∀ p ∈ P,(∃ i,c w i≠0) ∧
          |affineValue (c w) (b w) (coord N p)|≤eta w) →
        (∑ p ∈ P,tupleWeight p)≤e :=
    eventually_all.2 hstrip
  filter_upwards [hall] with N hN
  intro h hh hh0 P hp
  have hrad : ∀ w : W,2*radius (c w) h≤eta w := by
    intro w
    have hkD : K w≤D := by
      have ht := Finset.single_le_sum (f:=K) (fun v _ => hK v) (Finset.mem_univ w)
      unfold D
      linarith
    have hhD : h*D≤1 := (le_div_iff₀ hD).mp hh0
    have hhK : h*K w≤1 := (mul_le_mul_of_nonneg_left hkD hh.le).trans hhD
    -- Clear the positive eta denominator without changing the wall.
    have heq : K w*eta w=2*(∑ i,|c w i|) := by
      unfold K
      exact div_mul_cancel₀ _ (heta w).ne'
    have hh' := mul_le_mul_of_nonneg_right hhK (heta w).le
    rw [mul_assoc,heq,one_mul] at hh'
    unfold radius
    calc
      2*(h*∑ i,|c w i|) = h*(2*∑ i,|c w i|) := by ring
      _ ≤ _ := hh'
  calc
    _ ≤ ∑ _w : W,e := by
      apply Finset.sum_le_sum
      intro w _
      apply hN w
      · intro p hp'
        exact hp p (Finset.mem_filter.mp hp').1
      · intro p hp'
        have hs := (Finset.mem_filter.mp hp').2
        exact ⟨hs.1,hs.2.trans (hrad w)⟩
    _ = (Fintype.card W:ℝ)*e := by simp
    _ ≤ reserve := by
      have heq : e*((Fintype.card W:ℝ)+1)=reserve := by
        unfold e
        field_simp [show (Fintype.card W:ℝ)+1≠0 by positivity]
      nlinarith only [heq,he]

theorem bad_grid_absolute {I W : Type*} [Fintype I] [DecidableEq I]
    [Fintype W] (c : W → I → ℝ) (b : W → ℝ)
    (a A reserve : ℝ) (ha : 0<a) (hA : a<A) (hr : 0<reserve) :
    ∃ h0 : ℝ,0<h0 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ h : ℝ,0<h → h≤h0 → ∀ (n : ℕ) (base : ℝ) (cells : Finset (I → Fin n)),
        (∀ p ∈ gridPrimes N base h cells,∀ i,
          (p i).Prime ∧ a≤coord N p i ∧ coord N p i≤A) →
        (∑ j ∈ cells.filter (fun j => ¬good c b h (fun i => upper base h (j i).val)),
          rectangleMass N base h j)≤reserve := by
  obtain ⟨h0,hh0,ht⟩ := finite_strip_control c b a A reserve ha hA hr
  refine ⟨h0,hh0,?_⟩
  filter_upwards [ht,eventually_gt_atTop (1:ℕ)] with N hN hN1
  intro h hh hle n base cells hp
  apply (bad_mass_le_strips N base h cells c b hN1 hh).trans
  have hs := hN h hh hle (gridPrimes N base h cells) hp
  refine le_trans ?_ hs
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr
  · ext p
    simp only [Finset.mem_filter,stripTest]
    rfl
  · intro p _
    rfl

#print axioms finite_strip_control
#print axioms bad_grid_absolute
end
end ImbalancedChen.F076V4AllWallPayment
