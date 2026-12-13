import ImbalancedChen.F076V4AllWallPayment
import ImbalancedChen.F076V4EnvelopeMass

/-! F076.mass.domain: a fixed positive ambient compact box controls
every cell of the actual covering grid and its total reciprocal mass.
The mesh may extend past the original support by at most one cell;
the original coefficient must be zero there. -/
namespace ImbalancedChen.F076V4GridCompact
open Filter Topology
open F076V4RectangleMass F076V4GridUnion F076V4ProductMesh
open F076V4WallFibre F076V4WallOuterBound F076V4UniformMesh
open F076V4AllWallPayment F076V4BoxEnvelope F076V4EnvelopeMass
open MathlibNt.SieveTheory.MertensTheorem
open scoped BigOperators
noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def meshCount (a A h : ℝ) : ℕ := Nat.ceil ((A-a)/h)+1

theorem mesh_count_cover {a A h : ℝ} (hh : 0<h) (_hAA : a≤A) :
    ∀ x : ℝ,a≤x → x≤A → ∃! j : Fin (meshCount a A h),inCell a h j.val x := by
  intro x hax hxA
  let j := Nat.ceil ((x-a)/h)
  have hq : 0≤(x-a)/h := div_nonneg (sub_nonneg.mpr hax) hh.le
  have hqA : (x-a)/h≤(A-a)/h :=
    div_le_div_of_nonneg_right (sub_le_sub_right hxA a) hh.le
  have hj : j<meshCount a A h := by
    unfold meshCount
    exact Nat.lt_succ_of_le (Nat.ceil_le_ceil hqA)
  have h1 := (div_le_iff₀ hh).mp (Nat.le_ceil ((x-a)/h))
  have h2 := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hq) hh
  have he : ((x-a)/h+1)*h=x-a+h := by field_simp [hh.ne']
  rw [he] at h2
  let J : Fin (meshCount a A h) := ⟨j,hj⟩
  have hJ : inCell a h J.val x := by
    change a+h*(j:ℝ)-h<x ∧ x≤a+h*(j:ℝ)
    constructor <;> nlinarith only [h1,h2]
  refine ⟨J,hJ,?_⟩
  intro k hk
  exact Fin.ext (cell_unique hh hk hJ)

theorem mesh_edges {a A h : ℝ} (hh : 0<h) (hAA : a≤A)
    (j : Fin (meshCount a A h)) :
    a-h≤lower a h j.val ∧ upper a h j.val≤A+h := by
  have hj : j.val≤Nat.ceil ((A-a)/h) := Nat.le_of_lt_succ j.isLt
  have h1 : (j.val:ℝ)≤(Nat.ceil ((A-a)/h):ℝ) := by exact_mod_cast hj
  have hq : 0≤(A-a)/h := div_nonneg (sub_nonneg.mpr hAA) hh.le
  have h2 := (h1.trans_lt (Nat.ceil_lt_add_one hq)).le
  have hm := mul_le_mul_of_nonneg_right h2 hh.le
  have he : ((A-a)/h+1)*h=A-a+h := by field_simp [hh.ne']
  rw [he] at hm
  unfold lower upper
  constructor
  · linarith [mul_nonneg hh.le (Nat.cast_nonneg j.val)]
  · nlinarith only [hm]

theorem grid_compact {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (a A h : ℝ) (hN : 1<N) (hh : 0<h)
    (_ha : 0<a) (hAA : a<A) (hhcap : h≤a/2) :
    ∀ p ∈ gridPrimes N a h (Finset.univ : Finset (I → Fin (meshCount a A h))),
      ∀ i,(p i).Prime ∧ a/2≤coord N p i ∧ coord N p i≤A+a/2 := by
  intro p hp i
  obtain ⟨j,_,hpj⟩ := Finset.mem_biUnion.mp hp
  have hcoord := prime_coordinates_in_box N a h j p hN hpj i
  have he := mesh_edges hh hAA.le (j i)
  have hm : p i ∈ cellPrimes N a h (j i).val := Fintype.mem_piFinset.mp hpj i
  have hprime := (Finset.mem_filter.mp hm).2
  exact ⟨hprime,by
    change lower a h (j i).val < coord N p i ∧ coord N p i≤upper a h (j i).val at hcoord
    linarith [hcoord.1,he.1],by
    change lower a h (j i).val < coord N p i ∧ coord N p i≤upper a h (j i).val at hcoord
    linarith [hcoord.2,he.2]⟩

/-- A uniform cap for the entire ordered prime tuple mass, not merely
one erased-coordinate fibre. -/
theorem compact_tuple_mass {I : Type*} [Fintype I] [DecidableEq I]
    (a A : ℝ) (ha : 0<a) (hA : a<A) :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finset (I → ℕ),
      (∀ p ∈ P,∀ i,(p i).Prime ∧ a≤coord N p i ∧ coord N p i≤A) →
      (∑ p ∈ P,tupleWeight p)≤outerCap a A (Fintype.card I) := by
  have hl : 0<a/2 := by linarith
  have hr : a/2<A := by linarith
  have ht := Metric.tendsto_nhds.1 (mass_limit hl hr) 1 (by norm_num)
  filter_upwards [ht,eventually_gt_atTop (1:ℕ)] with N hmass hN
  rw [Real.dist_eq,abs_lt] at hmass
  intro P hp
  let Q : Finset (I → ℕ) := Fintype.piFinset (fun _ : I => primeInterval N (a/2) A)
  have hsub : P ⊆ Q := by
    intro p hpP
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨hprime,hlo,hhi⟩ := hp p hpP i
    have hNr : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
    have he := coordinate_power N (p i) hN hprime
    apply Finset.mem_filter.mpr
    refine ⟨mem_Ioc_rpowFloor_iff.mpr ⟨?_,?_⟩,hprime⟩
    · rw [he]
      exact Real.rpow_lt_rpow_of_exponent_lt hNr
        (show a/2 < Real.log (p i:ℝ)/Real.log (N:ℝ) from
          (by linarith : a/2<a).trans_le hlo)
    · rw [he]
      exact Real.rpow_le_rpow_of_exponent_le hNr.le hhi
  calc
    _ ≤ ∑ p ∈ Q,tupleWeight p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    _ = ∏ _i : I,mass N (a/2) A := by
      unfold Q tupleWeight mass
      exact (Finset.prod_univ_sum
        (fun _ : I => primeInterval N (a/2) A)
        (fun (_ : I) (p : ℕ) => 1/(p:ℝ))).symm
    _ ≤ ∏ _i : I,max 1 (Real.log (A/(a/2))+1) := by
      apply Finset.prod_le_prod
      · intro i _
        unfold mass
        exact Finset.sum_nonneg fun _ _ => by positivity
      · intro i _
        exact (by linarith : mass N (a/2) A≤Real.log (A/(a/2))+1).trans (le_max_right _ _)
    _ = _ := by simp [outerCap]

/-- Both total grid mass and bad grid mass are bounded uniformly on
the actual fixed cover, with no further compact-membership premise. -/
theorem actual_grid_bounds {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W]
    (c : W → I → ℝ) (b : W → ℝ) (a A reserve : ℝ)
    (ha : 0<a) (hA : a<A) (hr : 0<reserve) :
    ∃ h0 : ℝ,0<h0 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ h : ℝ,0<h → h≤h0 →
      let cells := (Finset.univ : Finset (I → Fin (meshCount a A h)))
      (∑ j ∈ cells,rectangleMass N a h j)≤
          outerCap (a/2) (A+a/2) (Fintype.card I) ∧
      (∑ j ∈ cells.filter (fun j => ¬good c b h (corner a h j)),
        rectangleMass N a h j)≤reserve := by
  have ha' : 0<a/2 := by linarith
  have hA' : a/2<A+a/2 := by linarith
  obtain ⟨h0,hh0,ht⟩ := bad_grid_absolute c b (a/2) (A+a/2) reserve ha' hA' hr
  refine ⟨min h0 (a/2),lt_min hh0 ha',?_⟩
  filter_upwards [ht,compact_tuple_mass (I:=I) (a/2) (A+a/2) ha' hA',
    eventually_gt_atTop (1:ℕ)] with N hbad htotal hN
  intro h hh hle
  let cells := (Finset.univ : Finset (I → Fin (meshCount a A h)))
  have hp := grid_compact (I:=I) N a A h hN hh ha hA (hle.trans (min_le_right _ _))
  constructor
  · change (∑ j ∈ cells,rectangleMass N a h j)≤_
    unfold rectangleMass
    rw [grid_sum_eq_union N a h cells tupleWeight hN hh]
    exact htotal _ hp
  · exact hbad h hh (hle.trans (min_le_left _ _)) _ a cells hp

#print axioms mesh_count_cover
#print axioms mesh_edges
#print axioms grid_compact
#print axioms compact_tuple_mass
#print axioms actual_grid_bounds
end
end ImbalancedChen.F076V4GridCompact
