import MathlibNt.SieveTheory.Arithmetic.MertensTheorem
import Mathlib.Tactic

/-! F076.mass.domain: uniform price of moving prime intervals by
a fixed finite enclosing mesh, using the actual pinned Mertens limit.
The existence of enclosing mesh intervals is a separate geometric
input; no arbitrary measurable arithmetic mask is admitted. -/
namespace ImbalancedChen.F076V4UniformMesh
open Filter Topology MathlibNt.SieveTheory.MertensTheorem
open scoped BigOperators
noncomputable section

def primeInterval (N : ℕ) (l r : ℝ) : Finset ℕ :=
  (Finset.Ioc (rpowFloor N l) (rpowFloor N r)).filter Nat.Prime

def mass (N : ℕ) (l r : ℝ) : ℝ :=
  ∑ p ∈ primeInterval N l r, 1/(p:ℝ)

theorem mass_limit {l r : ℝ} (hl : 0<l) (hr : l<r) :
    Tendsto (fun N : ℕ => mass N l r) atTop (nhds (Real.log (r/l))) := by
  simpa [mass,primeInterval,weightedPrimeReciprocalLogSum] using
    (tendsto_weightedPrimeReciprocalLogSum_const (c := 1) hl hr)

theorem fixed_mesh_uniform {J : Type*} [Fintype J] (l r : J → ℝ)
    (hl : ∀ j,0<l j) (hr : ∀ j,l j<r j) (eps : ℝ) (he : 0<eps) :
    ∀ᶠ N in atTop, ∀ j, mass N (l j) (r j) ≤ Real.log (r j/l j)+eps := by
  classical
  have h : ∀ j, ∀ᶠ N in atTop, mass N (l j) (r j) ≤ Real.log (r j/l j)+eps := by
    intro j
    have hh := Metric.tendsto_nhds.1 (mass_limit (hl j) (hr j)) eps he
    filter_upwards [hh] with N hN
    rw [Real.dist_eq,abs_lt] at hN
    linarith [hN.2]
  exact eventually_all.2 h

theorem log_price {a l r d : ℝ} (ha : 0<a) (hal : a≤l)
    (hlr : l≤r) (hd : r-l≤d) : Real.log (r/l)≤d/a := by
  have hl : 0<l := ha.trans_le hal
  have hr : 0<r := hl.trans_le hlr
  have h := Real.log_le_sub_one_of_pos (div_pos hr hl)
  have he : r/l-1=(r-l)/l := by field_simp [hl.ne']; ring
  rw [he] at h
  exact h.trans ((div_le_div_of_nonneg_left (sub_nonneg.mpr hlr) ha hal).trans
    (div_le_div_of_nonneg_right hd ha.le))

/-- A moving set of primes is priced only via its actual inclusion
in one of the finitely many fixed real-power intervals. -/
theorem moving_interval_upper {J : Type*} [Fintype J] (l r : J → ℝ)
    (a d eps : ℝ) (ha : 0<a) (he : 0<eps)
    (hl : ∀ j,a≤l j) (hr : ∀ j,l j<r j)
    (P : ℕ → Finset ℕ)
    (hcover : ∀ᶠ N in atTop, ∃ j, P N ⊆ primeInterval N (l j) (r j) ∧ r j-l j≤d) :
    ∀ᶠ N in atTop, (∑ p ∈ P N,1/(p:ℝ)) ≤ d/a+eps := by
  have hm := fixed_mesh_uniform l r (fun j => ha.trans_le (hl j)) hr eps he
  filter_upwards [hm,hcover] with N hN hC
  obtain ⟨j,hsub,hd⟩ := hC
  have hsum : (∑ p ∈ P N,1/(p:ℝ))≤mass N (l j) (r j) := by
    unfold mass
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  exact hsum.trans ((hN j).trans (by
    have hp := log_price ha (hl j) (hr j).le hd
    linarith))

/-- On a finite list of true affine-wall strips, sum only their positive
prices. The finite union can overlap; this is an upper bound. -/
theorem finite_wall_price {J : Type*} (walls : Finset J)
    (mass price : J → ℝ) (h : ∀ j ∈ walls, mass j≤price j) :
    (∑ j ∈ walls,mass j)≤∑ j ∈ walls,price j :=
  Finset.sum_le_sum h

#print axioms mass_limit
#print axioms fixed_mesh_uniform
#print axioms moving_interval_upper
end
end ImbalancedChen.F076V4UniformMesh
