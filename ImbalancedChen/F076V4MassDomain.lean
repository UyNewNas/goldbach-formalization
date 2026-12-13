import MathlibNt.SieveTheory.Arithmetic.MertensTheorem
import Mathlib.Tactic

/-! F076.mass.domain: fixed positive exponent rectangles and squeeze.
This does not assert convergence for arbitrary measurable arithmetic masks.
The actual affine-piece rectangle covers and normalization identity are
separate inputs to be bound to the manuscript's labels. -/
namespace ImbalancedChen.F076V4MassDomain
open Filter Topology
open MathlibNt.SieveTheory.MertensTheorem
noncomputable section

def slotMass (N : ℕ) (ab : ℝ × ℝ) : ℝ :=
  weightedPrimeReciprocalLogSum (fun _ => 1) N ab.1 ab.2

def boxMass (N : ℕ) (box : List (ℝ × ℝ)) : ℝ :=
  (box.map (slotMass N)).prod

def boxLimit (box : List (ℝ × ℝ)) : ℝ :=
  (box.map fun ab => Real.log (ab.2 / ab.1)).prod

theorem slot_limit (ab : ℝ × ℝ) (ha : 0 < ab.1) (hab : ab.1 < ab.2) :
    Tendsto (fun N : ℕ => slotMass N ab) atTop (nhds (Real.log (ab.2 / ab.1))) := by
  simpa [slotMass] using
    (tendsto_weightedPrimeReciprocalLogSum_const (c := 1) ha hab)

theorem box_limit (box : List (ℝ × ℝ))
    (hg : ∀ ab ∈ box, 0 < ab.1 ∧ ab.1 < ab.2) :
    Tendsto (fun N : ℕ => boxMass N box) atTop (nhds (boxLimit box)) := by
  induction box with
  | nil => simpa [boxMass, boxLimit] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1))
  | cons ab tail ih =>
    have ha := hg ab (by simp)
    have ht : ∀ p ∈ tail, 0 < p.1 ∧ p.1 < p.2 := by
      intro p hp
      exact hg p (by simp [hp])
    simpa [boxMass, boxLimit] using (slot_limit ab ha.1 ha.2).mul (ih ht)

/-- Finite positive linear combination of fixed rectangle masses. -/
theorem finite_boxes_limit (boxes : List (ℝ × List (ℝ × ℝ)))
    (hg : ∀ row ∈ boxes, ∀ ab ∈ row.2, 0 < ab.1 ∧ ab.1 < ab.2) :
    Tendsto (fun N : ℕ => (boxes.map fun row => row.1 * boxMass N row.2).sum)
      atTop (nhds ((boxes.map fun row => row.1 * boxLimit row.2).sum)) := by
  induction boxes with
  | nil => simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
  | cons row tail ih =>
    have hr := hg row (by simp)
    have ht : ∀ r ∈ tail, ∀ ab ∈ r.2, 0 < ab.1 ∧ ab.1 < ab.2 := by
      intro r hmem
      exact hg r (by simp [hmem])
    have hl := (tendsto_const_nhds : Tendsto (fun _ : ℕ => row.1)
      atTop (nhds row.1)).mul (box_limit row.2 hr)
    simpa using hl.add (ih ht)

/-- Squeeze with fixed covers chosen for each precision before N.
The cover existence is geometric, not assumed for arbitrary sets. -/
theorem fixed_cover_squeeze (mass : ℕ → ℝ) (target : ℝ)
    (hcover : ∀ ε : ℝ, 0 < ε →
      ∃ lo hi : ℕ → ℝ, ∃ l u : ℝ,
        Tendsto lo atTop (nhds l) ∧ Tendsto hi atTop (nhds u) ∧
        target - ε < l ∧ u < target + ε ∧
        ∀ᶠ N in atTop, lo N ≤ mass N ∧ mass N ≤ hi N) :
    Tendsto mass atTop (nhds target) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨lo,hi,l,u,hl,hu,hlt,hut,hord⟩ := hcover (ε/2) (by linarith)
  have hlo := Metric.tendsto_nhds.1 hl (ε/2) (by linarith)
  have hhi := Metric.tendsto_nhds.1 hu (ε/2) (by linarith)
  filter_upwards [hlo,hhi,hord] with N hNlo hNhi hN
  rw [Real.dist_eq, abs_lt] at hNlo hNhi ⊢
  constructor <;> linarith [hN.1,hN.2,hNlo.1,hNhi.2]

theorem reciprocal_shift_relative {P p : ℝ} (hP : 4 ≤ P) (hp : P ≤ p) :
    0 ≤ 1/(p-2) - 1/p ∧ 1/(p-2) - 1/p ≤ (4/P)*(1/p) := by
  have hp0 : 0 < p := by linarith
  have hP0 : 0 < P := by linarith
  have hm : 0 < p-2 := by linarith
  have he : 1/(p-2) - 1/p = (2/(p-2))*(1/p) := by
    field_simp [hp0.ne', hm.ne'] <;> ring
  rw [he]
  refine ⟨mul_nonneg (by positivity) (by positivity), ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (div_le_div_iff₀ hm hP0).2
  linarith

/-- Common positive lower bound, not a common residual exponent. -/
theorem marked_kernel_bound {ell L weight : ℝ}
    (hell : 0 < ell) (hL : ell ≤ L) (hw : 0 ≤ weight) :
    0 ≤ weight/L ∧ weight/L ≤ weight/ell := by
  have hLp : 0 < L := hell.trans_le hL
  refine ⟨div_nonneg hw hLp.le, ?_⟩
  exact div_le_div_of_nonneg_left hw hell hL

#print axioms box_limit
#print axioms finite_boxes_limit
#print axioms fixed_cover_squeeze
#print axioms reciprocal_shift_relative
#print axioms marked_kernel_bound
end
end ImbalancedChen.F076V4MassDomain
