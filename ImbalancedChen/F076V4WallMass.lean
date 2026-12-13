import ImbalancedChen.F076V4MeshCover
import ImbalancedChen.F076V4AffineWall

/-! F076.mass.domain: sum the actual reciprocal-prime fibres near a
true affine wall. The finite rank outer mass bound and the original
arithmetic label normalization are separate obligations. -/
namespace ImbalancedChen.F076V4WallMass
open Filter Topology
open F076V4MeshCover F076V4AffineWall
open scoped BigOperators
noncomputable section

/-- Clipping a true-wall fibre to the fixed compact exponent interval
does not increase its width. Nonempty fibres have ordered endpoints. -/
theorem clipped_interval {a b c t eta x : ℝ} (hc : c ≠ 0)
    (ha : a ≤ x) (hb : x ≤ b) (hw : |c*x+t| ≤ eta) :
    let l := max a (fibreCenter c t-eta/|c|)
    let r := min b (fibreCenter c t+eta/|c|)
    a ≤ l ∧ l ≤ x ∧ x ≤ r ∧ r ≤ b ∧ r-l ≤ 2*eta/|c| := by
  dsimp only
  obtain ⟨hl,hr⟩ := fibre_in_interval hc hw
  refine ⟨le_max_left _ _,max_le ha hl,le_min hb hr,min_le_left _ _,?_⟩
  have h1 := min_le_right b (fibreCenter c t+eta/|c|)
  have h2 := le_max_right a (fibreCenter c t-eta/|c|)
  calc
    _ ≤ (fibreCenter c t+eta/|c|)-(fibreCenter c t-eta/|c|) := sub_le_sub h1 h2
    _ = _ := interval_width c t eta

/-- One threshold for every affine offset and every prime subset.
The exponent assigned to each prime is required to encode that actual
prime, not an unrelated surrogate coordinate. -/
theorem true_wall_uniform {a b h eps c eta : ℝ}
    (hh : 0<h) (ha : 0<a-h) (he : 0<eps)
    (hc : c ≠ 0) (heta : 0≤eta) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, ∀ P : Finset ℕ, ∀ x : ℕ → ℝ,
      (∀ p ∈ P, p.Prime ∧ a≤x p ∧ x p≤b ∧
        (p:ℝ)=(N:ℝ)^(x p) ∧ |c*x p+t|≤eta) →
      (∑ p ∈ P,1/(p:ℝ))≤(2*eta/|c|+3*h)/(a-h)+eps := by
  classical
  have hm := closed_intervals_uniform (a:=a) (b:=b) hh ha he
  have hN : ∀ᶠ N : ℕ in atTop, 1<N := eventually_gt_atTop 1
  filter_upwards [hm,hN] with N hM hN1
  intro t P x hp
  by_cases hP : P.Nonempty
  · obtain ⟨p,hpP⟩ := hP
    let l := max a (fibreCenter c t-eta/|c|)
    let r := min b (fibreCenter c t+eta/|c|)
    obtain ⟨hal,hlp,hpr,hrb,hw⟩ :=
      clipped_interval hc (hp p hpP).2.1 (hp p hpP).2.2.1 (hp p hpP).2.2.2.2
    change a≤l at hal
    change l≤x p at hlp
    change x p≤r at hpr
    change r≤b at hrb
    change r-l≤2*eta/|c| at hw
    have hNr : 1 < (N:ℝ) := by exact_mod_cast hN1
    have hpow : ∀ q ∈ P, q.Prime ∧ (N:ℝ)^l≤(q:ℝ) ∧ (q:ℝ)≤(N:ℝ)^r := by
      intro q hq
      obtain ⟨hqP,hqa,hqb,hqx,hqw⟩ := hp q hq
      obtain ⟨_,hql,hqr,_,_⟩ := clipped_interval hc hqa hqb hqw
      change l≤x q at hql
      change x q≤r at hqr
      refine ⟨hqP,?_,?_⟩
      · rw [hqx]
        exact Real.rpow_le_rpow_of_exponent_le hNr.le hql
      · rw [hqx]
        exact Real.rpow_le_rpow_of_exponent_le hNr.le hqr
    have hmass := hM l r hal (hlp.trans hpr) hrb P hpow
    exact hmass.trans (add_le_add_left
      (div_le_div_of_nonneg_right (add_le_add_left hw (3*h)) ha.le) eps)
  · have heq : P=∅ := Finset.not_nonempty_iff_eq_empty.mp hP
    rw [heq,Finset.sum_empty]
    positivity

/-- All offsets, actual prime fibres, and nonnegative outer label
weights may vary after the common threshold. The estimate remains
absolute in outer mass and never divides by a normalization sum. -/
theorem true_wall_weighted {I : Type*} {a b h eps c eta : ℝ}
    (hh : 0<h) (ha : 0<a-h) (he : 0<eps)
    (hc : c ≠ 0) (heta : 0≤eta) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (outer : Finset I) (inner : I → Finset ℕ)
        (W t : I → ℝ) (x : I → ℕ → ℝ),
        (∀ i ∈ outer,0≤W i) →
        (∀ i ∈ outer,∀ p ∈ inner i,p.Prime ∧ a≤x i p ∧ x i p≤b ∧
          (p:ℝ)=(N:ℝ)^(x i p) ∧ |c*x i p+t i|≤eta) →
        (∑ i ∈ outer,W i*(∑ p ∈ inner i,1/(p:ℝ)))≤
          ((2*eta/|c|+3*h)/(a-h)+eps)*(∑ i ∈ outer,W i) := by
  have hm := true_wall_uniform (a:=a) (b:=b) hh ha he hc heta
  filter_upwards [hm] with N hM
  intro outer inner W t x hW hP
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    _ ≤ W i*((2*eta/|c|+3*h)/(a-h)+eps) :=
      mul_le_mul_of_nonneg_left (hM (t i) (inner i) (x i) (hP i hi)) (hW i hi)
    _ = _ := mul_comm _ _

#print axioms clipped_interval
#print axioms true_wall_uniform
#print axioms true_wall_weighted
end
end ImbalancedChen.F076V4WallMass
