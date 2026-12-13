import ImbalancedChen.F076V4MassDomain
import ImbalancedChen.F076V4WallMass

/-! F076: fixed-rank outer mass bound and absolute true-wall reserve.
Actual original branch labels must instantiate the product domination
hypothesis; the theorem does not replace that arithmetic obligation. -/
namespace ImbalancedChen.F076V4OuterMass
open Filter Topology
open scoped BigOperators
open F076V4MassDomain F076V4WallMass
noncomputable section

/-- Reuse the actual rectangle limit to bound a fixed outer rank.
The additional one is a disposable eventual majorant. -/
theorem fixed_box_eventual_bound (box : List (ℝ × ℝ))
    (hg : ∀ ab ∈ box, 0<ab.1 ∧ ab.1<ab.2) :
    ∀ᶠ N in atTop, boxMass N box ≤ boxLimit box+1 := by
  have ht := Metric.tendsto_nhds.1 (box_limit box hg) 1 (by norm_num)
  filter_upwards [ht] with N hN
  rw [Real.dist_eq,abs_lt] at hN
  linarith [hN.2]

/-- For fixed c != 0 and a positive lower exponent a, all mesh
tolerances can be chosen before N to pay an arbitrary wall reserve. -/
theorem choose_wall_tolerances {a c reserve : ℝ}
    (ha : 0<a) (hc : c ≠ 0) (hr : 0<reserve) :
    ∃ eta h eps : ℝ, 0<eta ∧ 0<h ∧ 0<a-h ∧ 0<eps ∧
      (2*eta/|c|+3*h)/(a-h)+eps ≤ reserve := by
  let h := min (a/4) (a*reserve/48)
  let eta := a*reserve*|c|/32
  let eps := reserve/4
  have habs : 0 < |c| := abs_pos.mpr hc
  have hh : 0<h := lt_min (by positivity) (by positivity)
  have hh1 : h≤a/4 := min_le_left _ _
  have hh2 : h≤a*reserve/48 := min_le_right _ _
  have hd : 0<a-h := by linarith
  have heta : 0<eta := by dsimp [eta]; positivity
  have he : 0<eps := by dsimp [eps]; positivity
  have hid : 2*eta/|c| = a*reserve/16 := by
    dsimp [eta]
    field_simp [habs.ne']
    <;> ring
  refine ⟨eta,h,eps,heta,hh,hd,he,?_⟩
  rw [hid]
  have hnum : a*reserve/16+3*h ≤ a*reserve/8 := by linarith
  have hden : a/2 ≤ a-h := by linarith
  have hbound : (a*reserve/16+3*h)/(a-h) ≤ reserve/4 := by
    apply (div_le_iff₀ hd).2
    have hm := mul_le_mul_of_nonneg_left hden (show 0≤reserve/4 by positivity)
    nlinarith only [hnum,hm]
  dsimp [eps]
  linarith

/-- A uniform outer mass bound converts a relative fibre price into
an arbitrarily small absolute price, even when the outer mass is zero.
Every arithmetic fibre and outer weight may vary after the threshold. -/
theorem wall_absolute {I : Type*} {a b c C reserve : ℝ}
    (ha : 0<a) (hc : c ≠ 0) (hC : 0≤C) (hr : 0<reserve) :
    ∃ eta : ℝ, 0<eta ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (outer : Finset I) (inner : I → Finset ℕ)
        (W t : I → ℝ) (x : I → ℕ → ℝ),
        (∀ i ∈ outer,0≤W i) →
        (∑ i ∈ outer,W i)≤C →
        (∀ i ∈ outer,∀ p ∈ inner i,p.Prime ∧ a≤x i p ∧ x i p≤b ∧
          (p:ℝ)=(N:ℝ)^(x i p) ∧ |c*x i p+t i|≤eta) →
        (∑ i ∈ outer,W i*(∑ p ∈ inner i,1/(p:ℝ)))≤reserve := by
  let r := reserve/(C+1)
  have hr' : 0<r := div_pos hr (by linarith)
  obtain ⟨eta,h,eps,heta,hh,hd,he,hprice⟩ :=
    choose_wall_tolerances ha hc hr'
  refine ⟨eta,heta,?_⟩
  have hm := true_wall_weighted (I:=I) (b:=b) hh hd he hc heta.le
  filter_upwards [hm] with N hN
  intro outer inner W t x hW hmass hP
  have hn : 0≤∑ i ∈ outer,W i := Finset.sum_nonneg hW
  calc
    _ ≤ ((2*eta/|c|+3*h)/(a-h)+eps)*(∑ i ∈ outer,W i) :=
      hN outer inner W t x hW hP
    _ ≤ r*(∑ i ∈ outer,W i) := mul_le_mul_of_nonneg_right hprice hn
    _ ≤ r*C := mul_le_mul_of_nonneg_left hmass hr'.le
    _ ≤ reserve := by
      have heq : r*(C+1)=reserve := by
        dsimp [r]
        field_simp [show C+1 ≠ 0 by linarith]
      linarith only [heq,hr']

#print axioms fixed_box_eventual_bound
#print axioms choose_wall_tolerances
#print axioms wall_absolute
end
end ImbalancedChen.F076V4OuterMass
