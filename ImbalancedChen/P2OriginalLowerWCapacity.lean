import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Frozen coefficient appendix, lines 48--79, 142--159 and 176--187.
The W alternative uses the original physical-to-auxiliary reserve and
local rescaling, not a selected tent mask. These are endpoint arithmetic
suppliers, not a complete lower-policy or signed PP theorem. -/
namespace ImbalancedChen.P2OriginalLowerWCapacity
noncomputable section

/-- The original W reserves survive an explicit sufficiently small local
rescaling and covering inflation. Both upper lines remain present. -/
theorem rescaled_W_reserves
    (e kappa zeta q0 ell t1 t2 t3 : ℝ)
    (he : 0 < e) (hemax : e ≤ 1/384)
    (_hk : 0 ≤ kappa) (hkmax : kappa ≤ e/4)
    (hz : 0 ≤ zeta) (hzmax : zeta ≤ e/32)
    (hq : 1 ≤ q0) (hqmax : q0 ≤ 1+kappa)
    (ht3 : 0 ≤ t3) (ht3max : t3 ≤ 19/125)
    (hW : ell + e ≤ 153/256 - 3*t3/8)
    (hA : 9*e/20 ≤ ell-(1+t1)/2)
    (h2 : 3/256 ≤ 1-ell-2*t2)
    (h3 : (235/96 : ℝ)*e ≤
      min ((32-39*ell)/34) ((2-2*ell-7*(1+3*kappa)/32)/3) -
        (2*ell-1)-t3) :
    let theta := q0*ell+2*zeta
    let v := 2*theta-1
    let u := min ((32-39*theta)/34) ((2-2*theta-7*(1+3*kappa)/32)/3)
    q0*t1 < v ∧ 2*(q0*t2) < 1-theta-2*zeta ∧ q0*t3 < u-v := by
  dsimp only
  have hqnonneg : 0 ≤ q0 := by linarith
  have hqpos : 0 < q0 := by linarith
  have hqm : 0 ≤ q0-1 := by linarith
  have heprod : 0 < q0*e := mul_pos hqpos he
  have hfirst := mul_le_mul_of_nonneg_left hA hqnonneg
  have hsecond := mul_le_mul_of_nonneg_left h2 hqnonneg
  have hsmall : q0-1+4*zeta < q0*(3/256) := by linarith
  have hell : ell ≤ 153/256 := by linarith
  have hprod := mul_le_mul_of_nonneg_left hell hqm
  have htheta : q0*ell+2*zeta-ell ≤ (153/256)*(e/4)+2*(e/32) := by
    nlinarith
  have hprod3 := mul_le_mul_of_nonneg_left ht3max hqm
  have htprod : q0*t3-t3 ≤ (19/125)*(e/4) := by nlinarith
  have hmin : (235/96 : ℝ)*e+(2*ell-1)+t3 ≤
      min ((32-39*ell)/34) ((2-2*ell-7*(1+3*kappa)/32)/3) := by linarith
  obtain ⟨hb1,hb2⟩ := le_min_iff.mp hmin
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · apply lt_sub_iff_add_lt.mpr
    exact lt_min (by linarith) (by linarith)

/-- Place the first (largest) endpoint in the original medium capacity.
The second endpoint fits at least one of the two other capacities. -/
theorem W_initialize (theta zeta a t1 t2 : ℝ)
    (hfirst : t1 ≤ 2*theta-1)
    (hsecond : 2*t2 ≤ 1-theta-2*zeta) :
    t1 ≤ 2*theta-1 ∧
      (t2 ≤ a ∨ t2 ≤ theta-2*zeta-a-(2*theta-1)) := by
  refine ⟨hfirst, ?_⟩
  by_cases h : t2 ≤ a
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- At the first failed slot the original middle product is promoted
to b+c, with the two original residual capacities still legal.
All variables here are logs of the endpoint products, to base x. -/
theorem W_first_failure (theta zeta a u l b r c : ℝ)
    (hl : l ≤ a) (hb : b ≤ 2*theta-1)
    (hc : c ≤ u-(2*theta-1))
    (hfailL : a < l+c) (hfailM : 2*theta-1 < b+c)
    (hfull : l+b+r+2*c ≤ theta-2*zeta) :
    2*theta-1 < b+c ∧ b+c ≤ u ∧
      0 ≤ a-l ∧ 0 < theta-2*zeta-a-(b+c)-r ∧
      (a-l)+(theta-2*zeta-a-(b+c)-r) =
        theta-2*zeta-(l+b+r+c) := by
  refine ⟨hfailM, by linarith, by linarith, by linarith, by ring⟩

end
end ImbalancedChen.P2OriginalLowerWCapacity

