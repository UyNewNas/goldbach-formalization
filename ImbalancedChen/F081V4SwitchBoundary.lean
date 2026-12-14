import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import ImbalancedChen.F079V4ThinBandPrice

/-! F081.5.rev2/.rev3: local critical-strip and unit-fibre obligations.
Analytic prime-count and harmonic-sum limits on actual marked families
are still to be supplied. No estimates for arbitrary measurable sets. -/
namespace ImbalancedChen.F081V4SwitchBoundary

/-- Below the square of the rough cutoff a nonunit rough quotient is
a single prime, including the critical face at X=y. -/
theorem critical_rough_prime {n : ℕ} {y X : ℝ}
    (hn : 1 < n) (hy : 0 < y) (hX : (n : ℝ) ≤ X)
    (hsmall : X < y*y)
    (rough : ∀ p : ℕ, Nat.Prime p → p ∣ n → y ≤ (p : ℝ)) :
    Nat.Prime n := by
  by_contra hnp
  let p := n.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  obtain ⟨m,hm⟩ := hpd
  have hm1 : m ≠ 1 := by
    intro he
    apply hnp
    rw [hm,he,mul_one]
    exact hp
  let q := m.minFac
  have hq : Nat.Prime q := Nat.minFac_prime hm1
  have hqd : q ∣ m := Nat.minFac_dvd m
  have hqn : q ∣ n := by
    rw [hm]
    exact dvd_mul_of_dvd_right hqd p
  have hmpos : 0 < m := by
    by_contra! hz
    have hm0 : m = 0 := by omega
    rw [hm,hm0,mul_zero] at hn
    omega
  have hqm : q ≤ m := Nat.le_of_dvd hmpos hqd
  have hpy := rough p hp (by exact ⟨m,hm⟩)
  have hqy := rough q hq hqn
  have hmy : y ≤ (m : ℝ) := hqy.trans (by exact_mod_cast hqm)
  have hprod : y*y ≤ (p : ℝ)*(m : ℝ) :=
    mul_le_mul hpy hmy hy.le (by positivity)
  have hcast : (n : ℝ) = (p : ℝ)*(m : ℝ) := by exact_mod_cast hm
  linarith only [hprod,hcast,hX,hsmall]

/-- w is independent of the last explicit slot x. The critical band
0 <= alpha - S - x - w < eta*w has exact width eta*w. -/
theorem critical_band_iff {alpha S x w eta : ℝ} :
    (0 ≤ alpha-S-x-w ∧ alpha-S-x-w < eta*w) ↔
      (alpha-S-w-eta*w < x ∧ x ≤ alpha-S-w) := by
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem critical_band_width {alpha S w eta : ℝ} :
    (alpha-S-w) - (alpha-S-w-eta*w) = eta*w := by ring

/-- A five- or six-slot unit surface cannot be discarded using the
four-slot exclusion bound. This lemma is only for rank <=4. -/
theorem short_switch_no_unit {r s alpha U : ℝ} (hs : 2<s)
    (hr : r≤4) (ha : 2≤alpha) (hU : U≤r/s) : U<alpha := by
  have hspos : 0<s := by linarith
  have hdiv : r/s<2 := (div_lt_iff₀ hspos).2 (by linarith)
  linarith

theorem bad_pair_no_unit {a2 u v alpha : ℝ}
    (ha2 : a2<1/2) (hu : u≤a2) (hv : v≤a2) (ha : 2≤alpha) :
    u+v<alpha := by linarith

theorem bad_pair_rough_argument {s0 a2 u v alpha : ℝ}
    (hs0 : 0<s0) (ha : 2≤alpha) (hu : u≤a2) (hv : v≤a2)
    (hg : 2<s0*(2-2*a2)) :
    2<s0*(alpha-u-v) := by
  have h := mul_le_mul_of_nonneg_left
    (show 2-2*a2≤alpha-u-v by linarith) hs0.le
  exact hg.trans_le h

/-- Unit surface: eliminating one coordinate leaves slope -1 at a
fixed band edge and -2 at a neighbouring order edge. -/
theorem unit_edge_affine (alpha S x edge : ℝ) :
    (alpha-S-x)-edge = alpha-S-edge-x ∧
    (alpha-S-x)-x = alpha-S-2*x := by constructor <;> ring

theorem unit_reciprocal_bound {u phi : ℝ} (hphi : 0<phi)
    (hu : 1/phi≤u) : 1/u≤phi := by
  have hup : 0<u := (one_div_pos.mpr hphi).trans_le hu
  have hh := (div_le_iff₀ hphi).1 hu
  exact (div_le_iff₀ hup).2 (by nlinarith only [hh])


/-- The exact critical face in the switched W2 variable is a prime
exponent band of width eta*w. Its shifted reciprocal-prime price is
bounded by C*eta*w/(alpha-S-w-eta*w). -/
theorem critical_band_prime_price {alpha S w eta C : ℝ}
    (hleft : 0<alpha-S-w-eta*w) (heta : 0<eta)
    (hw : 0<w) (hC : 0≤C) :
    Tendsto (fun N : ℕ =>
      C*F079V4ThinBandPrice.shiftedMass N
        (alpha-S-w-eta*w) (alpha-S-w))
      atTop (nhds
        (C*Real.log ((alpha-S-w)/(alpha-S-w-eta*w)))) ∧
    C*Real.log ((alpha-S-w)/(alpha-S-w-eta*w))≤
      C*(eta*w/(alpha-S-w-eta*w)) := by
  have hdelta : 0<eta*w := mul_pos heta hw
  have heq : (alpha-S-w-eta*w)+eta*w=alpha-S-w := by ring
  have h := F079V4ThinBandPrice.scaled_thin_band_limit
    hleft hdelta hC
  simpa [heq] using h

#print axioms critical_rough_prime
#print axioms critical_band_iff
#print axioms short_switch_no_unit
#print axioms bad_pair_rough_argument
#print axioms unit_edge_affine
#print axioms unit_reciprocal_bound
#print axioms critical_band_prime_price
end ImbalancedChen.F081V4SwitchBoundary
