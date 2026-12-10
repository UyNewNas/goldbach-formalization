import ReciprocalPhysicalPairBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ImbalancedChen.Part3
noncomputable section

/-- In the physical pair phase, the real numerator over the common
denominator is exactly the difference of the two reciprocal physical
denominators. A common lower bound on both denominators therefore controls
the Abel variation uniformly over the retained row. -/
theorem reciprocal_actual_pair_phase_ratio_le
    (d n n' N Dmin : ℕ) (k : ℤ)
    (hd : 0 < d) (hn : 0 < n) (hn' : 0 < n')
    (hDmin : 0 < Dmin)
    (hDn : Dmin ≤ d*n) (hDn' : Dmin ≤ d*n') :
    let g := n.gcd n'
    let a := n/g
    let b := n'/g
    let L := (d*n).lcm (d*n')
    let C := (N : ℤ)*k*((b : ℤ)-(a : ℤ))
    |(C : ℝ)|/(L : ℝ) ≤ (N : ℝ)*|(k : ℝ)|/(Dmin : ℝ) := by
  let g := n.gcd n'
  let a := n/g
  let b := n'/g
  let L := (d*n).lcm (d*n')
  let C := (N : ℤ)*k*((b : ℤ)-(a : ℤ))
  have hg : 0 < g :=
    Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left n n') hn
  have hga : g*a = n := by
    dsimp [a]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left n n')
  have hgb : g*b = n' := by
    dsimp [b]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right n n')
  have ha : 0 < a :=
    Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n n')) hg
  have hb : 0 < b :=
    Nat.div_pos (Nat.le_of_dvd hn' (Nat.gcd_dvd_right n n')) hg
  have hla : n.lcm n' = n*b := by
    change n.lcm n' = n*(n'/n.gcd n')
    rw [← Nat.mul_div_assoc n (Nat.gcd_dvd_right n n'), Nat.lcm_eq_mul_div]
  have hL : L = (d*g)*(a*b) := by
    calc
      L = d*(n*b) := by
        change (d*n).lcm (d*n') = d*(n*b)
        rw [Nat.lcm_mul_left, hla]
      _ = (d*g)*(a*b) := by
        rw [← hga]
        ring
  have hdn : (d*n : ℝ) = (d*g : ℝ)*(a : ℝ) := by
    calc
      (d*n : ℝ) = (d*(g*a) : ℝ) := by rw [hga]
      _ = (d*g : ℝ)*(a : ℝ) := by push_cast; ring
  have hdn' : (d*n' : ℝ) = (d*g : ℝ)*(b : ℝ) := by
    calc
      (d*n' : ℝ) = (d*(g*b) : ℝ) := by rw [hgb]
      _ = (d*g : ℝ)*(b : ℝ) := by push_cast; ring
  have hdg0 : (d*g : ℝ) ≠ 0 := by positivity
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hCratio :
      (C : ℝ)/(L : ℝ) =
        (N : ℝ)*(k : ℝ)*
          ((1 : ℝ)/(d*n : ℝ) - (1 : ℝ)/(d*n' : ℝ)) := by
    dsimp [C]
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub]
    rw [hL, hdn, hdn']
    push_cast
    field_simp [hdg0, ha0, hb0]
    ring
  have hDminR : (0 : ℝ) < Dmin := by exact_mod_cast hDmin
  have hDnR : (Dmin : ℝ) ≤ (d*n : ℝ) := by exact_mod_cast hDn
  have hDn'R : (Dmin : ℝ) ≤ (d*n' : ℝ) := by exact_mod_cast hDn'
  have hrecip1 : 0 ≤ (1 : ℝ)/(d*n : ℝ) := by positivity
  have hrecip1le :
      (1 : ℝ)/(d*n : ℝ) ≤ (1 : ℝ)/(Dmin : ℝ) :=
    one_div_le_one_div_of_le hDminR hDnR
  have hrecip2 : 0 ≤ (1 : ℝ)/(d*n' : ℝ) := by positivity
  have hrecip2le :
      (1 : ℝ)/(d*n' : ℝ) ≤ (1 : ℝ)/(Dmin : ℝ) :=
    one_div_le_one_div_of_le hDminR hDn'R
  have hdiff :
      |(1 : ℝ)/(d*n : ℝ) - (1 : ℝ)/(d*n' : ℝ)| ≤
        (1 : ℝ)/(Dmin : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have hCratioAbs :
      |(C : ℝ)/(L : ℝ)| ≤ (N : ℝ)*|(k : ℝ)|/(Dmin : ℝ) := by
    rw [hCratio, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    calc
      _ = (N : ℝ)*|(k : ℝ)|*
          |(1 : ℝ)/(d*n : ℝ) - (1 : ℝ)/(d*n' : ℝ)| := by ring
      _ ≤ (N : ℝ)*|(k : ℝ)|*((1 : ℝ)/(Dmin : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = _ := by ring
  have hLpos : (0 : ℝ) < L := by
    rw [hL]
    positivity
  have hAbsDiv :
      |(C : ℝ)/(L : ℝ)| = |(C : ℝ)|/(L : ℝ) := by
    rw [abs_div, abs_of_pos hLpos]
  rw [← hAbsDiv]
  exact hCratioAbs

end
end ImbalancedChen.Part3

#print axioms ImbalancedChen.Part3.reciprocal_actual_pair_phase_ratio_le
