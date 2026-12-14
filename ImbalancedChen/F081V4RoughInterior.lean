import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ImbalancedChen.F079V4ThinBandPrice

/-! F081.5.rev1: local algebra for the fixed finite-rank rough-number
expansion. The uniform PNT/Mertens limit, affine change of variables,
factorial tuple quotient and delay-integral identity remain to bind. -/
namespace ImbalancedChen.F081V4RoughInterior

theorem rank_bound {y X V : ℝ} (hy : 1 < y) (j : ℕ)
    (hp : y^j ≤ X) (hX : X ≤ y^V) : (j : ℝ) ≤ V := by
  by_contra! h
  have hh := Real.rpow_lt_rpow_of_exponent_lt hy h
  rw [Real.rpow_natCast] at hh
  exact (not_lt_of_ge (hp.trans hX)) hh

/-- The eliminated last coordinate has weight v - sum of retained ones.
The last-coordinate exchange is an involution, preserving the total. -/
def exchange (v S x : ℝ) : ℝ := v-S-x

theorem exchange_involutive (v S x : ℝ) :
    exchange v S (exchange v S x) = x := by
  unfold exchange
  ring

theorem exchange_domain {v S x : ℝ} :
    (1 ≤ x ∧ x ≤ v-S-1) ↔
      (1 ≤ exchange v S x ∧ exchange v S x ≤ v-S-1) := by
  unfold exchange
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem exchange_distance (v S x x' : ℝ) :
    |exchange v S x - exchange v S x'| = |x-x'| := by
  have h : exchange v S x - exchange v S x' = x'-x := by
    unfold exchange
    ring
  rw [h, abs_sub_comm]

/-- Symmetric sum of all eliminated-coordinate kernels, before taking
any integral. This does not by itself justify changing variables. -/
theorem reciprocal_symmetry {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → ℝ) (ht : ∀ i, 0 < t i) :
    (∑ i, 1 / ∏ k ∈ (Finset.univ : Finset ι).erase i, t k) =
      (∑ i, t i) / ∏ i, t i := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hpos : 0 < ∏ k ∈ (Finset.univ : Finset ι).erase i, t k :=
    Finset.prod_pos fun k _ => ht k
  have he : (∏ k ∈ (Finset.univ : Finset ι).erase i, t k) * t i =
      ∏ k, t k := Finset.prod_erase_mul _ _ hi
  rw [← he]
  field_simp [hpos.ne', (ht i).ne']

/-- Harmonic coordinate strip: if the last free prime has exponent
v-S-x, the critical band has width delta, independent of v and S. -/
theorem last_slot_strip {v S x delta : ℝ} :
    (1 ≤ v-S-x ∧ v-S-x < 1+delta) ↔
      (v-S-1-delta < x ∧ x ≤ v-S-1) := by
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem last_slot_width (v S delta : ℝ) :
    (v-S-1) - (v-S-1-delta) = delta := by ring

/-- The exact same integral repeated j times cancels one factorial.
The identity is used only after the actual symmetry and integral
transport have been justified. -/
theorem factorial_cancel (j : ℕ) (I : ℝ) :
    ((j+1 : ℕ) : ℝ) * I / ((j+1).factorial : ℝ) =
      I / (j.factorial : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hj : ((j+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hj,hf]


/-- The last-slot critical strip has exactly the prime band
(N^(v-S-1-delta), N^(v-S-1)]. Its shifted reciprocal-prime price is
O(delta), with the explicit constant C/(v-S-1-delta). -/
theorem last_slot_band_price {v S delta C : ℝ}
    (hu : 0<v-S-1-delta) (hdelta : 0<delta) (hC : 0≤C) :
    Tendsto (fun N : ℕ =>
      C*F079V4ThinBandPrice.shiftedMass N (v-S-1-delta) (v-S-1))
      atTop (nhds (C*Real.log ((v-S-1)/(v-S-1-delta)))) ∧
    C*Real.log ((v-S-1)/(v-S-1-delta))≤
      C*(delta/(v-S-1-delta)) := by
  have h := F079V4ThinBandPrice.scaled_thin_band_limit
    hu hdelta hC
  have heq : (v-S-1-delta)+delta=v-S-1 := by ring
  simpa [heq] using h

#print axioms rank_bound
#print axioms exchange_domain
#print axioms reciprocal_symmetry
#print axioms last_slot_strip
#print axioms factorial_cancel
#print axioms last_slot_band_price
end ImbalancedChen.F081V4RoughInterior
