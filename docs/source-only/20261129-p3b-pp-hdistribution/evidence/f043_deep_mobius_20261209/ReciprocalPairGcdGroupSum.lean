import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import ReciprocalActualPairZeroGcd

namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Reindex the actual positive long-variable pairs by their gcd and
reduced factors. Enlarge only the nonnegative gcd majorant, so the
uniform harmonic estimate needs no dependent fibre finsets. -/
theorem reciprocal_pair_gcd_group_sum_le (A U : ℕ) :
    (∑ n ∈ Icc 1 U, ∑ n' ∈ Icc 1 U,
      (((n / n.gcd n').gcd A : ℝ)/(n / n.gcd n' : ℕ)) *
      (((n' / n.gcd n').gcd A : ℝ)/(n' / n.gcd n' : ℕ))) ≤
      (U : ℝ) * (∑ a ∈ Icc 1 U, (a.gcd A : ℝ)/(a : ℝ))^2 := by
  classical
  let R : Finset ℕ := Icc 1 U
  let F (a : ℕ) : ℝ := (a.gcd A : ℝ)/(a : ℝ)
  let G (p : ℕ × ℕ) : ℕ × ℕ × ℕ :=
    (p.1.gcd p.2, p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2)
  let W (z : ℕ × ℕ × ℕ) : ℝ := F z.2.1 * F z.2.2
  have hrec1 (p : ℕ × ℕ) : (G p).1 * (G p).2.1 = p.1 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hrec2 (p : ℕ × ℕ) : (G p).1 * (G p).2.2 = p.2 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hinj : Set.InjOn G (↑(R.product R) : Set (ℕ × ℕ)) := by
    intro p _ p' _ h
    apply Prod.ext
    · rw [← hrec1 p, ← hrec1 p', h]
    · rw [← hrec2 p, ← hrec2 p', h]
  have hsub : (R.product R).image G ⊆ R.product (R.product R) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hp1,hp2⟩ := mem_product.mp hp
    have hn : 0 < p.1 := (mem_Icc.mp hp1).1
    have hn' : 0 < p.2 := (mem_Icc.mp hp2).1
    have hu := (mem_Icc.mp hp1).2
    have hu' := (mem_Icc.mp hp2).2
    apply mem_product.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hn,
        (Nat.gcd_le_left _ hn).trans hu⟩, mem_product.mpr ⟨?_,?_⟩⟩
    · exact mem_Icc.mpr ⟨Nat.div_gcd_pos_of_pos_left _ hn,
        (Nat.div_le_self _ _).trans hu⟩
    · exact mem_Icc.mpr ⟨Nat.div_gcd_pos_of_pos_right _ hn',
        (Nat.div_le_self _ _).trans hu'⟩
  have hW (z : ℕ × ℕ × ℕ) : 0 ≤ W z :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  change (∑ n ∈ R, ∑ n' ∈ R, W (G (n,n'))) ≤
    (U : ℝ)*(∑ a ∈ R, F a)^2
  calc
    _ = ∑ p ∈ R.product R, W (G p) := (sum_product R R _).symm
    _ = ∑ z ∈ (R.product R).image G, W z :=
      (sum_image hinj).symm
    _ ≤ ∑ z ∈ R.product (R.product R), W z :=
      sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hW z)
    _ = ∑ _g ∈ R, ∑ a ∈ R, ∑ b ∈ R, F a * F b := by
      refine (sum_product R (R.product R) W).trans ?_
      apply sum_congr rfl
      intro g _
      exact sum_product R R (fun p => F p.1 * F p.2)
    _ = ∑ _g ∈ R, (∑ a ∈ R, F a)^2 := by
      apply sum_congr rfl
      intro g _
      rw [pow_two, sum_mul_sum]
    _ = _ := by simp [R, Nat.card_Icc, nsmul_eq_mul]

end
end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocal_pair_gcd_group_sum_le
