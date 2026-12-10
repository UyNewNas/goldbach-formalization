import ReciprocalActualZeroGcdSum
import Mathlib.NumberTheory.Divisors

namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Isolate the finite arithmetic part of the original harmonic estimate,
without importing the analytic Fourier or logarithm dependency closure. -/
theorem reciprocal_pair_gcd_harmonic_finite_le (A U : ℕ) (hA : 0 < A) :
    (∑ a ∈ Icc 1 U, (a.gcd A : ℝ)/(a : ℝ)) ≤
      (A.divisors.card : ℝ) * (∑ a ∈ Icc 1 U, (1 : ℝ)/a) := by
  classical
  let R := Icc 1 U
  have hp (a : ℕ) (ha : a ∈ R) :
      (a.gcd A : ℝ)/(a : ℝ) ≤
        ∑ d ∈ A.divisors, if d ∣ a then (d : ℝ)/a else 0 := by
    have hg : a.gcd A ∈ A.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hA.ne'⟩
    have hh := single_le_sum (f := fun d : ℕ => if d ∣ a then (d : ℝ)/a else 0)
      (fun d _ => by
        by_cases h : d ∣ a
        · rw [if_pos h]
          exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        · rw [if_neg h]) hg
    simpa only [if_pos (Nat.gcd_dvd_left a A)] using hh
  have hmultiple (d : ℕ) (hd : d ∈ A.divisors) :
      (∑ a ∈ R.filter (fun a => d ∣ a), (d : ℝ)/a) ≤
        ∑ a ∈ R, (1 : ℝ)/a := by
    let S := R.filter (fun a => d ∣ a)
    let G (a : ℕ) := a/d
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hrec (a : ℕ) (ha : a ∈ S) : d*G a = a :=
      Nat.mul_div_cancel' (mem_filter.mp ha).2
    have hinj : Set.InjOn G (↑S : Set ℕ) := by
      intro a ha b hb h
      rw [← hrec a ha, ← hrec b hb, h]
    have hsub : S.image G ⊆ R := by
      intro k hk
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
      obtain ⟨haR,_⟩ := mem_filter.mp ha
      have ha1 := (mem_Icc.mp haR).1
      have haU := (mem_Icc.mp haR).2
      have hpos : 0 < G a := by
        apply Nat.pos_of_ne_zero
        intro hz
        have hr := hrec a ha
        rw [hz, Nat.mul_zero] at hr
        omega
      exact mem_Icc.mpr ⟨hpos, (Nat.div_le_self _ _).trans haU⟩
    change (∑ a ∈ S, (d : ℝ)/a) ≤ _
    calc
      _ = ∑ a ∈ S, (1 : ℝ)/(G a : ℕ) := by
        apply sum_congr rfl
        intro a ha
        have hc : (d : ℝ) * (G a : ℝ) = (a : ℝ) := by
          rw [← Nat.cast_mul,hrec a ha]
        calc
          (d : ℝ)/a = (d : ℝ)/((d : ℝ)*(G a : ℝ)) := by rw [hc]
          _ = ((d : ℝ)*1)/((d : ℝ)*(G a : ℝ)) := by rw [mul_one]
          _ = ((d : ℝ)/d)*((1 : ℝ)/(G a : ℝ)) := by rw [div_mul_div_comm]
          _ = (1 : ℝ)/(G a : ℕ) := by
            rw [div_self (ne_of_gt (Nat.cast_pos.mpr hdpos)), one_mul]
      _ = ∑ k ∈ S.image G, (1 : ℝ)/k := (sum_image (f := fun k : ℕ => (1 : ℝ)/k) hinj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
  change (∑ a ∈ R, (a.gcd A : ℝ)/a) ≤ _
  calc
    _ ≤ ∑ a ∈ R, ∑ d ∈ A.divisors, if d ∣ a then (d : ℝ)/a else 0 :=
      sum_le_sum hp
    _ = ∑ d ∈ A.divisors, ∑ a ∈ R.filter (fun a => d ∣ a), (d : ℝ)/a := by
      rw [sum_comm]
      exact sum_congr rfl (fun d _ => (sum_filter _ _).symm)
    _ ≤ ∑ _d ∈ A.divisors, ∑ a ∈ R, (1 : ℝ)/a := sum_le_sum hmultiple
    _ = _ := by simp only [sum_const, nsmul_eq_mul, R]

/-- Consume the checked actual zero gcd sum with the finite harmonic bound. -/
theorem reciprocal_actual_zero_gcd_sum_harmonic_le (d A U : ℕ)
    (hd : 0 < d) (hA : 0 < A) :
    (∑ n ∈ Icc 1 U, ∑ n' ∈ Icc 1 U,
      let g := n.gcd n'
      let a := n/g
      let b := n'/g
      let L := (d*n).lcm (d*n')
      (L.gcd (A*(max a b-min a b)) : ℝ)/L) ≤
      (U : ℝ)*((A.divisors.card : ℝ)*(∑ a ∈ Icc 1 U, (1 : ℝ)/a))^2 := by
  refine (reciprocal_actual_zero_gcd_sum_le d A U hd).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h := reciprocal_pair_gcd_harmonic_finite_le A U hA
  have hp : 0 ≤ ∑ a ∈ Icc 1 U, (a.gcd A : ℝ)/a :=
    sum_nonneg (fun a _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [pow_two,pow_two]
  exact mul_le_mul h h hp (hp.trans h)

end
end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocal_pair_gcd_harmonic_finite_le
#print axioms ImbalancedChen.Part3.reciprocal_actual_zero_gcd_sum_harmonic_le
