import Mathlib.Tactic

/-! F076.2: repeated-slot payment on the positive reciprocal mass.
A repeated pair is charged once by its diagonal; any other fixed
slots keep their original positive product mass. -/
namespace ImbalancedChen.F076V4RepeatedSlots
open scoped BigOperators
noncomputable section

theorem diagonal_mass_le (P Q : Finset ℕ) (z : ℝ) (hz : 0<z)
    (hcap : ∀ p ∈ P, z≤(p:ℝ)) :
    (∑ p ∈ P ∩ Q, (1/(p:ℝ))^2) ≤
      (1/z)*(∑ p ∈ P,1/(p:ℝ)) := by
  classical
  calc
    _ ≤ ∑ p ∈ P ∩ Q, (1/z)*(1/(p:ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpP := (Finset.mem_inter.mp hp).1
      have h := one_div_le_one_div_of_le hz (hcap p hpP)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ = (1/z)*(∑ p ∈ P ∩ Q,1/(p:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.inter_subset_left
      · intros
        positivity

theorem repeated_pair_payment (P Q : Finset ℕ) (z C R : ℝ)
    (hz : 0<z) (_hC : 0≤C) (hR : 0≤R)
    (hcap : ∀ p ∈ P, z≤(p:ℝ))
    (hm : (∑ p ∈ P,1/(p:ℝ))≤C) :
    R*(∑ p ∈ P ∩ Q,(1/(p:ℝ))^2) ≤ R*C/z := by
  have h := (diagonal_mass_le P Q z hz hcap).trans
    (mul_le_mul_of_nonneg_left hm (by positivity : 0≤1/z))
  calc
    _ ≤ R*((1/z)*C) := mul_le_mul_of_nonneg_left h hR
    _ = _ := by ring

/-- A fixed finite collection of pair collisions costs at most the
sum of the individual positive bounds, with overlap safely retained. -/
theorem finite_pair_payment {I : Type*} (pairs : Finset I)
    (mass bound : I → ℝ) (h : ∀ i ∈ pairs,mass i≤bound i) :
    (∑ i ∈ pairs,mass i)≤∑ i ∈ pairs,bound i := Finset.sum_le_sum h

#print axioms diagonal_mass_le
#print axioms repeated_pair_payment
end
end ImbalancedChen.F076V4RepeatedSlots
