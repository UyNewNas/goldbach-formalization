import ImbalancedChen.CenterPrimeTail
import ImbalancedChen.F076V4EulerBinding
import Mathlib.Tactic

/-! F076.2: the exact collision factor in the original singular-series
normalization is controlled by the existing finite omitted-prime
correction. No prime-counting estimate is introduced. -/
namespace ImbalancedChen.F076V4CollisionCorrection
open F076V4EulerBinding
open scoped BigOperators
noncomputable section

def collisionSet (N : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun p => p ∣ N)

def collisionCorrectionProduct (N : ℕ) (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, collisionPrimeFactor N p

theorem collision_product_eq_filter (N : ℕ) (S : Finset ℕ) :
    collisionCorrectionProduct N S =
      ∏ p ∈ collisionSet N S, ((p:ℝ)-2)/((p:ℝ)-1) := by
  classical
  unfold collisionCorrectionProduct collisionSet collisionPrimeFactor
  rw [Finset.prod_filter]

/-- Every selected collision is one of the manuscript's omitted odd
prime divisors once the original fixed positive lower cutoff is imposed. -/
theorem collisionSet_subset_tail {N z : ℕ} {S : Finset ℕ}
    (hN : N ≠ 0) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hodd : ∀ p ∈ S, 2 < p) (hcap : ∀ p ∈ S, z ≤ p) :
    collisionSet N S ⊆ oddPrimeDivisorsTail N z := by
  intro p hp
  obtain ⟨hpS,hpN⟩ := Finset.mem_filter.mp hp
  exact (mem_oddPrimeDivisorsTail hN).2
    ⟨hprime p hpS,hodd p hpS,hpN,hcap p hpS⟩

theorem finite_prod_le_prod_of_subset_of_one_le
    {α : Type*} {s t : Finset α} {f : α → ℝ}
    (hst : s ⊆ t) (hf : ∀ a ∈ t, 1 ≤ f a) :
    (∏ a ∈ s, f a) ≤ ∏ a ∈ t, f a := by
  classical
  have hfilter : t.filter (fun a => a ∈ s) = s := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨hst h,h⟩
  rw [← hfilter,Finset.prod_filter]
  apply Finset.prod_le_prod
  · intro a ha
    by_cases hs : a ∈ s
    · simpa only [hs,if_true] using (zero_le_one.trans (hf a ha))
    · simpa only [hs,if_false] using (zero_le_one : (0:ℝ)≤1)
  · intro a ha
    by_cases hs : a ∈ s
    · simpa only [hs,if_true] using (le_rfl : f a≤f a)
    · simpa only [hs,if_false] using (hf a ha)

/-- The selected collision correction is never smaller than the
reciprocal of the full omitted-prime correction. -/
theorem collision_product_lower_bound {N z : ℕ} {S : Finset ℕ}
    (hN : N ≠ 0) (_hz : 2 < z)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hodd : ∀ p ∈ S, 2 < p) (hcap : ∀ p ∈ S, z ≤ p) :
    1 / centerPrimeTailCorrection N z ≤ collisionCorrectionProduct N S := by
  classical
  let T := collisionSet N S
  have hsub : T ⊆ oddPrimeDivisorsTail N z :=
    collisionSet_subset_tail hN hprime hodd hcap
  have hfactor : ∀ p ∈ oddPrimeDivisorsTail N z,
      1 ≤ ((p:ℝ)-1)/((p:ℝ)-2) := by
    intro p hp
    obtain ⟨_,hp2,_,_⟩ := (mem_oddPrimeDivisorsTail hN).mp hp
    exact one_le_centerPrimeFactor hp2
  have hprodle :
      (∏ p ∈ T, ((p:ℝ)-1)/((p:ℝ)-2)) ≤ centerPrimeTailCorrection N z := by
    unfold centerPrimeTailCorrection
    exact finite_prod_le_prod_of_subset_of_one_le hsub hfactor
  have hTge : 1 ≤ ∏ p ∈ T, ((p:ℝ)-1)/((p:ℝ)-2) := by
    apply Finset.one_le_prod
    intro p hp
    exact one_le_centerPrimeFactor ((mem_oddPrimeDivisorsTail hN).mp (hsub hp)).2.1
  have hTpos : 0 < ∏ p ∈ T, ((p:ℝ)-1)/((p:ℝ)-2) := lt_of_lt_of_le zero_lt_one hTge
  have hcancel :
      (∏ p ∈ T, ((p:ℝ)-2)/((p:ℝ)-1)) *
        (∏ p ∈ T, ((p:ℝ)-1)/((p:ℝ)-2)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hp
    have hp2 : (p:ℝ)-2 ≠ 0 := by
      have hpr : (2:ℝ)<(p:ℝ) := by
        exact_mod_cast ((mem_oddPrimeDivisorsTail hN).mp (hsub hp)).2.1
      linarith
    have hp1 : (p:ℝ)-1 ≠ 0 := by
      have hpr : (2:ℝ)<(p:ℝ) := by
        exact_mod_cast ((mem_oddPrimeDivisorsTail hN).mp (hsub hp)).2.1
      linarith
    field_simp [hp1,hp2]
  have hcollision :
      (∏ p ∈ T, ((p:ℝ)-2)/((p:ℝ)-1)) =
        1 / (∏ p ∈ T, ((p:ℝ)-1)/((p:ℝ)-2)) := by
    apply (eq_div_iff hTpos.ne').2
    simpa [mul_comm] using hcancel
  calc
    1 / centerPrimeTailCorrection N z ≤
        1 / (∏ p ∈ T, ((p:ℝ)-1)/((p:ℝ)-2)) :=
      one_div_le_one_div_of_le hTpos hprodle
    _ = collisionCorrectionProduct N S := by
      rw [← hcollision,collision_product_eq_filter]

/-- Hence the total relative collision loss is bounded by the
already certified omitted-prime correction minus one. -/
theorem collision_loss_le_tail_error {N z : ℕ} {S : Finset ℕ}
    (hN : N ≠ 0) (hz : 2 < z)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hodd : ∀ p ∈ S, 2 < p) (hcap : ∀ p ∈ S, z ≤ p) :
    1 - collisionCorrectionProduct N S ≤
      centerPrimeTailCorrection N z - 1 := by
  have hlower := collision_product_lower_bound hN hz hprime hodd hcap
  have htail : 1 ≤ centerPrimeTailCorrection N z :=
    one_le_centerPrimeTailCorrection N z
  have hupper : collisionCorrectionProduct N S ≤ 1 := by
    unfold collisionCorrectionProduct
    apply Finset.prod_le_one
    · intro p hp
      by_cases hd : p ∣ N
      · have hpr : (2:ℝ)<(p:ℝ) := by exact_mod_cast (hodd p hp)
        have hp1 : 0 < (p:ℝ)-1 := by linarith
        have hp2 : 0 < (p:ℝ)-2 := by linarith
        simp [collisionPrimeFactor,hd]
        exact div_nonneg hp2.le hp1.le
      · simp [collisionPrimeFactor,hd]
    · intro p hp
      by_cases hd : p ∣ N
      · have hpr : (2:ℝ)<(p:ℝ) := by exact_mod_cast (hodd p hp)
        have hp1 : 0 < (p:ℝ)-1 := by linarith
        have hp2 : 0 < (p:ℝ)-2 := by linarith
        simp [collisionPrimeFactor,hd]
        exact (div_le_one hp1).2 (by linarith)
      · simp [collisionPrimeFactor,hd]
  have hmul : 1 ≤ centerPrimeTailCorrection N z * collisionCorrectionProduct N S := by
    simpa only [mul_comm (collisionCorrectionProduct N S)] using
      (div_le_iff₀ (show 0<centerPrimeTailCorrection N z by linarith)).mp hlower
  have hcross : 0 ≤ (centerPrimeTailCorrection N z-1) *
      (1-collisionCorrectionProduct N S) :=
    mul_nonneg (sub_nonneg.mpr htail) (sub_nonneg.mpr hupper)
  nlinarith

#print axioms collision_product_lower_bound

/-- Explicit finite loss budget for any fixed positive exponent cap,
using the existing omitted-prime cardinality theorem. The hypothesis
N < z^(k+1) is discharged by choosing a fixed k before N. -/
theorem collision_loss_le_cap {N z k : ℕ} {S : Finset ℕ}
    (hN : 0 < N) (hz : 4 ≤ z) (hpow : N < z^(k+1))
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hodd : ∀ p ∈ S, 2 < p) (hcap : ∀ p ∈ S, z ≤ p) :
    1 - collisionCorrectionProduct N S ≤
      ((2:ℝ)^k-1)* (2/(z:ℝ)) := by
  have hz2 : 2 < z := by omega
  have hzr : (4:ℝ) ≤ (z:ℝ) := by exact_mod_cast hz
  have hpos : 0 < (z:ℝ)-2 := by linarith
  have hzpos : 0 < (z:ℝ) := by linarith
  have hx0 : 0 ≤ 1/((z:ℝ)-2) := by positivity
  have hx1 : 1/((z:ℝ)-2) ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hrecip : 1/((z:ℝ)-2) ≤ 2/(z:ℝ) :=
    (div_le_div_iff₀ hpos hzpos).mpr (by linarith)
  have hcoef : 0 ≤ (2:ℝ)^k-1 :=
    sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  have htail := (centerPrimeTailCorrection_bounds hN hz2 hpow).2.2
  have hlinear := one_add_pow_le_linear hx0 hx1 k
  calc
    _ ≤ centerPrimeTailCorrection N z-1 :=
      collision_loss_le_tail_error hN.ne' hz2 hprime hodd hcap
    _ ≤ (1+1/((z:ℝ)-2))^k-1 := sub_le_sub_right htail 1
    _ ≤ ((2:ℝ)^k-1)*(1/((z:ℝ)-2)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hrecip hcoef

#print axioms collision_loss_le_tail_error
#print axioms collision_loss_le_cap
end
end ImbalancedChen.F076V4CollisionCorrection
