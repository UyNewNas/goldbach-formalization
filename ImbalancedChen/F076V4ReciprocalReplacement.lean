import ImbalancedChen.F076V4MassDomain
import ImbalancedChen.F076V4EulerBinding

/-! F076.2: uniform replacement of the exact marked Euler factors by
reciprocal prime weights on the original bounded-rank distinct slots.
The case p | N is included, not deleted, in the comparison. -/
namespace ImbalancedChen.F076V4ReciprocalReplacement
open F076V4MassDomain F076V4EulerBinding
open scoped BigOperators
noncomputable section

theorem factor_sandwich (N p : ℕ) (z : ℝ) (hz : 4≤z)
    (hp : z≤(p:ℝ)) :
    1/(p:ℝ) ≤ markedPrimeFactor N p ∧
      markedPrimeFactor N p ≤ (1+4/z)*(1/(p:ℝ)) := by
  have h1 : 0<(p:ℝ)-1 := by linarith
  have h2 : 0<(p:ℝ)-2 := by linarith
  have hlo : 1/(p:ℝ) ≤ markedPrimeFactor N p := by
    by_cases hd : p ∣ N
    · rw [markedPrimeFactor,if_pos hd]
      exact one_div_le_one_div_of_le h1 (by linarith)
    · rw [markedPrimeFactor,if_neg hd]
      exact one_div_le_one_div_of_le h2 (by linarith)
  have hhi : markedPrimeFactor N p ≤ 1/((p:ℝ)-2) := by
    by_cases hd : p ∣ N
    · rw [markedPrimeFactor,if_pos hd]
      exact one_div_le_one_div_of_le h2 (by linarith)
    · rw [markedPrimeFactor,if_neg hd]
  refine ⟨hlo,hhi.trans ?_⟩
  rw [add_mul,one_mul]
  linarith [(reciprocal_shift_relative hz hp).2]

/-- The rank k is fixed before the target grows. The cap is on every
original marked prime, and the exact factor still tests p | N. -/
theorem product_sandwich (N : ℕ) (S : Finset ℕ) (k : ℕ) (z : ℝ)
    (hz : 4≤z) (hk : S.card≤k) (hp : ∀ p ∈ S,z≤(p:ℝ)) :
    (∏ p ∈ S,1/(p:ℝ)) ≤ (∏ p ∈ S,markedPrimeFactor N p) ∧
    (∏ p ∈ S,markedPrimeFactor N p) ≤
      (1+4/z)^k*(∏ p ∈ S,1/(p:ℝ)) := by
  have hz0 : 0<z := by linarith
  have hb : (1:ℝ)≤1+4/z := by
    have : 0≤4/z := by positivity
    linarith
  have hpos : ∀ p ∈ S,0≤markedPrimeFactor N p := by
    intro p hm
    exact (by positivity : 0≤1/(p:ℝ)).trans (factor_sandwich N p z hz (hp p hm)).1
  constructor
  · apply Finset.prod_le_prod
    · intros; positivity
    · intro p hm
      exact (factor_sandwich N p z hz (hp p hm)).1
  · calc
      _ ≤ ∏ p ∈ S,(1+4/z)*(1/(p:ℝ)) := by
        apply Finset.prod_le_prod hpos
        intro p hm
        exact (factor_sandwich N p z hz (hp p hm)).2
      _ = (1+4/z)^S.card*(∏ p ∈ S,1/(p:ℝ)) := by
        rw [Finset.prod_mul_distrib,Finset.prod_const]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk)
        (Finset.prod_nonneg fun _ _ => by positivity)

/-- Exact same original labels and nonnegative residual weights on both
sides. No division by the total mass, and no removal of target collisions. -/
theorem labelled_sandwich {I : Type*} (N : ℕ) (labels : Finset I)
    (S : I → Finset ℕ) (W : I → ℝ) (k : ℕ) (z : ℝ) (hz : 4≤z)
    (hk : ∀ i ∈ labels,(S i).card≤k)
    (hp : ∀ i ∈ labels,∀ p ∈ S i,z≤(p:ℝ))
    (hw : ∀ i ∈ labels,0≤W i) :
    (∑ i ∈ labels,W i*(∏ p ∈ S i,1/(p:ℝ))) ≤
      (∑ i ∈ labels,W i*(∏ p ∈ S i,markedPrimeFactor N p)) ∧
    (∑ i ∈ labels,W i*(∏ p ∈ S i,markedPrimeFactor N p)) ≤
      (1+4/z)^k*(∑ i ∈ labels,W i*(∏ p ∈ S i,1/(p:ℝ))) := by
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left
      (product_sandwich N (S i) k z hz (hk i hi) (hp i hi)).1 (hw i hi)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ ≤ W i*((1+4/z)^k*(∏ p ∈ S i,1/(p:ℝ))) :=
        mul_le_mul_of_nonneg_left
          (product_sandwich N (S i) k z hz (hk i hi) (hp i hi)).2 (hw i hi)
      _ = _ := by ring

#print axioms factor_sandwich
#print axioms product_sandwich
#print axioms labelled_sandwich
end
end ImbalancedChen.F076V4ReciprocalReplacement
