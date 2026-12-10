import ImbalancedChen.Part3TwoLongSmooth
import Batteries.Tactic.OpenPrivate

/-! SOURCE ONLY, uncompiled.
Finite payment of the original endpoint discrepancy after the literal
Brun quotient expansion. A is the image of the short carrier under the
fixed positive divisor multiplier, so its cardinality is unchanged.
No additional classical input; D is a finite divisor-count bound on
the actual non-target differences, not a replacement analytic premise. -/
namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators
open private twoLongDiscrepancyKernel twoLongProductError_eq_sum_kernel
  from ImbalancedChen.Part3TwoLongBrunComparison

private theorem boundary_moduli_card_le (Q : Finset ℕ) {x a : ℕ}
    (hne : x ≠ a) :
    (Q.filter (fun q => x ≡ a [MOD q])).card ≤
      (max x a - min x a).divisors.card := by
  have hpos : 0 < max x a - min x a := by
    rcases le_total x a with h | h
    · rw [max_eq_right h, min_eq_left h]
      omega
    · rw [max_eq_left h, min_eq_right h]
      omega
  apply card_le_card
  intro q hq
  have hmod := (mem_filter.mp hq).2
  change x % q = a % q at hmod
  have hx := Nat.mod_add_div x q
  have ha := Nat.mod_add_div a q
  apply Nat.mem_divisors.mpr
  refine ⟨?_, hpos.ne'⟩
  rcases le_total x a with h | h
  · rw [max_eq_right h, min_eq_left h]
    refine ⟨a/q-x/q, ?_⟩
    rw [Nat.mul_sub]
    omega
  · rw [max_eq_left h, min_eq_right h]
    refine ⟨x/q-a/q, ?_⟩
    rw [Nat.mul_sub]
    omega

private theorem boundary_target_count_le (A S T : Finset ℕ) (a : ℕ)
    (ha : 0 < a) (hA : ∀ m ∈ A, 0 < m) (hS : ∀ n ∈ S, 0 < n) :
    (∑ m ∈ A, ∑ n ∈ S, ∑ v ∈ T, if m*n*v = a then (1 : ℕ) else 0) ≤
      A.card * a.divisors.card := by
  have hp (m n : ℕ) (hm : m ∈ A) (hn : n ∈ S) :
      (∑ v ∈ T, if m*n*v = a then (1 : ℕ) else 0) ≤
        if n ∈ a.divisors then 1 else 0 := by
    by_cases h : ∃ v ∈ T, m*n*v = a
    · obtain ⟨v,hv,he⟩ := h
      have hd : n ∈ a.divisors := Nat.mem_divisors.mpr
        ⟨⟨m*v, by rw [← he]; ac_rfl⟩, ha.ne'⟩
      rw [if_pos hd, sum_eq_single v]
      · simp [he]
      · intro v' _ hne
        have he' : m*n*v' ≠ a := by
          intro hh
          exact hne (Nat.mul_left_cancel (Nat.mul_pos (hA m hm) (hS n hn))
            (hh.trans he.symm))
        simp [he']
      · intro hnot
        exact (hnot hv).elim
    · have hz : ∀ v ∈ T, m*n*v ≠ a := fun v hv he => h ⟨v,hv,he⟩
      rw [sum_eq_zero (fun v hv => if_neg (hz v hv))]
      exact Nat.zero_le _
  calc
    _ ≤ ∑ m ∈ A, ∑ n ∈ S, if n ∈ a.divisors then 1 else 0 :=
      sum_le_sum (fun m hm => sum_le_sum (fun n hn => hp m n hm hn))
    _ = ∑ _m ∈ A, (S.filter (fun n => n ∈ a.divisors)).card := by
      apply sum_congr rfl
      intro m _
      rw [← sum_filter]
      simp
    _ ≤ ∑ _m ∈ A, a.divisors.card :=
      sum_le_sum (fun _ _ => card_le_card (fun _ hn => (mem_filter.mp hn).2))
    _ = _ := by simp

/-- The original signed endpoint error, including the exact primitive
mean. The target-product term is separated from all nonzero differences. -/
theorem twoLongProductSignedError_boundary_norm_le
    (S T A Q : Finset ℕ) (a : ℕ) (α ρ f : ℕ → ℂ) (D : ℝ)
    (ha : 0 < a) (hD0 : 0 ≤ D)
    (hA : ∀ m ∈ A, 0 < m) (hS : ∀ n ∈ S, 0 < n)
    (hα : ∀ m ∈ A, ‖α m‖ ≤ 1) (hρ : ∀ q ∈ Q, ‖ρ q‖ ≤ 1)
    (hf : ∀ n ∈ S, ‖f n‖ ≤ 1)
    (hD : ∀ m ∈ A, ∀ n ∈ S, ∀ v ∈ T, m*n*v ≠ a →
      (((max (m*n*v) a - min (m*n*v) a).divisors.card : ℕ) : ℝ) ≤ D) :
    ‖twoLongProductSignedError S T A Q a α ρ (fun n _ => f n)‖ ≤
      (A.card : ℝ) * S.card * T.card *
        (D + ∑ q ∈ Q, 1/(q.totient : ℝ)) +
      (A.card : ℝ) * a.divisors.card * Q.card := by
  classical
  let P : ℝ := ∑ q ∈ Q, 1/(q.totient : ℝ)
  let J (m n v : ℕ) : ℕ := if m*n*v = a then 1 else 0
  let K (q m n v : ℕ) := twoLongDiscrepancyKernel q a (m*n*v)
  have hk (q m n v : ℕ) :
      ‖K q m n v‖ ≤ (if m*n*v ≡ a [MOD q] then (1 : ℝ) else 0) +
        1/(q.totient : ℝ) := by
    dsimp only [K, twoLongDiscrepancyKernel]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · split_ifs <;> simp
    · rw [norm_div, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      split_ifs <;> simp
  have hp (m n v : ℕ) (hm : m ∈ A) (hn : n ∈ S) (hv : v ∈ T) :
      (∑ q ∈ Q, ‖K q m n v‖) ≤ (D+P) + (J m n v : ℝ)*Q.card := by
    let x := m*n*v
    have hc : (∑ q ∈ Q, if x ≡ a [MOD q] then (1 : ℝ) else 0) =
        ((Q.filter (fun q => x ≡ a [MOD q])).card : ℝ) := by
      rw [← sum_filter]
      simp
    calc
      _ ≤ ∑ q ∈ Q, ((if x ≡ a [MOD q] then (1 : ℝ) else 0) +
          1/(q.totient : ℝ)) := sum_le_sum (fun q _ => hk q m n v)
      _ = ((Q.filter (fun q => x ≡ a [MOD q])).card : ℝ) + P := by
        rw [sum_add_distrib,hc]
      _ ≤ _ := by
        by_cases he : x = a
        · have hn' : ((Q.filter (fun q => x ≡ a [MOD q])).card : ℝ) ≤ Q.card :=
            by exact_mod_cast card_le_card (filter_subset (fun q => x ≡ a [MOD q]) Q)
          have he' : m*n*v = a := he
          simp only [J,if_pos he',Nat.cast_one,one_mul]
          linarith only [hn',hD0]
        · have hn' : ((Q.filter (fun q => x ≡ a [MOD q])).card : ℝ) ≤ D :=
            (by exact_mod_cast boundary_moduli_card_le Q he :
              ((Q.filter (fun q => x ≡ a [MOD q])).card : ℝ) ≤
                (max x a - min x a).divisors.card).trans (hD m hm n hn v hv he)
          have he' : m*n*v ≠ a := he
          simpa only [J,if_neg he',Nat.cast_zero,zero_mul,add_zero] using
            add_le_add_right hn' P
  have hnorm :
      ‖twoLongProductSignedError S T A Q a α ρ (fun n _ => f n)‖ ≤
        ∑ q ∈ Q, ∑ m ∈ A, ∑ n ∈ S, ∑ v ∈ T, ‖K q m n v‖ := by
    unfold twoLongProductSignedError
    simp only [twoLongProductError_eq_sum_kernel]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hρ q hq)).trans ?_
    refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hα m hm)).trans ?_
    refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf n hn)
  have hswap :
      (∑ q ∈ Q, ∑ m ∈ A, ∑ n ∈ S, ∑ v ∈ T, ‖K q m n v‖) =
        ∑ m ∈ A, ∑ n ∈ S, ∑ v ∈ T, ∑ q ∈ Q, ‖K q m n v‖ := by
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    exact sum_comm
  have hj : (∑ m ∈ A, ∑ n ∈ S, ∑ v ∈ T, J m n v : ℕ) ≤
      A.card * a.divisors.card := boundary_target_count_le A S T a ha hA hS
  have hj' : ((∑ m ∈ A, ∑ n ∈ S, ∑ v ∈ T, J m n v : ℕ) : ℝ) ≤
      (A.card : ℝ)*a.divisors.card := by exact_mod_cast hj
  calc
    _ ≤ ∑ m ∈ A, ∑ n ∈ S, ∑ v ∈ T, ∑ q ∈ Q, ‖K q m n v‖ := by
      rwa [← hswap]
    _ ≤ ∑ m ∈ A, ∑ n ∈ S, ∑ v ∈ T, ((D+P) + (J m n v : ℝ)*Q.card) :=
      sum_le_sum (fun m hm => sum_le_sum (fun n hn => sum_le_sum (fun v hv => hp m n v hm hn hv)))
    _ = (A.card : ℝ)*S.card*T.card*(D+P) +
        ((∑ m ∈ A, ∑ n ∈ S, ∑ v ∈ T, J m n v : ℕ) : ℝ)*Q.card := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_sum, sum_mul]
      ring
    _ ≤ _ := add_le_add_left
      (mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg _)) _

end
end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.twoLongProductSignedError_boundary_norm_le
