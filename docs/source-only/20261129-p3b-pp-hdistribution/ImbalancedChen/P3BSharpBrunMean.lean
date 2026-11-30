import ImbalancedChen.P3BSharpTwoLongBrun
import Batteries.Tactic.OpenPrivate

/-! Sharp positive Brun mass on the literal right-closed carriers.
For a gap divisor d>0, the multiples in Ioc L H inject into
Icc 1 (H/d). The rough projector itself is at most one, and the
upper projector is bounded by one plus the positive gap.
The primitive mean is kept intact before this positive bound. -/

namespace ImbalancedChen.P3BSharpBrunMean
noncomputable section
open Classical Finset Part3 P3BSharpTwoLongBrun
open scoped BigOperators

/-- Number of positive multiples in a right-closed interval.
Using H instead of its length avoids an artificial endpoint cost. -/
private theorem card_multiples_Ioc_le_div (L H d : ℕ) (hd : 0 < d) :
    ((Ioc L H).filter (fun n => d ∣ n)).card ≤ H / d := by
  let f : ℕ → ℕ := fun n => n / d
  have hmaps : Set.MapsTo f ↑((Ioc L H).filter (fun n => d ∣ n)) ↑(Icc 1 (H/d)) := by
    intro n hn
    change n ∈ (Ioc L H).filter (fun n => d ∣ n) at hn
    obtain ⟨hnI, hdn⟩ := mem_filter.mp hn
    obtain ⟨hLn, hnH⟩ := mem_Ioc.mp hnI
    have hnpos : 0 < n := Nat.zero_lt_of_lt hLn
    obtain ⟨k, hk⟩ := hdn
    have hdk : n / d = k := by rw [hk, Nat.mul_div_cancel_left _ hd]
    apply mem_Icc.mpr
    change 1 ≤ n / d ∧ n / d ≤ H / d
    refine ⟨?_, Nat.div_le_div_right hnH⟩
    rw [hdk]
    by_contra h
    have hk0 : k = 0 := by omega
    simp [hk0] at hk
    omega
  have hinj : Set.InjOn f ↑((Ioc L H).filter (fun n => d ∣ n)) := by
    intro n hn m hm heq
    change n ∈ (Ioc L H).filter (fun n => d ∣ n) at hn
    change m ∈ (Ioc L H).filter (fun n => d ∣ n) at hm
    have hdN := (mem_filter.mp hn).2
    have hdM := (mem_filter.mp hm).2
    change n / d = m / d at heq
    calc
      n = (n/d)*d := (Nat.div_mul_cancel hdN).symm
      _ = (m/d)*d := by rw [heq]
      _ = m := Nat.div_mul_cancel hdM
  exact (card_le_card_of_injOn f hmaps hinj).trans_eq (by simp)

/-- The exact positive Brun gap admits the reciprocal-divisor saving
over every positive right-closed interval. -/
theorem sum_brunGap_Ioc_le (P : Finset ℕ) (h L H : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hh : Even h) :
    (∑ n ∈ Ioc L H,
      ((brunProjector P h n - brunProjector P (h+1) n : ℤ) : ℝ)) ≤
      (H : ℝ) * ((∑ p ∈ P, (p : ℝ)⁻¹) ^ (h+1) / (h+1).factorial) := by
  have hD (d : ℕ) (hd : d ∈ brunGapDivisors P h) : 0 < d := by
    unfold brunGapDivisors at hd
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hd
    exact Finset.prod_pos (fun p hp =>
      (hP p ((mem_powersetCard.mp hs).1 hp)).pos)
  simp only [brunProjector_gap_eq_divisor_sum P h _ hP hh, Int.cast_sum,
    Int.cast_ite, Int.cast_one, Int.cast_zero]
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ brunGapDivisors P h, (H : ℝ) * (d : ℝ)⁻¹ := by
      apply sum_le_sum
      intro d hd
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      calc
        _ ≤ ((H/d : ℕ) : ℝ) := by exact_mod_cast card_multiples_Ioc_le_div L H d (hD d hd)
        _ ≤ (H : ℝ) / (d : ℝ) := Nat.cast_div_le
        _ = _ := by rw [div_eq_mul_inv]
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (brunGapDivisors_sum_reciprocal_le P h hP) (Nat.cast_nonneg _)


private theorem brunGap_nonneg (P : Finset ℕ) (h n : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hh : Even h) :
    (0 : ℝ) ≤ ((brunProjector P h n - brunProjector P (h+1) n : ℤ) : ℝ) := by
  rw [brunProjector_gap_eq_divisor_sum P h n hP hh]
  exact_mod_cast (sum_nonneg fun d hd => show (0 : ℤ) ≤ if d ∣ n then 1 else 0 by split_ifs <;> norm_num)

private theorem brunUpper_nonneg (P : Finset ℕ) (h n : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hh : Even h) :
    (0 : ℝ) ≤ (brunProjector P h n : ℝ) := by
  have hr : (0 : ℤ) ≤ brunRoughIndicator P n := by
    unfold brunRoughIndicator
    split_ifs <;> norm_num
  exact_mod_cast hr.trans (brunProjector_brackets P h n hP hh).2.1

/-- Bound the upper mass by the number of integer positions plus the
actual positive gap, rather than by a logarithmically growing norm. -/
theorem sum_brunUpper_Ioc_le (P : Finset ℕ) (h L H : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hh : Even h) :
    (∑ n ∈ Ioc L H, (brunProjector P h n : ℝ)) ≤
      (H : ℝ) * (1 + (∑ p ∈ P, (p : ℝ)⁻¹) ^ (h+1) / (h+1).factorial) := by
  have hpoint (n : ℕ) : (brunProjector P h n : ℝ) ≤
      1 + ((brunProjector P h n - brunProjector P (h+1) n : ℤ) : ℝ) := by
    have hr : brunRoughIndicator P n ≤ 1 := by
      unfold brunRoughIndicator
      split_ifs <;> norm_num
    have hLower := (brunProjector_brackets P h n hP hh).1.trans hr
    have hcast : (brunProjector P (h+1) n : ℝ) ≤ 1 := by exact_mod_cast hLower
    push_cast
    linarith only [hcast]
  calc
    _ ≤ ∑ n ∈ Ioc L H,
      (1 + ((brunProjector P h n - brunProjector P (h+1) n : ℤ) : ℝ)) :=
      sum_le_sum fun n _ => hpoint n
    _ = ((Ioc L H).card : ℝ) + ∑ n ∈ Ioc L H,
      ((brunProjector P h n - brunProjector P (h+1) n : ℤ) : ℝ) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (H : ℝ) + (H : ℝ) * ((∑ p ∈ P, (p : ℝ)⁻¹) ^ (h+1) / (h+1).factorial) := by
      apply add_le_add _ (sum_brunGap_Ioc_le P h L H hP hh)
      exact_mod_cast (show (Ioc L H).card ≤ H from by rw [Nat.card_Ioc]; omega)
    _ = _ := by ring

/-- The exact two-long primitive mean is bounded by a full positive
Brun gap mass. In particular it still has its original totient divisor.
This sharp-prefix proof incurs no smooth extension cost. -/
theorem twoLongJointMean_brunGap_Ioc_le
    (q L H M V h : ℕ) (A P : Finset ℕ) (alpha : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) (hh : Even h)
    {E : ℝ} (hE : (∑ p ∈ P, (p : ℝ)⁻¹) ^ (h+1) / (h+1).factorial ≤ E) :
    twoLongJointMean q A (Ioc L H) (Ioc M V)
      (fun m n v => ‖alpha m‖ * twoLongBrunGap P h n v) ≤
        (∑ m ∈ A, ‖alpha m‖) *
          (2 * (H : ℝ) * (V : ℝ) * E * (1+E)) / (q.totient : ℝ) := by
  let G (n : ℕ) : ℝ := ((brunProjector P h n - brunProjector P (h+1) n : ℤ) : ℝ)
  let B (n : ℕ) : ℝ := (brunProjector P h n : ℝ)
  have hG (n : ℕ) : 0 ≤ G n := brunGap_nonneg P h n hP hh
  have hB (n : ℕ) : 0 ≤ B n := brunUpper_nonneg P h n hP hh
  have hEq (n v : ℕ) : twoLongBrunGap P h n v = G n * B v + B n * G v := by
    simp only [twoLongBrunGap, G, B, Int.cast_add, Int.cast_mul]
  have hpos (m n v : ℕ) : 0 ≤ ‖alpha m‖ * twoLongBrunGap P h n v := by
    rw [hEq]
    exact mul_nonneg (norm_nonneg _) (add_nonneg (mul_nonneg (hG n) (hB v)) (mul_nonneg (hB n) (hG v)))
  have hE0 : 0 ≤ E := (by positivity : 0 ≤ (∑ p ∈ P, (p : ℝ)⁻¹) ^ (h+1) / (h+1).factorial).trans hE
  have hg (l u : ℕ) : (∑ n ∈ Ioc l u, G n) ≤ (u : ℝ) * E :=
    (sum_brunGap_Ioc_le P h l u hP hh).trans (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _))
  have hb (l u : ℕ) : (∑ n ∈ Ioc l u, B n) ≤ (u : ℝ) * (1+E) :=
    (sum_brunUpper_Ioc_le P h l u hP hh).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hE 1) (Nat.cast_nonneg _))
  change (∑ m ∈ A, ∑ n ∈ Ioc L H, ∑ v ∈ Ioc M V,
    if (m*n*v).Coprime q then ‖alpha m‖ * twoLongBrunGap P h n v else 0) /
    (q.totient : ℝ) ≤ _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ m ∈ A, ∑ n ∈ Ioc L H, ∑ v ∈ Ioc M V, ‖alpha m‖ * twoLongBrunGap P h n v := by
      refine sum_le_sum fun m _ => sum_le_sum fun n _ => sum_le_sum fun v _ => ?_
      split_ifs
      · exact le_rfl
      · exact hpos m n v
    _ = (∑ m ∈ A, ‖alpha m‖) *
        ((∑ n ∈ Ioc L H, G n) * ∑ v ∈ Ioc M V, B v) +
        (∑ m ∈ A, ‖alpha m‖) *
        ((∑ n ∈ Ioc L H, B n) * ∑ v ∈ Ioc M V, G v) := by
      have hsep (f g : ℕ → ℝ) :
          (∑ m ∈ A, ∑ n ∈ Ioc L H, ∑ v ∈ Ioc M V, ‖alpha m‖ * (f n * g v)) =
            (∑ m ∈ A, ‖alpha m‖) * ((∑ n ∈ Ioc L H, f n) * ∑ v ∈ Ioc M V, g v) := by
        symm
        rw [sum_mul A]
        apply sum_congr rfl
        intro m _
        rw [sum_mul (Ioc L H), mul_sum]
        apply sum_congr rfl
        intro n _
        rw [mul_sum, mul_sum]
      simp only [hEq, mul_add, sum_add_distrib, hsep]
    _ ≤ (∑ m ∈ A, ‖alpha m‖) * ((H : ℝ)*E*((V : ℝ)*(1+E))) +
        (∑ m ∈ A, ‖alpha m‖) * ((H : ℝ)*(1+E)*((V : ℝ)*E)) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => norm_nonneg _)
        exact mul_le_mul (hg L H) (hb M V) (sum_nonneg fun n _ => hB n) (by positivity)
      · apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => norm_nonneg _)
        exact mul_le_mul (hb L H) (hg M V) (sum_nonneg fun n _ => hG n) (by positivity)
    _ = _ := by ring

end
end ImbalancedChen.P3BSharpBrunMean

#print axioms ImbalancedChen.P3BSharpBrunMean.sum_brunGap_Ioc_le


#print axioms ImbalancedChen.P3BSharpBrunMean.sum_brunUpper_Ioc_le
#print axioms ImbalancedChen.P3BSharpBrunMean.twoLongJointMean_brunGap_Ioc_le
