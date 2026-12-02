import ImbalancedChen.P3BM001ResidueSubpower
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Int.Interval

/-! F041, ana:W4-expansion, zero-difference count. Keep both signs of h.
The divisor invoice counts the exact nonzero equal signed products. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

def f041DiagonalFrequency (T : ℕ) : Finset ℤ :=
  (Icc (-(T:ℤ)) (T:ℤ)).filter (· ≠ 0)

def f041DiagonalPairs (S T : ℕ) : Finset ((ℕ × ℤ) × (ℕ × ℤ)) :=
  ((Ico S (2*S) ×ˢ f041DiagonalFrequency T) ×ˢ
    (Ico S (2*S) ×ˢ f041DiagonalFrequency T)).filter
    (fun v => (v.1.1:ℤ)*v.1.2 = (v.2.1:ℤ)*v.2.2)

private def f041DiagonalDivisorMap (v : (ℕ × ℤ) × (ℕ × ℤ)) :
    Σ _ : ℕ, (ℕ × ℕ) × Bool :=
  ⟨v.1.1*v.1.2.natAbs, ((v.1.1,v.2.1),decide (v.1.2 < 0))⟩

theorem f041DiagonalPairs_card_le (S T : ℕ) (hS : 0 < S) :
    (f041DiagonalPairs S T).card ≤
      2 * ∑ m ∈ Icc 1 (2*S*T), m.divisors.card ^ 2 := by
  let D := (Icc 1 (2*S*T)).sigma
    (fun m => (m.divisors ×ˢ m.divisors) ×ˢ (univ : Finset Bool))
  have data (v : (ℕ × ℤ) × (ℕ × ℤ)) (hv : v ∈ f041DiagonalPairs S T) :
      0 < v.1.1 ∧ 0 < v.2.1 ∧ v.1.2 ≠ 0 ∧ v.2.2 ≠ 0 ∧
      v.1.1*v.1.2.natAbs = v.2.1*v.2.2.natAbs ∧
      v.1.1 ≤ 2*S ∧ v.1.2.natAbs ≤ T ∧
      ((v.1.2 < 0) ↔ (v.2.2 < 0)) := by
    obtain ⟨hp,he⟩ := mem_filter.mp hv
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    obtain ⟨hs₁,hh₁⟩ := mem_product.mp h₁
    obtain ⟨hs₂,hh₂⟩ := mem_product.mp h₂
    have hs₁' := mem_Ico.mp hs₁
    have hs₂' := mem_Ico.mp hs₂
    have hh₁' := mem_filter.mp hh₁
    have hh₂' := mem_filter.mp hh₂
    have hb := mem_Icc.mp hh₁'.1
    have ha₁ : 0 < v.1.1 := hS.trans_le hs₁'.1
    have ha₂ : 0 < v.2.1 := hS.trans_le hs₂'.1
    have hmul := congrArg Int.natAbs he
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hmul
    have hpos₁ : (0:ℤ) < v.1.1 := by exact_mod_cast ha₁
    have hpos₂ : (0:ℤ) < v.2.1 := by exact_mod_cast ha₂
    have hsign : (v.1.2 < 0) ↔ (v.2.2 < 0) := by
      constructor
      · intro h
        by_contra hn
        have hneg := mul_neg_of_pos_of_neg hpos₁ h
        have hnonneg := mul_nonneg hpos₂.le (le_of_not_gt hn)
        omega
      · intro h
        by_contra hn
        have hneg := mul_neg_of_pos_of_neg hpos₂ h
        have hnonneg := mul_nonneg hpos₁.le (le_of_not_gt hn)
        omega
    exact ⟨ha₁,ha₂,hh₁'.2,hh₂'.2,hmul,hs₁'.2.le,by omega,hsign⟩
  have hcard : (f041DiagonalPairs S T).card ≤ D.card := by
    apply card_le_card_of_injOn f041DiagonalDivisorMap
    · intro v hv
      obtain ⟨h₁,h₂,h₃,_,he,hs,hh,_⟩ := data v hv
      have hm : 0 < v.1.1*v.1.2.natAbs :=
        Nat.mul_pos h₁ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr h₃))
      apply mem_sigma.mpr
      refine ⟨mem_Icc.mpr ⟨hm, Nat.mul_le_mul hs hh⟩, mem_product.mpr ⟨mem_product.mpr ⟨?_,?_⟩,mem_univ _⟩⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hm.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨⟨v.2.2.natAbs,he⟩,hm.ne'⟩
    · intro v hv w hw heq
      obtain ⟨hv₁,hv₂,_,_,hvp,_,_,hvs⟩ := data v hv
      obtain ⟨_,_,_,_,hwp,_,_,hws⟩ := data w hw
      have hm := congrArg Sigma.fst heq
      have hs₁ := congrArg (fun z : Σ _ : ℕ, (ℕ × ℕ) × Bool => z.2.1.1) heq
      have hs₂ := congrArg (fun z : Σ _ : ℕ, (ℕ × ℕ) × Bool => z.2.1.2) heq
      have hs := congrArg (fun z : Σ _ : ℕ, (ℕ × ℕ) × Bool => z.2.2) heq
      change v.1.1*v.1.2.natAbs = w.1.1*w.1.2.natAbs at hm
      change v.1.1 = w.1.1 at hs₁
      change v.2.1 = w.2.1 at hs₂
      change decide (v.1.2 < 0) = decide (w.1.2 < 0) at hs
      have ha₁ : v.1.2.natAbs = w.1.2.natAbs := by
        rw [← hs₁] at hm
        exact Nat.eq_of_mul_eq_mul_left hv₁ hm
      have ha₂ : v.2.2.natAbs = w.2.2.natAbs := by
        rw [hvp,hwp,← hs₂] at hm
        exact Nat.eq_of_mul_eq_mul_left hv₂ hm
      have hsign₁ : (v.1.2 < 0) ↔ (w.1.2 < 0) := by
        by_cases h : v.1.2 < 0 <;> by_cases h' : w.1.2 < 0 <;> simp [h,h'] at hs ⊢
      have hsign₂ := hvs.symm.trans (hsign₁.trans hws)
      have hh₁ : v.1.2 = w.1.2 := by omega
      have hh₂ : v.2.2 = w.2.2 := by omega
      exact Prod.ext (Prod.ext hs₁ hh₁) (Prod.ext hs₂ hh₂)
  calc
    _ ≤ D.card := hcard
    _ = _ := by
      simp only [D,card_sigma,card_product,card_univ,Fintype.card_bool]
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      ring

theorem f041DiagonalPairs_subpower {epsilon L : ℝ} (he : 0 < epsilon) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : ℝ) (S T : ℕ),
      1 ≤ x → 0 < S → (2*S*T:ℕ) ≤ x^L →
      ((f041DiagonalPairs S T).card:ℝ) ≤ K*x^epsilon*(S:ℝ)*T := by
  obtain ⟨C,hC,hD⟩ := divisor_pow_subpower 2 (show 0 < epsilon/L by positivity)
  refine ⟨4*C,by positivity,?_⟩
  intro x S T hx hS hcap
  have hterm (m : ℕ) (hm : m ∈ Icc 1 (2*S*T)) :
      (m.divisors.card:ℝ)^2 ≤ C*x^epsilon := by
    have hmp : 0 < m := (mem_Icc.mp hm).1
    have hmx : (m:ℝ) ≤ x^L :=
      (show (m:ℝ) ≤ (2*S*T:ℕ) by exact_mod_cast (mem_Icc.mp hm).2).trans hcap
    calc
      _ ≤ C*(m:ℝ)^(epsilon/L) := hD m hmp
      _ ≤ C*(x^L)^(epsilon/L) := by gcongr
      _ = _ := by
        rw [← Real.rpow_mul (by linarith : 0 ≤ x)]
        congr 2
        field_simp
  have hc : (f041DiagonalPairs S T).card ≤
      2 * ∑ m ∈ Icc 1 (2*S*T), m.divisors.card^2 :=
    f041DiagonalPairs_card_le S T hS
  calc
    _ ≤ (2:ℝ)*∑ m ∈ Icc 1 (2*S*T), (m.divisors.card:ℝ)^2 := by exact_mod_cast hc
    _ ≤ 2*∑ _m ∈ Icc 1 (2*S*T), C*x^epsilon :=
      mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by norm_num)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      push_cast
      ring

#print axioms f041DiagonalPairs_card_le
#print axioms f041DiagonalPairs_subpower
end
end ImbalancedChen.Part3.M001

