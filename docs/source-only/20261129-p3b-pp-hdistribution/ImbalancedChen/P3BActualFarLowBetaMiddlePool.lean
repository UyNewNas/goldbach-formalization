import ImbalancedChen.P3BActualFarLowBetaCofactorBand
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators
open private sum_multiples_real sum_divisors_to_Icc from ImbalancedChen.Part3SharedFirstFactorHighConductor
open private invTotient_mul_le from ImbalancedChen.P3BRowIntervalConductorPayment
open private tau tau_mul from ImbalancedChen.P3BM001FiniteZeroFrequency
open private divisor_totient_moment from ImbalancedChen.P3BActualFarLowBetaSmallPool

def lowBetaFarMiddleDivisor (R S H N q W : ℕ) (d : MediumAtom) (T : ℝ) : ℂ :=
  if N.Coprime q then
    (∑ f ∈ q.divisors with R < f,
      ∑ e ∈ f.divisors with S < e ∧ e ≤ H, (ArithmeticFunction.moebius (f/e) : ℂ) *
        (e.totient : ℂ) * lowBetaFarCentered N q e W d T) / (q.totient : ℂ)
  else 0

private theorem middle_norm_le (R S H N q W : ℕ) (d : MediumAtom) (T : ℝ)
    (hq : 0 < q) :
    ‖lowBetaFarMiddleDivisor R S H N q W d T‖ ≤
    ∑ e ∈ q.divisors, if S < e ∧ e ≤ H ∧ N.Coprime q then
      (q.divisors.card:ℝ)*((e.totient:ℝ)*‖lowBetaFarCentered N q e W d T‖)/(q.totient:ℝ) else 0 := by
  let F (e : ℕ) := if S < e ∧ e ≤ H ∧ N.Coprime q then
    (e.totient:ℝ)*‖lowBetaFarCentered N q e W d T‖ else 0
  have hF (e : ℕ) : 0 ≤ F e := by unfold F; split_ifs <;> positivity
  unfold lowBetaFarMiddleDivisor
  by_cases hN : N.Coprime q
  · rw [if_pos hN,norm_div,Complex.norm_natCast]
    have hsum : ‖∑ f ∈ q.divisors with R < f,
      ∑ e ∈ f.divisors with S < e ∧ e ≤ H, (ArithmeticFunction.moebius (f/e) : ℂ) *
        (e.totient : ℂ) * lowBetaFarCentered N q e W d T‖ ≤
        (q.divisors.card:ℝ)*∑ e ∈ q.divisors,F e := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ f ∈ q.divisors with R < f, ∑ e ∈ q.divisors, F e := by
          apply sum_le_sum
          intro f hf
          refine (norm_sum_le _ _).trans ?_
          calc
            _ ≤ ∑ e ∈ f.divisors with S < e ∧ e ≤ H, F e := by
              apply sum_le_sum
              intro e he
              have hmu : ‖(ArithmeticFunction.moebius (f/e):ℂ)‖ ≤ 1 := by
                rw [Complex.norm_intCast]
                exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=f/e)
              unfold F
              rw [if_pos ⟨(mem_filter.mp he).2.1,(mem_filter.mp he).2.2,hN⟩,mul_assoc,norm_mul,norm_mul,Complex.norm_natCast]
              exact mul_le_of_le_one_left (by positivity) hmu
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg
              ((filter_subset _ _).trans (Nat.divisors_subset_of_dvd hq.ne' (Nat.dvd_of_mem_divisors (mem_filter.mp hf).1)))
              (fun e _ _ => hF e)
        _ = ((q.divisors.filter (fun f => R < f)).card:ℝ)*∑ e ∈ q.divisors,F e := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le q.divisors (fun f => R < f))
          (sum_nonneg fun e _ => hF e)
    refine (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)).trans_eq ?_
    rw [mul_sum,sum_div]
    apply sum_congr rfl
    intro e _
    unfold F
    split_ifs <;> simp
  · rw [if_neg hN,norm_zero]
    exact sum_nonneg fun e _ => by split_ifs <;> positivity

/-- Full physical pool transfer. The original f-cutoff remains on the
left; only a nonnegative upper estimate drops it. -/
theorem lowBetaFarMiddleDivisor_pool_cofactor_le
    (R S H N Q W : ℕ) (d : MediumAtom) (T : ℝ) :
    (∑ q ∈ Icc 1 Q, ‖lowBetaFarMiddleDivisor R S H N q W d T‖) ≤
      ∑ k ∈ Icc 1 Q, ((k.divisors.card:ℝ)/(k.totient:ℝ)) *
        ∑ e ∈ (Icc 1 H).filter (fun e => S < e ∧ N.Coprime (e*k)),
          (e.divisors.card:ℝ)*‖lowBetaFarCentered N (e*k) e W d T‖ := by
  let F (q e : ℕ) : ℝ := if S < e ∧ e ≤ H ∧ N.Coprime q then
      (q.divisors.card:ℝ)*((e.totient:ℝ)*‖lowBetaFarCentered N q e W d T‖)/(q.totient:ℝ) else 0
  let G (e k : ℕ) : ℝ := if S < e ∧ N.Coprime (e*k) then
    ((k.divisors.card:ℝ)/(k.totient:ℝ))*((e.divisors.card:ℝ)*‖lowBetaFarCentered N (e*k) e W d T‖) else 0
  have hG (e k : ℕ) : 0 ≤ G e k := by unfold G; split_ifs <;> positivity
  have hpoint (e k : ℕ) (he : 0 < e) (hk : 0 < k) : F (e*k) e ≤ G e k := by
    unfold F G
    by_cases h : S < e ∧ e ≤ H ∧ N.Coprime (e*k)
    · rw [if_pos h,if_pos ⟨h.1,h.2.2⟩]
      have ht : ( (e*k).divisors.card:ℝ) ≤ (e.divisors.card:ℝ)*(k.divisors.card:ℝ) := tau_mul e k
      have hφ := invTotient_mul_le he hk
      have heφ : (e.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr he).ne'
      calc
        _ = ((e*k).divisors.card:ℝ)*((e.totient:ℝ)*‖lowBetaFarCentered N (e*k) e W d T‖)*
              (( (e*k).totient:ℝ)⁻¹) := by ring
        _ ≤ ((e.divisors.card:ℝ)*(k.divisors.card:ℝ))*((e.totient:ℝ)*‖lowBetaFarCentered N (e*k) e W d T‖)*
              ((e.totient:ℝ)⁻¹*(k.totient:ℝ)⁻¹) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right ht (by positivity)) hφ (by positivity) (by positivity)
        _ = _ := by field_simp [heφ]
    · rw [if_neg h]
      exact hG e k
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ e ∈ q.divisors, F q e :=
      sum_le_sum fun q hq => middle_norm_le R S H N q W d T (mem_Icc.mp hq).1
    _ = ∑ q ∈ Icc 1 Q, ∑ e ∈ Icc 1 Q, if e ∣ q then F q e else 0 := by
      apply sum_congr rfl
      intro q hq
      exact sum_divisors_to_Icc Q q (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 (F q)
    _ = ∑ e ∈ Icc 1 Q, ∑ q ∈ Icc 1 Q with e ∣ q, F q e := by
      rw [sum_comm]
      simp only [sum_filter]
    _ = ∑ e ∈ Icc 1 Q, ∑ k ∈ Icc 1 (Q/e), F (e*k) e := by
      apply sum_congr rfl
      intro e he
      exact sum_multiples_real Q e (mem_Icc.mp he).1 (fun q => F q e)
    _ ≤ ∑ e ∈ Icc 1 H, ∑ k ∈ Icc 1 Q, G e k := by
      calc
        _ = ∑ e ∈ (Icc 1 Q).filter (fun e => e ≤ H), ∑ k ∈ Icc 1 (Q/e), F (e*k) e := by
          symm
          apply sum_subset (filter_subset _ _)
          intro e he hnot
          have h : ¬ e ≤ H := fun h => hnot (mem_filter.mpr ⟨he,h⟩)
          apply sum_eq_zero
          intro k _
          exact if_neg (fun hh => h hh.2.1)
        _ ≤ ∑ e ∈ (Icc 1 Q).filter (fun e => e ≤ H), ∑ k ∈ Icc 1 Q, G e k := by
          apply sum_le_sum
          intro e he
          calc
            _ ≤ ∑ k ∈ Icc 1 (Q/e), G e k :=
              sum_le_sum fun k hk => hpoint e k (mem_Icc.mp (mem_filter.mp he).1).1 (mem_Icc.mp hk).1
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self Q e)) (fun k _ _ => hG e k)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (fun e he => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩)
          (fun e _ _ => sum_nonneg fun k _ => hG e k)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [mul_sum,sum_filter]

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
