import ImbalancedChen.P3BActualFarLowBetaDeepMode

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators
open private moebius_complement_sum_zero from ImbalancedChen.P3BActualCenteredConductorKernel

/-- Sum all conductors divisible by a fixed internal divisor, before
taking any absolute values. -/
private theorem mobius_over_multiples (q e : ℕ) (hq : 0 < q) (heq : e ∣ q) :
    (∑ f ∈ q.divisors with e ∣ f, (ArithmeticFunction.moebius (f/e):ℂ)) =
      if e=q then 1 else 0 := by
  have he : 0 < e := Nat.pos_of_dvd_of_pos heq hq
  have hk : 0 < q/e := Nat.div_pos (Nat.le_of_dvd hq heq) he
  have h := Nat.mul_div_cancel' heq
  have hsum : (∑ f ∈ q.divisors with e ∣ f, (ArithmeticFunction.moebius (f/e):ℂ)) =
      ∑ k ∈ (q/e).divisors, (ArithmeticFunction.moebius k:ℂ) := by
    symm
    apply sum_bij (fun k _ => e*k)
    · intro k hk'
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨(Nat.dvd_div_iff_mul_dvd heq).mp (Nat.dvd_of_mem_divisors hk'),hq.ne'⟩,
        dvd_mul_right _ _⟩
    · intro k₁ _ k₂ _ hh
      exact Nat.eq_of_mul_eq_mul_left he hh
    · intro f hf
      obtain ⟨hf,hef⟩ := mem_filter.mp hf
      have hfd := Nat.dvd_of_mem_divisors hf
      refine ⟨f/e,Nat.mem_divisors.mpr ⟨?_,hk.ne'⟩,Nat.mul_div_cancel' hef⟩
      exact (Nat.dvd_div_iff_mul_dvd heq).mpr (by rw [Nat.mul_div_cancel' hef]; exact hfd)
    · intro k _
      rw [Nat.mul_div_cancel_left k he]
  rw [hsum]
  by_cases hEq : e=q
  · subst e
    simp [Nat.div_self hq]
  · rw [if_neg hEq]
    have hk1 : 1 < q/e := by
      by_contra! hh
      have he1 : q/e=1 := by omega
      rw [he1,mul_one] at h
      exact hEq h
    have hrev : (∑ k ∈ (q/e).divisors, (ArithmeticFunction.moebius k:ℂ)) =
        ∑ k ∈ (q/e).divisors, (ArithmeticFunction.moebius ((q/e)/k):ℂ) := by
      rw [← Nat.sum_divisorsAntidiagonal (fun k _ => (ArithmeticFunction.moebius k:ℂ)),
        Nat.sum_divisorsAntidiagonal' (fun k _ => (ArithmeticFunction.moebius k:ℂ))]
    rw [hrev,moebius_complement_sum_zero _ hk1]

/-- If the internal divisor already exceeds the conductor cutoff, all
proper internal divisors cancel in the actual signed high-conductor sum. -/
theorem lowBetaFarLargeDivisor_above_conductor_eq
    (R S N q W : ℕ) (d : MediumAtom) (T : ℝ) (hRS : R ≤ S) :
    lowBetaFarLargeDivisor R S N q W d T =
      if N.Coprime q ∧ S < q then lowBetaFarCentered N q q W d T else 0 := by
  unfold lowBetaFarLargeDivisor
  by_cases hN : N.Coprime q
  · rw [if_pos hN]
    by_cases hq : q=0
    · subst q
      simp
    have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hphi : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hqpos).ne'
    let F (e : ℕ) : ℂ := (e.totient:ℂ)*lowBetaFarCentered N q e W d T
    have hsum : (∑ f ∈ q.divisors with R < f,
      ∑ e ∈ f.divisors with S < e, (ArithmeticFunction.moebius (f/e):ℂ)*F e) =
        ∑ e ∈ q.divisors with S < e,
          (∑ f ∈ q.divisors with e ∣ f, (ArithmeticFunction.moebius (f/e):ℂ))*F e := by
      calc
        _ = ∑ f ∈ q.divisors, ∑ e ∈ q.divisors,
          if S < e ∧ e ∣ f then (ArithmeticFunction.moebius (f/e):ℂ)*F e else 0 := by
          rw [sum_filter]
          apply sum_congr rfl
          intro f hf
          have hfq := Nat.dvd_of_mem_divisors hf
          have hfp : 0 < f := Nat.pos_of_mem_divisors hf
          by_cases hRf : R < f
          · rw [if_pos hRf]
            rw [sum_filter]
            calc
              _ = ∑ e ∈ f.divisors, if S < e ∧ e ∣ f then
                  (ArithmeticFunction.moebius (f/e):ℂ)*F e else 0 := by
                apply sum_congr rfl
                intro e he
                simp only [Nat.dvd_of_mem_divisors he,and_true]
              _ = _ := sum_subset (Nat.divisors_subset_of_dvd hq hfq) (by
                intro e _ hnot
                have hen : ¬ e ∣ f := fun h => hnot (Nat.mem_divisors.mpr ⟨h,hfp.ne'⟩)
                simp [hen])
          · rw [if_neg hRf]
            symm
            apply sum_eq_zero
            intro e _
            apply if_neg
            intro he
            exact hRf (lt_of_le_of_lt hRS (lt_of_lt_of_le he.1 (Nat.le_of_dvd hfp he.2)))
        _ = _ := by
          rw [sum_comm,sum_filter]
          apply sum_congr rfl
          intro e he
          by_cases hs : S < e
          · simp only [hs,true_and,if_true,sum_filter,sum_mul,ite_mul,zero_mul]
          · simp [hs]
    simp only [mul_assoc]
    change (∑ f ∈ q.divisors with R < f, ∑ e ∈ f.divisors with S < e,
      (ArithmeticFunction.moebius (f/e):ℂ)*F e)/(q.totient:ℂ) = _
    rw [hsum]
    have hcollapse : (∑ e ∈ q.divisors with S < e,
      (∑ f ∈ q.divisors with e ∣ f, (ArithmeticFunction.moebius (f/e):ℂ))*F e) =
        if S < q then F q else 0 := by
      rw [sum_filter]
      calc
        _ = ∑ e ∈ q.divisors, if e=q then (if S < q then F q else 0) else 0 := by
          apply sum_congr rfl
          intro e he
          rw [mobius_over_multiples q e hqpos (Nat.dvd_of_mem_divisors he)]
          by_cases heq : e=q
          · subst e
            simp
          · simp [heq]
        _ = _ := by rw [sum_ite_eq']; simp [Nat.mem_divisors,hq]
    rw [hcollapse]
    by_cases hs : S < q
    · rw [if_pos hs,if_pos ⟨hN,hs⟩]
      simp [F,hphi]
    · rw [if_neg hs,if_neg (fun hh => hs hh.2)]
      simp
  · simp [hN]

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
