import ImbalancedChen.P3BActualHighPrimitiveKernel

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001 AnalyticNumberTheory.LargeSieve
open scoped BigOperators

private theorem primitiveProductKernel_norm_le (N x q f : ℕ)
    (hN : N.Coprime q) (hx : x.Coprime q) (hf : 0 < f) (hfq : f ∣ q) :
    ‖primitiveProductKernel N x f‖ ≤
      ∑ e ∈ f.divisors with Nat.ModEq e x N, (e.totient : ℝ) := by
  rw [primitiveProductKernel_eq_moebius N x q f hN hx hf hfq, sum_filter]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro e _
  split_ifs with h
  · rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast]
    have hμ : |(ArithmeticFunction.moebius (f/e) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := f/e)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg e.totient)
  · simp

/-- A nonzero product difference has only divisor-size total mass in
the original high-conductor kernels, with two reciprocal-totient
harmonic factors. No restriction on squarefreeness is needed. -/
theorem highProductKernel_pool_le (R N x Q : ℕ)
    (hR : 1 ≤ R) (hne : x ≠ N) :
    (∑ q ∈ Icc 1 Q, ‖highProductKernel R N q x‖) ≤
      (((N:ℤ)-(x:ℤ)).natAbs.divisors.card : ℝ) * conductorHarmonicFactor Q ^ 4 := by
  let h := ((N:ℤ)-(x:ℤ)).natAbs
  let E := h.divisors
  let S := Icc 1 Q
  let F (f : ℕ) : ℝ := ∑ e ∈ E with e ∣ f, (e.totient : ℝ)
  let H := conductorHarmonicFactor Q
  have hh : h ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hne))
  have hF (f : ℕ) : 0 ≤ F f := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hq (q : ℕ) (hqS : q ∈ S) :
      ‖highProductKernel R N q x‖ ≤
        ∑ f ∈ S with f ∣ q, (q.totient:ℝ)⁻¹ * F f := by
    have hq0 := (mem_Icc.mp hqS).1
    by_cases hnq : N.Coprime q
    · by_cases hxq : x.Coprime q
      · rw [highProductKernel_eq_primitive_sum R N q x hR hq0 hnq hxq,
          norm_div, Complex.norm_natCast, div_eq_mul_inv]
        calc
          _ ≤ (∑ f ∈ q.divisors with R < f, ‖primitiveProductKernel N x f‖) *
              (q.totient:ℝ)⁻¹ := mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
          _ ≤ (∑ f ∈ q.divisors with R < f, F f) * (q.totient:ℝ)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply sum_le_sum
            intro f hf
            have hfd := (mem_filter.mp hf).1
            refine (primitiveProductKernel_norm_le N x q f hnq hxq
              (Nat.pos_of_mem_divisors hfd) (Nat.dvd_of_mem_divisors hfd)).trans ?_
            apply sum_le_sum_of_subset_of_nonneg
            · intro e he
              obtain ⟨he,hm⟩ := mem_filter.mp he
              have hdvd : e ∣ h := by
                have hdiv := Int.natAbs_dvd_natAbs.mpr hm.dvd
                simpa only [Int.natAbs_natCast,h] using hdiv
              exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd,hh⟩,
                Nat.dvd_of_mem_divisors he⟩
            · intro e _ _
              positivity
          _ ≤ (∑ f ∈ S with f ∣ q, F f)*(q.totient:ℝ)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply sum_le_sum_of_subset_of_nonneg
            · intro f hf
              have hfd := (mem_filter.mp hf).1
              have hd := Nat.dvd_of_mem_divisors hfd
              exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hfd,
                (Nat.le_of_dvd hq0 hd).trans (mem_Icc.mp hqS).2⟩,hd⟩
            · intro f _ _
              exact hF f
          _ = _ := by rw [sum_mul]; apply sum_congr rfl; intro f _; ring
      · have hz : highProductKernel R N q x = 0 := by
          unfold highProductKernel
          have hunit : ¬ IsUnit (x : ZMod q) := fun hu =>
            hxq ((ZMod.isUnit_iff_coprime x q).mp hu)
          simp only [MulChar.map_nonunit _ hunit, star_zero, mul_zero,
            sum_const_zero, zero_div]
        rw [hz, norm_zero]
        exact sum_nonneg fun f _ => mul_nonneg (by positivity) (hF f)
    · have hz : highProductKernel R N q x = 0 := by
        unfold highProductKernel
        have hunit : ¬ IsUnit (N : ZMod q) := fun hu =>
          hnq ((ZMod.isUnit_iff_coprime N q).mp hu)
        simp only [MulChar.map_nonunit _ hunit, zero_mul, sum_const_zero, zero_div]
      rw [hz, norm_zero]
      exact sum_nonneg fun f _ => mul_nonneg (by positivity) (hF f)
  have hfirst :
      (∑ q ∈ S, ∑ f ∈ S with f ∣ q, (q.totient:ℝ)⁻¹ * F f) =
        ∑ f ∈ S, directConductorWeight Q f * F f := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    unfold directConductorWeight
    rw [sum_mul, sum_filter]
  have hsecond :
      (∑ f ∈ S, (f.totient:ℝ)⁻¹ * F f) =
        ∑ e ∈ E, (e.totient:ℝ) * directConductorWeight Q e := by
    unfold F
    simp_rw [mul_sum, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    unfold directConductorWeight
    rw [mul_sum, sum_filter]
    apply sum_congr rfl
    intro f _
    split_ifs <;> simp [mul_comm]
  calc
    _ ≤ ∑ q ∈ S, ∑ f ∈ S with f ∣ q, (q.totient:ℝ)⁻¹ * F f := sum_le_sum hq
    _ = ∑ f ∈ S, directConductorWeight Q f * F f := hfirst
    _ ≤ ∑ f ∈ S, (H^2/(f.totient:ℝ))*F f :=
      sum_le_sum fun f _ => mul_le_mul_of_nonneg_right (directConductorWeight_le Q f) (hF f)
    _ = H^2 * ∑ f ∈ S, (f.totient:ℝ)⁻¹ * F f := by
      rw [mul_sum]
      apply sum_congr rfl
      intro f _
      ring
    _ = H^2 * ∑ e ∈ E, (e.totient:ℝ) * directConductorWeight Q e := by rw [hsecond]
    _ ≤ H^2 * ∑ _e ∈ E, H^2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_le_sum
      intro e he
      have hp : 0 < (e.totient:ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_mem_divisors he)
      calc
        _ ≤ (e.totient:ℝ)*(H^2/(e.totient:ℝ)) :=
          mul_le_mul_of_nonneg_left (directConductorWeight_le Q e) hp.le
        _ = H^2 := by field_simp
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; dsimp [E,h,H]; ring

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
