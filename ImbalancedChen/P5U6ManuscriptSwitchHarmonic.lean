import ImbalancedChen.P5U6ManuscriptPairMean

/-! Reciprocal-prime means with the selected logarithmic denominator.
The real residual scale is compared to the same dyadic scales as the
ordinary pair estimate. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter MeasureTheory
open scoped Classical BigOperators Topology

/-- Closed original affine bands at a real residual scale admit the
upper geometric integral with the original selected slot. -/
theorem exists_affine_switch_harmonic_upper {d r : ℕ} (slot : Fin d)
    (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ)
    (hL : ∀ j, L j ≠ 0) (hc : ∀ j, c j ≤ 1) (epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ U : ℝ, T ≤ U → ∀ P : Finset (Fin d → ℕ),
      (∀ p ∈ P, (∀ k, (p k).Prime) ∧
        (∀ k, (50 / 227 : ℝ) ≤ Real.log (p k : ℝ) / Real.log U ∧
          Real.log (p k : ℝ) / Real.log U ≤ 5 / 11) ∧
        (∀ j, L j (fun k => Real.log (p k : ℝ) / Real.log U) ≤ c j)) →
      (∑ p ∈ P, (∏ k, 1 / (p k : ℝ)) * (1 / (Real.log (p slot : ℝ) / Real.log U))) ≤
        (∫ x in logPrimeBox (fun _ : Fin d => (1 / 5 : ℝ)) (fun _ => 1 / 2) ∩ primeAffineGateRegion L c,
          (1 / x slot) * ∏ k, 1 / x k) + epsilon := by
  let cube := logPrimeBox (fun _ : Fin d => (1 / 5 : ℝ)) (fun _ => 1 / 2)
  let test (x : Fin d → ℝ) := 1 / x slot
  let I := ∫ x in cube ∩ primeAffineGateRegion L c, test x * ∏ k, 1 / x k
  have hcontTest : ContinuousOn test (Set.univ.pi (fun _ : Fin d => Set.Icc (1 / 5 : ℝ) (1 / 2))) := by
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 5) (Set.mem_univ_pi.mp hx slot).1).ne'
  let amp (e : ℝ) := (1 + e) / (1 - e) ^ r
  have hcont : ContinuousAt (fun e : ℝ => amp e * (I + epsilon / 2)) 0 := by
    unfold amp
    fun_prop (disch := norm_num)
  obtain ⟨S, hS, hnear⟩ := Metric.continuousAt_iff.mp hcont (epsilon / 2) (half_pos heps)
  let e := min (1 / 12 : ℝ) (S / 2)
  have he : 0 < e := lt_min (by norm_num) (half_pos hS)
  have he12 : e ≤ 1 / 12 := min_le_left _ _
  have he1 : 0 < 1 - e := by linarith only [he12]
  have ha : 0 ≤ amp e := by dsimp [amp]; positivity
  have hbudget : amp e * (I + epsilon / 2) ≤ I + epsilon := by
    have hh := hnear (x := e) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos he]
      exact (min_le_right _ _).trans_lt (half_lt_self hS))
    simp only [Real.dist_eq, amp, add_zero, sub_zero, one_pow, div_one, one_mul] at hh
    linarith only [(abs_lt.mp hh).2]
  let J (m : ℕ) := ∫ x in cube, test x * affinePrimeGateRamp L c true m x * ∏ k, 1 / x k
  have hJ : Tendsto J atTop (𝓝 I) :=
    tendsto_integral_affinePrimeGateRamp (by norm_num : (0 : ℝ) < 1 / 5) L c hL test hcontTest true
  obtain ⟨m, hm⟩ := (hJ.eventually (gt_mem_nhds (by linarith : I < I + epsilon / 4))).exists
  let f (x : Fin d → ℝ) := test x * affinePrimeGateRamp L c true m x
  have hf := hcontTest.mul (continuous_affinePrimeGateRamp L c true m).continuousOn
  let B (n : ℕ) := actualPrimeBoxTestSum n (fun _ : Fin d => (1 / 5 : ℝ)) (fun _ => 1 / 2) f
  have hB : Tendsto B atTop (𝓝 (J m)) := tendsto_actualPrimeBoxTestSum_cube (by norm_num) (by norm_num) f hf
  have hlogTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpowTop : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
  have hS : ∀ᶠ n : ℕ in atTop, B n < J m + epsilon / 4 ∧ 2 ≤ n ∧
      ((m : ℝ) + 1) * Real.log 2 / e ≤ Real.log (n : ℝ) ∧ 3 ≤ (n : ℝ) ^ (1 / 5 : ℝ) :=
    (hB.eventually (gt_mem_nhds (by linarith : J m < J m + epsilon / 4))).and
      ((eventually_ge_atTop 2).and ((hlogTop.eventually (eventually_ge_atTop _)).and
        (hpowTop.eventually (eventually_ge_atTop _))))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hS
  have hT2 : (2 : ℝ) ≤ (max 2 T : ℕ) := by exact_mod_cast le_max_left 2 T
  refine ⟨2 * (max 2 T : ℕ), by linarith only [hT2], ?_⟩
  intro U hU P hP
  have hU1 : 1 < U := by linarith only [hT2, hU]
  let n := dyadicFloor U
  obtain ⟨hnU, hUn⟩ := dyadicFloor_bounds hU1
  have hnT : T ≤ n := by
    have hh : (max 2 T : ℕ) < (n : ℝ) := by linarith only [hU, hUn]
    exact (le_max_right 2 T).trans (by exact_mod_cast hh.le)
  obtain ⟨hBn, hn2, hlog, hpow⟩ := hT n hnT
  have hn1 : 1 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln := Real.log_pos (by exact_mod_cast hn1 : (1 : ℝ) < n)
  have hlU := Real.log_pos hU1
  let s := Real.log U / Real.log (n : ℝ)
  have hs1 : 1 ≤ s := (one_le_div hln).mpr (Real.log_le_log hn0 hnU)
  have hsM : s ≤ 1 + e / ((m : ℝ) + 1) := by
    have hm0 : 0 < (m : ℝ) + 1 := by positivity
    have hh := (div_le_iff₀ he).mp hlog
    have hh' : Real.log 2 ≤ e * Real.log (n : ℝ) / ((m : ℝ) + 1) := by
      apply (le_div_iff₀ hm0).mpr
      nlinarith only [hh]
    have hlogUn := Real.log_lt_log (zero_lt_one.trans hU1) hUn
    rw [Real.log_mul (by norm_num) hn0.ne'] at hlogUn
    apply (div_le_iff₀ hln).mpr
    linarith only [hh', hlogUn, show (1 + e / ((m : ℝ) + 1)) * Real.log (n : ℝ) =
      Real.log (n : ℝ) + e * Real.log (n : ℝ) / ((m : ℝ) + 1) by ring]
  have hs : s ≤ 1 + e := hsM.trans
    (add_le_add le_rfl (div_le_self he.le (le_add_of_nonneg_left (Nat.cast_nonneg m))))
  let A := actualPrimeBoxTuples n (fun _ : Fin d => (1 / 5 : ℝ)) (fun _ => 1 / 2)
  let x (p : Fin d → ℕ) := actualPrimeTupleLog n p
  let y (p : Fin d → ℕ) (k : Fin d) := Real.log (p k : ℝ) / Real.log U
  have hy (p : Fin d → ℕ) (hp : p ∈ P) (k : Fin d) := (hP p hp).2.1 k
  have hpoint (p : Fin d → ℕ) : x p = s • y p := by
    funext k
    change Real.log (p k : ℝ) / Real.log (n : ℝ) = s * (Real.log (p k : ℝ) / Real.log U)
    dsimp only [s]
    field_simp [hln.ne', hlU.ne']
  have hcoords (p : Fin d → ℕ) (hp : p ∈ P) (k : Fin d) :
      1 / 5 ≤ x p k ∧ x p k < 1 / 2 := by
    have hpos : 0 ≤ y p k := (by norm_num : (0 : ℝ) ≤ 50 / 227).trans (hy p hp k).1
    rw [hpoint]
    change 1 / 5 ≤ s * y p k ∧ s * y p k < 1 / 2
    refine ⟨((by norm_num : (1 / 5 : ℝ) ≤ 50 / 227).trans (hy p hp k).1).trans
      (le_mul_of_one_le_left hpos hs1), ?_⟩
    exact (mul_le_mul (hs.trans (add_le_add le_rfl he12)) (hy p hp k).2 hpos (by positivity)).trans_lt
      (by norm_num)
  have hmap : P ⊆ A := by
    intro p hp
    apply (mem_actualPrimeBoxTuples_log_iff hn1 _ _ _).2
    refine ⟨?_, mem_logPrimeBox.mpr (hcoords p hp)⟩
    intro k
    have hpk := (hP p hp).1 k
    refine ⟨hpk, fun hd => ?_⟩
    have hp3 : (3 : ℝ) ≤ p k :=
      hpow.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1.le) (hcoords p hp k).1).trans_eq
        (actualPrimeTupleLog_rpow hn1 p (fun l => ((hP p hp).1 l).pos) k))
    rw [Nat.prime_eq_prime_of_dvd_pow hpk Nat.prime_two hd, Nat.cast_ofNat] at hp3
    norm_num at hp3
  have hRamp (p : Fin d → ℕ) (hp : p ∈ P) :
      (1 - e) ^ r ≤ affinePrimeGateRamp L c true m (x p) := by
    rw [show (1 - e) ^ r = ∏ _j : Fin r, (1 - e) by simp, affinePrimeGateRamp]
    apply Finset.prod_le_prod (fun _ _ => he1.le)
    intro j _
    simp only [if_true, affinePrimeClamp]
    apply le_max_of_le_right
    apply le_min (by linarith only [he])
    have hj : L j (x p) ≤ c j + e / ((m : ℝ) + 1) := by
      rw [hpoint, map_smul, smul_eq_mul]
      have h₀ := mul_le_mul_of_nonneg_left ((hP p hp).2.2 j) (zero_le_one.trans hs1)
      have h₁ := mul_le_mul_of_nonneg_left (hc j) (sub_nonneg.mpr hs1)
      nlinarith only [h₀, h₁, hsM]
    have hh := mul_le_mul_of_nonneg_left hj (show 0 ≤ (m : ℝ) + 1 by positivity)
    rw [mul_add, mul_div_cancel₀ _ (by positivity : (m : ℝ) + 1 ≠ 0)] at hh
    linarith only [hh]
  let g (p : Fin d → ℕ) := (∏ k, 1 / ((p k : ℝ) - 1)) * f (x p)
  have hgnonneg (p : Fin d → ℕ) (hp : p ∈ A) : 0 ≤ g p := by
    obtain ⟨hprime, hxp⟩ := (mem_actualPrimeBoxTuples_log_iff hn1 _ _ _).mp hp
    unfold g f test
    refine mul_nonneg (Finset.prod_nonneg (fun k _ =>
      one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast (hprime k).1.one_lt.le)))) ?_
    exact mul_nonneg (one_div_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 1 / 5).trans (mem_logPrimeBox.mp hxp slot).1))
      (affinePrimeGateRamp_bounds L c true m _).1
  have hterm (p : Fin d → ℕ) (hp : p ∈ P) :
      (∏ k, 1 / (p k : ℝ)) * (1 / y p slot) ≤ amp e * g p := by
    let W := ∏ k, 1 / ((p k : ℝ) - 1)
    have hW : 0 ≤ W := Finset.prod_nonneg fun k _ =>
      one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast ((hP p hp).1 k).one_lt.le))
    have hslot : 0 ≤ test (x p) := one_div_nonneg.mpr
      ((by norm_num : (0 : ℝ) ≤ 1 / 5).trans (hcoords p hp slot).1)
    have htest : 1 / y p slot = s * test (x p) := by
      dsimp only [test]
      rw [hpoint]
      change 1 / y p slot = s * (1 / (s * y p slot))
      have hpos := (by norm_num : (0 : ℝ) < 50 / 227).trans_le (hy p hp slot).1
      field_simp [(zero_lt_one.trans_le hs1).ne', hpos.ne']
    have hw : (∏ k, 1 / (p k : ℝ)) ≤ W := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro k _
      exact one_div_le_one_div_of_le (sub_pos.mpr (by exact_mod_cast ((hP p hp).1 k).one_lt)) (by linarith)
    calc
      _ ≤ W * (1 / y p slot) := mul_le_mul_of_nonneg_right hw
        (one_div_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 50 / 227).trans (hy p hp slot).1))
      _ ≤ (1 + e) * (W * test (x p)) := by
        rw [htest, ← mul_left_comm s]
        exact mul_le_mul_of_nonneg_right hs (mul_nonneg hW hslot)
      _ = amp e * (W * (test (x p) * (1 - e) ^ r)) := by
        unfold amp
        field_simp [he1.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hRamp p hp) hslot) hW) ha
  calc
    _ ≤ ∑ p ∈ P, amp e * g p := Finset.sum_le_sum hterm
    _ ≤ amp e * B n := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hmap
        (fun p hp _ => hgnonneg p hp)) ha
    _ ≤ amp e * (I + epsilon / 2) := mul_le_mul_of_nonneg_left (by linarith only [hBn, hm]) ha
    _ ≤ _ := hbudget

end

end ImbalancedChen.P5U6CausalLevelGeometry
