import ImbalancedChen.P5OriginalStartsSmoothTail
import ImbalancedChen.P4BSmoothProfileDirectionalDerivativeBudget
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
The fixed-order smooth-weight budget for the actual singleton starts
profile. The derivative on each positive-order transition lies within
that transition's own collar. This is the one-slot geometric input of
the signed prime-product estimate.
-/

namespace ImbalancedChen.P5OriginalStartsSmoothTail

noncomputable section

open Filter Set Topology
open scoped ContDiff BigOperators
open P5OriginalU5CausalFinite (originalSingletonLowerCut eventually_originalSingletonLowerCut_bounds)

/-- Each scaled ordinary derivative of the actual profile has a uniform
polylogarithmic bound on the positive prime axis, for separated collars. -/
theorem exists_singletonSmoothProfile_scaled_derivative (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (kappa : ℝ) (N : ℕ), 2 ≤ N →
      2 * (N : ℝ) ^ (1 - kappa) < (N : ℝ) →
      ∀ x : ℝ, 0 ≤ x →
        x ^ j * |iteratedDeriv j (singletonSmoothProfile kappa N) x| ≤
          C * (2 + Real.log (N : ℝ) ^ 7) ^ j := by
  obtain ⟨C, hC, hbase⟩ := P4B.exists_smoothTransition_global_derivative_bound j
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro kappa N hN hsep x hx
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans hNreal
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hNreal
  let L : ℝ := (N : ℝ) ^ (1 - kappa)
  let H : ℝ := singletonUpperWidth N
  let R : ℝ := 2 + Real.log (N : ℝ) ^ 7
  have hL : 0 < L := Real.rpow_pos_of_pos hNpos _
  have hH : 0 < H := div_pos hNpos (pow_pos hlog _)
  have hR : 2 ≤ R := le_add_of_nonneg_right (pow_nonneg hlog.le _)
  have hsep' : 2 * L < (N : ℝ) := hsep
  change x ^ j * |iteratedDeriv j (singletonSmoothProfile kappa N) x| ≤ C * R ^ j
  by_cases hj : j = 0
  · subst j
    simpa only [pow_zero, one_mul, mul_one, iteratedDeriv_zero,
      abs_of_nonneg (singletonSmoothProfile_bounds kappa N x).1] using
      (singletonSmoothProfile_bounds kappa N x).2.trans hC
  have hjpos : 0 < j := Nat.pos_of_ne_zero hj
  by_cases hxN : x < (N : ℝ)
  · have heq : singletonSmoothProfile kappa N =ᶠ[𝓝 x]
        (fun y => Real.smoothTransition (-1 + L⁻¹ * y)) := by
      filter_upwards [Iio_mem_nhds hxN] with y hy
      have hyN : y < (N : ℝ) := hy
      have hr : (1 : ℝ) ≤ 1 + ((N : ℝ) - y) / singletonUpperWidth N :=
        le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hyN.le) hH.le)
      rw [singletonSmoothProfile, Real.smoothTransition.one_of_one_le hr, mul_one]
      congr 1
      change y / L - 1 = -1 + L⁻¹ * y
      rw [div_eq_mul_inv]
      ring
    rw [heq.iteratedDeriv_eq j, P4B.iteratedDeriv_comp_real_affine j Real.smoothTransition Real.smoothTransition.contDiff]
    by_cases hfar : 2 * L < x
    · have harg : 1 < -1 + L⁻¹ * x := by
        rw [mul_comm L⁻¹ x, ← div_eq_mul_inv]
        have hdiv : 2 < x / L := (lt_div_iff₀ hL).2 hfar
        linarith only [hdiv]
      rw [P4B.smoothTransition_iteratedDeriv_eq_zero_of_one_lt j hjpos harg,
        mul_zero, abs_zero, mul_zero]
      positivity
    · have hratio : x * L⁻¹ ≤ R := by
        rw [← div_eq_mul_inv]
        have hdiv : x / L ≤ 2 := (div_le_iff₀ hL).2 (le_of_not_gt hfar)
        exact hdiv.trans hR
      rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hL)]
      calc
        _ = (x * L⁻¹) ^ j * |iteratedDeriv j Real.smoothTransition (-1 + L⁻¹ * x)| := by
          rw [mul_pow, mul_assoc]
        _ ≤ R ^ j * C := mul_le_mul (pow_le_pow_left₀ (by positivity) hratio _)
          (hbase _) (abs_nonneg _) (by positivity)
        _ = _ := mul_comm _ _
  · have hbasepoint : 2 * L < x := hsep'.trans_le (le_of_not_gt hxN)
    have heq : singletonSmoothProfile kappa N =ᶠ[𝓝 x]
        (fun y => Real.smoothTransition (1 + (N : ℝ) / H + (-H⁻¹) * y)) := by
      filter_upwards [Ioi_mem_nhds hbasepoint] with y hy
      have hyl : 2 * L < y := hy
      have hl : (1 : ℝ) ≤ y / L - 1 := by
        linarith only [(le_div_iff₀ hL).2 hyl.le]
      unfold singletonSmoothProfile
      change Real.smoothTransition (y / L - 1) * Real.smoothTransition
          (1 + ((N : ℝ) - y) / H) = _
      rw [Real.smoothTransition.one_of_one_le hl, one_mul]
      congr 1
      simp only [div_eq_mul_inv]
      ring
    rw [heq.iteratedDeriv_eq j, P4B.iteratedDeriv_comp_real_affine j Real.smoothTransition Real.smoothTransition.contDiff]
    by_cases hfar : (N : ℝ) + H < x
    · have harg : 1 + (N : ℝ) / H + (-H⁻¹) * x < 0 := by
        rw [neg_mul, mul_comm H⁻¹ x, ← div_eq_mul_inv]
        have hdiv : 1 + (N : ℝ) / H < x / H := by
          rw [lt_div_iff₀ hH, add_mul, one_mul, div_mul_cancel₀ _ hH.ne', add_comm H]
          exact hfar
        linarith only [hdiv]
      rw [P4B.smoothTransition_iteratedDeriv_eq_zero_of_neg j harg,
        mul_zero, abs_zero, mul_zero]
      positivity
    · have hNH : (N : ℝ) / H = Real.log (N : ℝ) ^ 7 := by
        dsimp [H, singletonUpperWidth]
        field_simp [hNpos.ne', hlog.ne']
      have hratio : x * H⁻¹ ≤ R := by
        rw [← div_eq_mul_inv]
        calc
          x / H ≤ ((N : ℝ) + H) / H :=
            div_le_div_of_nonneg_right (le_of_not_gt hfar) hH.le
          _ ≤ R := by
            rw [add_div, div_self hH.ne', hNH]
            dsimp [R]
            linarith
      rw [abs_mul, abs_pow, abs_neg, abs_of_pos (inv_pos.mpr hH)]
      calc
        _ = (x * H⁻¹) ^ j *
            |iteratedDeriv j Real.smoothTransition (1 + (N : ℝ) / H + (-H⁻¹) * x)| := by
          rw [mul_pow, mul_assoc]
        _ ≤ R ^ j * C := mul_le_mul (pow_le_pow_left₀ (by positivity) hratio _)
          (hbase _) (abs_nonneg _) (by positivity)
        _ = _ := mul_comm _ _

/-- The concrete smooth singleton prime weight has the required fixed
polylogarithmic Euler derivative bound. The argument is log prime, so
the derivative is taken after the exact change of variables p = exp v. -/
theorem exists_singletonSmoothProfile_log_derivative (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ kappa : ℝ, 0 < kappa → kappa < 1 →
      ∀ᶠ N : ℕ in atTop, ∀ v : ℝ,
        |iteratedDeriv k (fun u => singletonSmoothProfile kappa N (Real.exp u)) v| ≤
          C * (2 + Real.log (N : ℝ) ^ 7) ^ k := by
  classical
  choose B hB hbound using exists_singletonSmoothProfile_scaled_derivative
  let C : ℝ := ∑ j ∈ Finset.range (k + 1), B j
  have hC : 0 < C := by
    refine (hB 0).trans_le ?_
    exact Finset.single_le_sum (fun j _ => (hB j).le) (Finset.mem_range.mpr (by omega))
  refine ⟨k.factorial * C, by positivity, ?_⟩
  intro kappa hkappa hkappa1
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_originalSingletonLowerCut_bounds kappa hkappa hkappa1] with N hN hcut
  intro v
  have hsep : 2 * (N : ℝ) ^ (1 - kappa) < (N : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast hcut.1)
  let p : ℝ := Real.exp v
  let R : ℝ := 2 + Real.log (N : ℝ) ^ 7
  let g : ℝ → ℝ := fun y => singletonSmoothProfile kappa N (p * y)
  let f : ℝ → ℝ := fun u => Real.exp (u - v)
  have hp : 0 < p := Real.exp_pos _
  have hR : 1 ≤ R := by
    have hl : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    dsimp [R]
    linarith [pow_nonneg hl 7]
  have hg : ContDiff ℝ ∞ g :=
    singletonSmoothProfile_contDiff kappa N |>.comp (contDiff_const.mul contDiff_id)
  have hf : ContDiff ℝ ∞ f := Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)
  have hf0 : f v = 1 := by simp [f]
  have hout (j : ℕ) (hj : j ≤ k) :
      ‖iteratedFDeriv ℝ j g (f v)‖ ≤ C * R ^ k := by
    have hBj : B j ≤ C :=
      Finset.single_le_sum (fun i _ => (hB i).le)
        (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
    rw [hf0, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    change |iteratedDeriv j (fun y => singletonSmoothProfile kappa N (p * y)) 1| ≤ _
    rw [iteratedDeriv_comp_const_mul (singletonSmoothProfile_contDiff kappa N) p,
      abs_mul, abs_pow, abs_of_pos hp, mul_one]
    exact (hbound j kappa N hN hsep p hp.le).trans
      (mul_le_mul hBj (pow_le_pow_right₀ hR hj) (by positivity) hC.le)
  have hin (j : ℕ) (_hj : 1 ≤ j) (_hjk : j ≤ k) :
      ‖iteratedFDeriv ℝ j f v‖ ≤ (1 : ℝ) ^ j := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    change |iteratedDeriv j (fun u => Real.exp (u - v)) v| ≤ _
    rw [iteratedDeriv_comp_sub_const j Real.exp v, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
    simp
  have hcomp := norm_iteratedFDeriv_comp_le hg hf
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl k) v hout hin
  have heq : g ∘ f = fun u => singletonSmoothProfile kappa N (Real.exp u) := by
    funext u
    dsimp [g, f, p, Function.comp_def]
    rw [← Real.exp_add, show v + (u - v) = u by ring]
  rw [heq, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, one_pow, mul_one] at hcomp
  change _ ≤ _ * R ^ k
  exact hcomp.trans_eq (by ring)

end

end ImbalancedChen.P5OriginalStartsSmoothTail
