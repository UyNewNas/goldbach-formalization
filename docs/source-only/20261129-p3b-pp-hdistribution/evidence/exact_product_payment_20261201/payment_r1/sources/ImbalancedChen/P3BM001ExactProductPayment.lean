import ImbalancedChen.P3BM001ExactProductPartition
import ImbalancedChen.P3BM001ResidueSubpower

/-!
# Uniform payment of every original exact-product entrance correction

The actual uniquely owned blocks are counted together. The original two
medium length inequalities imply Q1*Q2*Q3 <= x^(1-9*sigma); the original
polynomial range of the moving residue pays tau(|a|)^(B+1) at x^sigma.
Thus the sum of the norms of all original linear corrections has a fixed
power saving, before Cauchy and before any post-square restoration.

The final threshold precedes c0 and every admissible atom. No distribution,
SW, smoothing, or E1/E2 budget is assumed in this payment.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology

/-- A direct consequence of the original first two length monomials. -/
theorem mediumAdmissible_factorProduct_le_scale_pow (a : MediumAtom)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a) :
    a.Q1 * a.Q2 * a.Q3 ≤ a.scale ^ (1 - 9 * sigma) := by
  obtain ⟨hU, hV, hQ1, hQ2, hQ3, _, _, _, hfirst, hsecond, _⟩ := hAdm
  have hx : 0 < a.scale :=
    mul_pos (zero_lt_one.trans_le hU) (zero_lt_one.trans_le hV)
  have hQ3sq : a.Q3 ≤ a.Q3 ^ 2 := by nlinarith
  calc
    _ ≤ a.Q1 * a.Q2 * a.Q3 ^ 2 :=
      mul_le_mul_of_nonneg_left hQ3sq (by positivity)
    _ ≤ a.U * (a.Q1 * a.Q2 * a.Q3 ^ 2) :=
      le_mul_of_one_le_left (by positivity) hU
    _ = a.Q1 * (a.U * a.Q2 * a.Q3 ^ 2) := by ring
    _ ≤ (a.U * a.scale ^ (-sigma)) * (a.U * a.Q2 * a.Q3 ^ 2) :=
      mul_le_mul_of_nonneg_right hfirst.le (by positivity)
    _ = (a.U ^ 2 * a.Q2 * a.Q3 ^ 2) * a.scale ^ (-sigma) := by ring
    _ ≤ a.scale ^ (1 - 8 * sigma) * a.scale ^ (-sigma) :=
      mul_le_mul_of_nonneg_right hsecond.le (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1 <;> ring

/-- One constant pays the sum of the norms of all actual block corrections.
It precedes the positive lower-residue constant and every varying atom. -/
theorem actualExactProductCorrections_power_bound (B : ℕ) (sigma kappa : ℝ)
    (hsigma : 0 < sigma) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c0 : ℝ) (a : MediumAtom),
      0 < c0 → MediumAdmissible B sigma kappa c0 a →
      (∑ j ∈ dyadicIndexCarrier (actualProductCap a),
        ∑ k ∈ dyadicIndexCarrier (actualProductCap a),
          ‖actualDyadicExactProductCorrection a j k‖) ≤
        C * a.scale ^ (1 - 8 * sigma) := by
  obtain ⟨C, hC, hres⟩ := residue_divisor_pow_subpower B kappa hsigma
  refine ⟨8 * C, by positivity, ?_⟩
  intro c0 a hc0 hAdm
  have hx : 0 < a.scale :=
    mul_pos (zero_lt_one.trans_le hAdm.1) (zero_lt_one.trans_le hAdm.2.1)
  have hraw := actualDyadicExactProductCorrection_sum_norm_le a hAdm
    (mediumAdmissible_residue_ne_zero a hAdm hc0)
  have hgeom := mediumAdmissible_factorProduct_le_scale_pow a hAdm
  have htau := hres sigma c0 a hc0 hAdm
  calc
    _ ≤ 8 * a.Q1 * a.Q2 * a.Q3 *
        (a.residue.natAbs.divisors.card : ℝ) ^ (B + 1) := hraw
    _ = (8 * (a.Q1 * a.Q2 * a.Q3)) *
        (a.residue.natAbs.divisors.card : ℝ) ^ (B + 1) := by ring
    _ ≤ (8 * a.scale ^ (1 - 9 * sigma)) * (C * a.scale ^ sigma) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hgeom (by norm_num)) htau
        (by positivity) (by positivity)
    _ = (8 * C) * (a.scale ^ (1 - 9 * sigma) * a.scale ^ sigma) := by ring
    _ = _ := by
      rw [← Real.rpow_add hx, show 1 - 9 * sigma + sigma = 1 - 8 * sigma by ring]

private theorem eventually_powerSaving_le_logBudget (C A : ℝ) (hC : 0 ≤ C)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∀ᶠ x : ℝ in atTop, C * x ^ (1 - delta) ≤ x / (Real.log x) ^ A := by
  have hO := isLittleO_log_rpow_rpow_atTop A hdelta
  have hb := (hO.const_mul_left C).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hx hx1 hlog
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hpay : C * (Real.log x) ^ A ≤ x ^ delta := by
    simpa only [Real.norm_eq_abs, one_mul,
      abs_of_nonneg (by positivity : 0 ≤ C * (Real.log x) ^ A),
      abs_of_nonneg (Real.rpow_nonneg hx0.le delta)] using hx
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) A)).mpr
  calc
    _ = (C * (Real.log x) ^ A) * x ^ (1 - delta) := by ring
    _ ≤ x ^ delta * x ^ (1 - delta) :=
      mul_le_mul_of_nonneg_right hpay (Real.rpow_nonneg hx0.le _)
    _ = x := by
      rw [← Real.rpow_add hx0, show delta + (1 - delta) = 1 by ring, Real.rpow_one]

/-- Arbitrary logarithmic accuracy is paid uniformly for all original atoms
and all uniquely owned blocks together; there is no block-dependent threshold. -/
theorem actualExactProductCorrections_log_saving (B : ℕ) (sigma kappa A : ℝ)
    (hsigma : 0 < sigma) :
    ∃ x0 : ℝ, 1 < x0 ∧ ∀ (c0 : ℝ) (a : MediumAtom),
      0 < c0 → MediumAdmissible B sigma kappa c0 a → x0 ≤ a.scale →
      (∑ j ∈ dyadicIndexCarrier (actualProductCap a),
        ∑ k ∈ dyadicIndexCarrier (actualProductCap a),
          ‖actualDyadicExactProductCorrection a j k‖) ≤
        a.scale / (Real.log a.scale) ^ A := by
  obtain ⟨C, hC, hbound⟩ := actualExactProductCorrections_power_bound B sigma kappa hsigma
  obtain ⟨x1, hx1⟩ := eventually_atTop.mp
    (eventually_powerSaving_le_logBudget C A hC.le (by linarith : 0 < 8 * sigma))
  refine ⟨max 2 x1, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro c0 a hc0 hAdm hx
  exact (hbound c0 a hc0 hAdm).trans (hx1 a.scale ((le_max_right _ _).trans hx))

/-- The paid residual in the original signedError, after removing its exact
smooth-tail complement and the complete signed sum of deleted blocks. -/
theorem signedError_sub_tail_sub_deleted_sum_norm_le (B : ℕ) (sigma kappa A : ℝ)
    (hsigma : 0 < sigma) :
    ∃ x0 : ℝ, 1 < x0 ∧ ∀ (c0 : ℝ) (a : MediumAtom),
      0 < c0 → MediumAdmissible B sigma kappa c0 a → x0 ≤ a.scale →
      ‖a.signedError -
        smoothTailSignedError a
          (a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3))
          (a.scale ^ (1 / Real.log (Real.log a.scale))) -
        (∑ j ∈ dyadicIndexCarrier (actualProductCap a),
          ∑ k ∈ dyadicIndexCarrier (actualProductCap a),
            actualDyadicDeletedSignedBlock a j k)‖ ≤
          a.scale / (Real.log a.scale) ^ A := by
  obtain ⟨x0, hx0, hbound⟩ := actualExactProductCorrections_log_saving B sigma kappa A hsigma
  refine ⟨x0, hx0, ?_⟩
  intro c0 a hc0 hAdm hx
  have heq : a.signedError -
      smoothTailSignedError a
        (a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3))
        (a.scale ^ (1 / Real.log (Real.log a.scale))) -
      (∑ j ∈ dyadicIndexCarrier (actualProductCap a),
        ∑ k ∈ dyadicIndexCarrier (actualProductCap a), actualDyadicDeletedSignedBlock a j k) =
      ∑ j ∈ dyadicIndexCarrier (actualProductCap a),
        ∑ k ∈ dyadicIndexCarrier (actualProductCap a), actualDyadicExactProductCorrection a j k := by
    rw [signedError_eq_smoothTail_add_deleted_blocks a hAdm]
    simp only [sum_add_distrib]
    ring
  rw [heq]
  apply (norm_sum_le _ _).trans
  exact (sum_le_sum (fun j _ => norm_sum_le _ _)).trans (hbound c0 a hc0 hAdm hx)

end

end ImbalancedChen.Part3.M001
