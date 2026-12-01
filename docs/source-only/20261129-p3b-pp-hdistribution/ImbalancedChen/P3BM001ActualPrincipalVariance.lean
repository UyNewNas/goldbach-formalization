import ImbalancedChen.P3BM001ActualBlockGeometry
import ImbalancedChen.Part3E1MediumCaps

/-!
# Principal variance on the actual retained dyadic blocks

The coefficient supports, smooth cutoff, rough cutoff and both product
blocks are now the actual finite objects from the signed-error partition.
For an occupied block the manuscript geometry is derived from the original
MediumAdmissible hypotheses. An unoccupied block is exactly zero.

This consumes the accepted fixed-support principal-variance theorem; it
does not assume a free Lambda bound, an occupied-block size bound, or any
of the geometric premises of that theorem.
-/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter
open scoped BigOperators Topology

/-- The manuscript principal variance at one actual retained `(d,r)`
dyadic block, with its original x-dependent smooth and rough cutoffs. -/
def actualDyadicPrincipalVariance (a : MediumAtom) (j k : ℕ) (psi : ℝ → ℝ) : ℂ :=
  let z := a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)
  let y := a.scale ^ (1 / Real.log (Real.log a.scale))
  literalPrincipalVariance a (smoothMajorantCarrier a.Q1)
    (dyadicCarrier j) (dyadicCarrier k)
    (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
    (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3) psi

private theorem literalPrincipalVariance_eq_zero_of_lambda_eq_zero
    (a : MediumAtom) (Q D R Is It Iu Iv : Finset ℕ) (psi : ℝ → ℝ)
    (hz : ∀ d ∈ D, ∀ r ∈ R, literalLambda a Is It Iu Iv d r = 0) :
    literalPrincipalVariance a Q D R Is It Iu Iv psi = 0 := by
  have hv : varianceBlock a.alphaCarrier Q D R a.alpha
      (literalLambda a Is It Iu Iv) (fun q => psi ((q : ℝ) / a.Q1)) = 0 := by
    unfold varianceBlock
    apply sum_eq_zero
    intro q _
    apply sum_eq_zero
    intro d hd
    apply sum_eq_zero
    intro r hr
    apply sum_eq_zero
    intro s _
    rw [hz d hd r hr]
    simp
  rw [literalPrincipalVariance, hv, mul_zero]

/-- The exact manuscript-scale estimate for every actual retained block.
The family-wide constant and threshold precede both dyadic indices. The
original uniform SW is the only distribution input; the original medium
admissibility supplies all coefficient and geometric premises. -/
theorem uniformAuxiliarySW_actualDyadicPrincipalVariance
    {ι : Type*} (F : ι → MediumAtom) (B C0 : ℕ) (sigma kappa c0 : ℝ)
    (hsigma : 0 < sigma)
    (hAdm : ∀ i, MediumAdmissible B sigma kappa c0 (F i))
    (hSW : UniformAuxiliarySW F C0) (A : ℝ)
    (psi : ℝ → ℝ) (hpsi : ∀ t, 0 ≤ psi t ∧ psi t ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
      ∀ i : ι, x0 ≤ (F i).scale → ∀ j k : ℕ,
        ‖actualDyadicPrincipalVariance (F i) j k psi‖ ≤
          C * (F i).V * (F i).U ^ 2 /
            (((F i).Q1 * (2 : ℝ)^j) * (Real.log (F i).scale)^A) := by
  have hU : ∀ i, 1 ≤ (F i).U := fun i => (hAdm i).1
  have hV : ∀ i, 1 ≤ (F i).V := fun i => (hAdm i).2.1
  have ha : ∀ i, ∀ n ∈ (F i).alphaCarrier, ‖(F i).alpha n‖ ≤ 1 := by
    intro i
    rcases hAdm i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ha, _⟩
    exact ha
  have h2 : ∀ i, ∀ n ∈ factorCarrier (F i).Q2, ‖(F i).gamma2 n‖ ≤ 1 := by
    intro i n hn
    rcases hAdm i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h2, _⟩
    exact (h2 n hn).1
  have h3 : ∀ i, ∀ n ∈ factorCarrier (F i).Q3, ‖(F i).gamma3 n‖ ≤ 1 := by
    intro i n hn
    rcases hAdm i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h3⟩
    exact (h3 n hn).1
  obtain ⟨C, hC, xP, hxP, hbound⟩ :=
    uniformAuxiliarySW_literalPrincipalVariance_bound F C0 hSW hU hV ha h2 h3
      hsigma A psi hpsi
  obtain ⟨xG, hxG⟩ := eventually_atTop.mp (eventually_e1SplitScale_reserve hsigma)
  refine ⟨C, hC, max xP (max xG 2), hxP.trans_le (le_max_left _ _), ?_⟩
  intro i hi j k
  let a := F i
  let z := a.scale ^ (1 / (Real.log (Real.log a.scale)) ^ 3)
  let y := a.scale ^ (1 / Real.log (Real.log a.scale))
  have hiP : xP ≤ a.scale := (le_max_left _ _).trans hi
  have hiG : xG ≤ a.scale :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hi)
  have hX2 : 2 ≤ a.scale :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hi)
  have hX1 : 1 ≤ a.scale := (by norm_num : (1 : ℝ) ≤ 2).trans hX2
  have hX0 : 0 < a.scale := zero_lt_one.trans_le hX1
  have hU0 : 0 ≤ a.U := zero_le_one.trans (hU i)
  have hQ1 : 1 ≤ a.Q1 := (hAdm i).2.2.1
  have hQ2 : 1 ≤ a.Q2 := (hAdm i).2.2.2.1
  have hQ3 : 1 ≤ a.Q3 := (hAdm i).2.2.2.2.1
  have hDj : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
  have hTk : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
  have hY : 1 ≤ a.Q1 * (2 : ℝ)^j :=
    (show (1 : ℝ) = 1 * 1 by norm_num).le.trans
      (mul_le_mul hQ1 hDj zero_le_one (zero_le_one.trans hQ1))
  change ‖literalPrincipalVariance a (smoothMajorantCarrier a.Q1)
    (dyadicCarrier j) (dyadicCarrier k)
    (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
    (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3) psi‖ ≤
      C * a.V * a.U^2 / ((a.Q1 * (2 : ℝ)^j) * (Real.log a.scale)^A)
  by_cases hocc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k,
      literalLambda a (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
        (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3) d r ≠ 0
  · obtain ⟨hDcap, hTcap⟩ := actualBlock_scale_bounds a z y j k hQ2 hQ3 hocc
    have hDsub : (2 : ℝ)^j ≤ a.scale ^ (sigma/2) :=
      hDcap.trans (hxG a.scale hiG).1
    have hQmargin : a.Q1 < a.U * a.scale ^ (-sigma) := by
      rcases hAdm i with ⟨_, _, _, _, _, _, _, _, h, _⟩
      exact h
    have hmargin : a.Q1 * (2 : ℝ)^j ≤ a.U * a.scale ^ (-sigma/3) := by
      calc
        _ ≤ (a.U * a.scale ^ (-sigma)) * a.scale ^ (sigma/2) :=
          mul_le_mul hQmargin.le hDsub (by positivity) (by positivity)
        _ = a.U * (a.scale ^ (-sigma) * a.scale ^ (sigma/2)) := by ring
        _ = a.U * a.scale ^ (-sigma + sigma/2) := by rw [← Real.rpow_add hX0]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
          (zero_le_one.trans (hU i))
    have hQ23 : a.Q2 * a.Q3 ≤ a.scale :=
      (medium_e1_factorLengths_le_scale hsigma.le hX1 (hAdm i)).2
    have hrough : (2 : ℝ)^k ≤ 4 * a.scale^2 := by
      calc
        _ ≤ 4 * a.Q2 * a.Q3 := hTcap
        _ = 4 * (a.Q2 * a.Q3) := by ring
        _ ≤ 4 * a.scale := mul_le_mul_of_nonneg_left hQ23 (by norm_num)
        _ ≤ 4 * a.scale^2 := by nlinarith [sq_nonneg (a.scale-1)]
    apply hbound i hiP (a.Q1 * (2 : ℝ)^j) ((2 : ℝ)^k)
      (smoothMajorantCarrier a.Q1) (dyadicCarrier j) (dyadicCarrier k)
      (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
      (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3)
      hY hmargin hTk hrough
    · exact fun q hq => smoothMajorantCarrier_pos hQ1 hq
    · intro d hd
      have hh : (0 : ℝ) < d := (by positivity : 0 < (2 : ℝ)^j).trans_le
        (dyadicCarrier_real_bounds hd).1
      exact_mod_cast hh
    · exact fun r hr => (dyadicCarrier_real_bounds hr).1
    · exact dyadicCarrier_subset k
    · exact fun q hq d hd => smoothMajorant_dyadic_product_bounds hQ1 hq hd
  · have hz : ∀ d ∈ dyadicCarrier j, ∀ r ∈ dyadicCarrier k,
        literalLambda a (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
          (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3) d r = 0 := by
      intro d hd r hr
      by_contra hn
      exact hocc ⟨d, hd, r, hr, hn⟩
    rw [literalPrincipalVariance_eq_zero_of_lambda_eq_zero a _ _ _ _ _ _ _ psi hz,
      norm_zero]
    have hlog : 0 ≤ Real.log a.scale := Real.log_nonneg hX1
    exact div_nonneg
      (mul_nonneg (mul_nonneg hC.le (zero_le_one.trans (hV i))) (sq_nonneg _))
      (mul_nonneg (zero_le_one.trans hY) (Real.rpow_nonneg hlog A))

end
end ImbalancedChen.Part3.M001
