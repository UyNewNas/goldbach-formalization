import ImbalancedChen.P3BM001ActualSquareRestoration
import ImbalancedChen.P3BM001ActualSquareE2Tail
import ImbalancedChen.P3BM001ExactProductPayment

/-!
# Logarithmic payments for the two remaining actual S3 remainders

Both the single-equality restoration and the signed CRT truncation tail
use the original Gevrey cutoff and actual dyadic carriers.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter Asymptotics
open scoped BigOperators Topology

private theorem square_payment_log_le_power (A : ℕ) {delta : ℝ} (hdelta : 0 < delta) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^A ≤ x^delta := by
  have hO : (fun x : ℝ => (Real.log x)^A) =o[atTop] (fun x : ℝ => x^delta) := by
    simpa only [Real.rpow_natCast] using isLittleO_log_rpow_rpow_atTop (A : ℝ) hdelta
  filter_upwards [hO.bound (by norm_num : (0 : ℝ) < 1), eventually_ge_atTop (1 : ℝ)]
    with x hx hx1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.log_nonneg hx1) A),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx1) delta), one_mul] using hx

private theorem square_payment_lambda_zero {a : MediumAtom} {j k : ℕ}
    (hEmpty : ¬ ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k,
      actualDispersionLambda a d r ≠ 0)
    (d r : ℕ) (hd : d ∈ dyadicCarrier j) (hr : r ∈ dyadicCarrier k) :
    actualDispersionLambda a d r = 0 := by
  by_contra h
  exact hEmpty ⟨d, hd, r, hr, h⟩

private theorem square_payment_occupied_product_le (a : MediumAtom) (j k : ℕ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (hOcc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k,
      actualDispersionLambda a d r ≠ 0) :
    (a.Q1 * (2 : ℝ)^j) * (2 : ℝ)^k ≤ 4 * a.scale^(1 - 9 * sigma) := by
  obtain ⟨d, hd, r, hr, hne⟩ := hOcc
  obtain ⟨p, hp, w, hw, _, _, _, _, h₂, h₃⟩ :=
    literalLambda_nonzero_factors a _ _ _ _ d r hne
  have hprod : (w.1 * p.1) * (w.2 * p.2) = d * r := by
    rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1,
      ← (Nat.mem_divisorsAntidiagonal.mp hw).1]
    ac_rfl
  have hQ1 : 1 ≤ a.Q1 := hAdm.2.2.1
  have hQ2 : 1 ≤ a.Q2 := hAdm.2.2.2.1
  have hQ3 : 1 ≤ a.Q3 := hAdm.2.2.2.2.1
  have h₂le := (e1FactorCarrier_bounds (zero_le_one.trans hQ2) h₂).2
  have h₃le := (e1FactorCarrier_bounds (zero_le_one.trans hQ3) h₃).2
  have hdr : (2 : ℝ)^j * (2 : ℝ)^k ≤ 4 * a.Q2 * a.Q3 := by
    calc
      _ ≤ (d : ℝ) * (r : ℝ) :=
        mul_le_mul (dyadicCarrier_real_bounds hd).1 (dyadicCarrier_real_bounds hr).1
          (by positivity) (Nat.cast_nonneg d)
      _ = ((w.1 * p.1 : ℕ) : ℝ) * ((w.2 * p.2 : ℕ) : ℝ) := by exact_mod_cast hprod.symm
      _ ≤ (2 * a.Q2) * (2 * a.Q3) := mul_le_mul h₂le h₃le (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ = a.Q1 * ((2 : ℝ)^j * (2 : ℝ)^k) := by ring
    _ ≤ a.Q1 * (4 * a.Q2 * a.Q3) := mul_le_mul_of_nonneg_left hdr (zero_le_one.trans hQ1)
    _ = 4 * (a.Q1 * a.Q2 * a.Q3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mediumAdmissible_factorProduct_le_scale_pow a hAdm)
      (by norm_num)

/-- Positive clean separation and the original admissibility suffice for
arbitrary logarithmic saving of the single-equality restoration. -/
theorem exists_actualDyadicSquareRestoration_fixedCutoff_log_saving
    (B A : ℕ) (sigma kappa c0 : ℝ) (hsigma : 0 < sigma) (hc0 : 0 < c0) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
      ∀ (a : MediumAtom), MediumAdmissible B sigma kappa c0 a → x₀ ≤ a.scale →
      ∀ (j k : ℕ) (T : ℝ), 0 < T →
        ‖actualDyadicSquareRestoration a j k GevreyCutoff.cutoff T‖ ≤
          C * a.V * a.U^2 / (a.Q1 * (2 : ℝ)^j * (Real.log a.scale)^A) := by
  obtain ⟨C, hC, xR, _, hR⟩ :=
    actualDyadicSquareRestoration_fixedCutoff_subpower B sigma kappa hsigma
      (epsilon := sigma) hsigma
  obtain ⟨xL, hL⟩ := eventually_atTop.mp
    (square_payment_log_le_power A (by linarith : 0 < 8 * sigma))
  refine ⟨4 * C, by positivity, max 2 (max xR xL),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro a hAdm hx j k T hT
  have hx2 : 2 ≤ a.scale := (le_max_left _ _).trans hx
  have hxR : xR ≤ a.scale := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxL : xL ≤ a.scale := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  let x := a.scale
  let Y := a.Q1 * (2 : ℝ)^j
  let R : ℝ := (2 : ℝ)^k
  have hx0 : 0 < x := by dsimp only [x]; linarith
  have hlog : 0 < Real.log x := Real.log_pos (by dsimp only [x]; linarith)
  have hU : 1 ≤ a.U := hAdm.1
  have hV : 1 ≤ a.V := hAdm.2.1
  have hQ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hDen : 0 < Y * (Real.log x)^A := mul_pos hY (pow_pos hlog _)
  by_cases hOcc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k,
      actualDispersionLambda a d r ≠ 0
  · have hYR : Y * R ≤ 4 * x^(1 - 9 * sigma) :=
      square_payment_occupied_product_le a j k hAdm hOcc
    have hlp : (Real.log x)^A ≤ x^(8 * sigma) := hL x hxL
    refine (hR c0 a hc0 hAdm hxR j k T hT).trans ?_
    change C * a.U * R * x^sigma ≤ 4 * C * a.V * a.U^2 / (Y * (Real.log x)^A)
    apply (le_div_iff₀ hDen).mpr
    calc
      _ = C * a.U * ((Y * R) * x^sigma * (Real.log x)^A) := by ring
      _ ≤ C * a.U * (4 * x^(1 - 9 * sigma) * x^sigma * x^(8 * sigma)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_right hYR (Real.rpow_nonneg hx0.le sigma))
            hlp (pow_nonneg hlog.le _) (by positivity)) (by positivity)
      _ = C * a.U * (4 * ((x^(1 - 9 * sigma) * x^sigma) * x^(8 * sigma))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0,
          show 1 - 9 * sigma + sigma + 8 * sigma = 1 by ring, Real.rpow_one]
        dsimp only [x, MediumAtom.scale]
        ring
  · have hzero : actualDyadicSquareRestoration a j k GevreyCutoff.cutoff T = 0 := by
      unfold actualDyadicSquareRestoration actualDyadicSquareSum
      refine sum_eq_zero fun q _ => sum_eq_zero fun d hd => sum_eq_zero fun r hr => ?_
      simp only [squareWeight, square_payment_lambda_zero hOcc d r hd hr,
        mul_zero, zero_mul, sum_const_zero]
    rw [hzero, norm_zero]
    positivity

private theorem square_payment_crt_rows_zero (a : MediumAtom) (j k : ℕ)
    (psi : ℝ → ℝ) (T : ℝ) (f : ℕ → ℤ → ℂ)
    (hEmpty : ¬ ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k,
      actualDispersionLambda a d r ≠ 0) :
    actualDyadicSquareCRTRows a j k psi T f = 0 := by
  unfold actualDyadicSquareCRTRows
  refine sum_eq_zero fun q _ => sum_eq_zero fun d hd => sum_eq_zero fun r hr =>
    sum_eq_zero fun s _ => sum_eq_zero fun n₁ _ => sum_eq_zero fun n₂ _ => ?_
  simp [squareWeight, square_payment_lambda_zero hEmpty d r hd hr]

/-- The full signed CRT nonzero series can be truncated at the actual
Gevrey cutoff with arbitrary logarithmic saving, for every separation. -/
theorem exists_actualSquareFullCRTNonzero_retained_log_saving
    (A : ℕ) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
      ∀ (B : ℕ) (kappa c0 : ℝ) (a : MediumAtom),
        MediumAdmissible B sigma kappa c0 a → x₀ ≤ a.scale → ∀ (j k : ℕ) (T : ℝ),
        ‖actualSquareFullCRTNonzero a j k T -
          actualSquareRetainedCRT a j k T (actualSquareE2Cutoff a j k)‖ ≤
          C * a.V * a.U^2 / (a.Q1 * (2 : ℝ)^j * (Real.log a.scale)^A) := by
  obtain ⟨xTail, htail⟩ := exists_actualSquareFullCRTNonzero_retained_power_tail 0
  obtain ⟨xGeom, hgeom⟩ := eventually_atTop.mp
    ((eventually_e1SplitScale_reserve hsigma).and
      (square_payment_log_le_power A (by norm_num : (0 : ℝ) < 1)))
  refine ⟨524288, by norm_num, max 2 (max xTail xGeom),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro B kappa c0 a hAdm hx j k T
  have hx2 : 2 ≤ a.scale := (le_max_left _ _).trans hx
  have hxTail : xTail ≤ a.scale := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxGeom : xGeom ≤ a.scale := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  let x := a.scale
  let Y := a.Q1 * (2 : ℝ)^j
  have hx1 : 1 ≤ x := by dsimp only [x]; linarith
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hlog : 0 < Real.log x := Real.log_pos (by dsimp only [x]; linarith)
  have hU : 1 ≤ a.U := hAdm.1
  have hV : 1 ≤ a.V := hAdm.2.1
  have hQ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hDen : 0 < Y * (Real.log x)^A := mul_pos hY (pow_pos hlog _)
  by_cases hOcc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k,
      actualDispersionLambda a d r ≠ 0
  · have hD : (2 : ℝ)^j ≤ x^(sigma / 2) :=
      (actualBlock_scale_bounds a _ _ j k hAdm.2.2.2.1 hAdm.2.2.2.2.1 hOcc).1.trans
        (hgeom x hxGeom).1.1
    have hfirst : a.Q1 ≤ a.U * x^(-sigma) := by
      obtain ⟨_, _, _, _, _, _, _, _, hfirst, _⟩ := hAdm
      exact hfirst.le
    have hYu : Y ≤ a.U := by
      dsimp only [Y]
      calc
        _ ≤ (a.U * x^(-sigma)) * x^(sigma / 2) :=
          mul_le_mul hfirst hD (by positivity) (by positivity)
        _ = a.U * x^(-sigma / 2) := by
          rw [mul_assoc, ← Real.rpow_add hx0, show -sigma + sigma / 2 = -sigma / 2 by ring]
        _ ≤ _ := mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith))
    have hlogx : (Real.log x)^A ≤ x := by
      simpa only [Real.rpow_one] using (hgeom x hxGeom).2
    have hDenBound : Y * (Real.log x)^A ≤ a.V * a.U^2 := by
      calc
        _ ≤ a.U * x := mul_le_mul hYu hlogx (pow_nonneg hlog.le _) (by positivity)
        _ = _ := by dsimp only [x, MediumAtom.scale]; ring
    have hraw : ‖actualSquareFullCRTNonzero a j k T -
        actualSquareRetainedCRT a j k T (actualSquareE2Cutoff a j k)‖ ≤ 524288 := by
      simpa only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] using
        htail hsigma.le hAdm hxTail j k T
    refine hraw.trans ?_
    change (524288 : ℝ) ≤ 524288 * a.V * a.U^2 / (Y * (Real.log x)^A)
    apply (le_div_iff₀ hDen).mpr
    calc
      _ ≤ 524288 * (a.V * a.U^2) := mul_le_mul_of_nonneg_left hDenBound (by norm_num)
      _ = _ := by ring
  · unfold actualSquareFullCRTNonzero actualSquareRetainedCRT
    rw [square_payment_crt_rows_zero a j k _ T _ hOcc,
      square_payment_crt_rows_zero a j k _ T _ hOcc, sub_self, norm_zero]
    positivity

end
end ImbalancedChen.Part3.M001
