import ImbalancedChen.P3BM001ActualCrossNonzero
import ImbalancedChen.P3BM001ActualCrossRejection
import ImbalancedChen.P3BM001ActualCrossRestoration
import ImbalancedChen.P3BM001ActualCrossZero

/-!
The fixed Gevrey form of `ana:cross`. The restored progression, exact
prime-factor zero loss, finite signed E1 window, and both corrections are
the already constructed sums on the same actual physical atom.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter Asymptotics MeasureTheory
open scoped BigOperators Topology

private theorem cross_dyadic_card (j : ℕ) :
    ((dyadicCarrier j).card : ℝ) = (2 : ℝ)^j := by
  unfold dyadicCarrier
  rw [Nat.card_Ico, pow_succ]
  have h : 2^j * 2 - 2^j = (2 : ℕ)^j := by omega
  rw [h, Nat.cast_pow, Nat.cast_ofNat]

private theorem cross_actualQ_card (a : MediumAtom) (hQ : 1 ≤ a.Q1) :
    ((smoothMajorantCarrier a.Q1).card : ℝ) ≤ 5 * a.Q1 / 2 := by
  have hsub : smoothMajorantCarrier a.Q1 ⊆ Ioc 0 ⌊5 * a.Q1 / 2⌋₊ := by
    intro q hq
    exact mem_Ioc.mpr ⟨smoothMajorantCarrier_pos hQ hq, (mem_Icc.mp hq).2⟩
  have h := card_le_card hsub
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

private theorem cross_log_pow_eventually_le_scale (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ A ≤ x := by
  have h : (fun x : ℝ => Real.log x ^ A) =o[atTop] (fun x : ℝ => x) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      isLittleO_log_rpow_rpow_atTop (A : ℝ) (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h.bound (show (0 : ℝ) < 1 by norm_num), eventually_ge_atTop (1 : ℝ)]
    with x hx hx1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.log_nonneg hx1) _),
    abs_of_nonneg (zero_le_one.trans hx1), one_mul] using hx

private theorem actualCross_tail_absorbed (A : ℕ) :
    ∃ x0 : ℝ, ∀ {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom},
      0 ≤ sigma → MediumAdmissible B sigma kappa c0 a → x0 ≤ a.scale →
      ∀ j k : ℕ,
      ‖(∑ d ∈ dyadicCarrier j, E1Finite.sameCutoffFullS2FixedD
          (smoothMajorantCarrier a.Q1) (dyadicCarrier k) a.alphaCarrier d a.residue a.V
          (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha) -
        (a.V : ℂ) * actualDyadicRetainedCrossE1 a j k‖ ≤
          393216 * a.V * a.U^2 / (a.Q1 * (2 : ℝ)^j * (Real.log a.scale)^A) := by
  obtain ⟨xT, hT⟩ := exists_actualCross_retained_tail 12
  obtain ⟨xS, hS⟩ := eventually_atTop.mp
    (eventually_mediumGevreyS2_splitScale_le_scale.and (cross_log_pow_eventually_le_scale A))
  refine ⟨max 2 (max xT xS), fun {B sigma kappa c0 a} hσ hAdm hx j k => ?_⟩
  have hx2 : 2 ≤ a.scale := (le_max_left _ _).trans hx
  have hxT : xT ≤ a.scale := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxS : xS ≤ a.scale := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  let x := a.scale
  let D := (2 : ℝ)^j
  let R := (2 : ℝ)^k
  let Y := a.Q1 * D
  have hx1 : 1 ≤ x := by dsimp only [x]; linarith
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  have hl : 0 < Real.log x := Real.log_pos (by dsimp only [x]; linarith)
  have hU : 1 ≤ a.U := hAdm.1
  have hV : 1 ≤ a.V := hAdm.2.1
  have hQ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hY : 0 < Y := by dsimp only [Y, D]; positivity
  have hYl : 0 < Y * (Real.log x)^A := mul_pos hY (pow_pos hl _)
  by_cases hocc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k,
      actualDispersionLambda a d r ≠ 0
  · obtain ⟨hd, hr⟩ := actualBlock_scale_bounds a _ _ j k
      hAdm.2.2.2.1 hAdm.2.2.2.2.1 hocc
    obtain ⟨hQx, hQRx⟩ := medium_e1_factorLengths_le_scale hσ hx1 hAdm
    have hdX : D ≤ x := hd.trans (hS x hxS).1
    have hrX : R ≤ 4 * x := by
      have hf := mul_le_mul_of_nonneg_left hQRx (by norm_num : (0 : ℝ) ≤ 4)
      change R ≤ 4 * a.Q2 * a.Q3 at hr
      linarith only [hr, hf]
    have hQR : ((smoothMajorantCarrier a.Q1).card : ℝ) ≤ 3 * x :=
      (cross_actualQ_card a hQ).trans (by linarith)
    have hUx : a.U ≤ x := le_mul_of_one_le_right (zero_le_one.trans hU) hV
    have hNR : (a.alphaCarrier.card : ℝ) ≤ 2 * x := by
      refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
      exact (factorCarrier_card_le_two_mul hU).trans (by linarith)
    have hDR : (∑ _d ∈ dyadicCarrier j, ((dyadicCarrier k).card : ℝ)^2) ≤ 16 * x^3 := by
      simp only [sum_const, nsmul_eq_mul, cross_dyadic_card]
      change D * R^2 ≤ 16 * x^3
      calc
        _ ≤ x * (4 * x)^2 := by gcongr
        _ = _ := by ring
    have hΛR : (4 : ℝ) * D * R ≤ 16 * x^2 := by
      calc
        _ ≤ 4 * x * (4*x) := by gcongr
        _ = _ := by ring
    have hlX : Real.log x ^ A ≤ x := (hS x hxS).2
    have hscientific : (1 : ℝ) / x^2 ≤ a.V*a.U^2 / (Y * (Real.log x)^A) := by
      apply (div_le_div_iff₀ (pow_pos hxpos _) hYl).mpr
      have hp : Y * Real.log x ^ A ≤ x*x*x :=
        mul_le_mul (mul_le_mul hQx hdX (by dsimp only [D]; positivity) hxpos.le)
          hlX (pow_nonneg hl.le _) (by positivity)
      have hVU : x ≤ a.V * a.U^2 := by
        change a.U * a.V ≤ a.V * a.U^2
        nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hU) (zero_le_one.trans hU))
          (zero_le_one.trans hV)]
      calc
        _ = Y * Real.log x ^ A := one_mul _
        _ ≤ x*x*x := hp
        _ = x * x^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hVU (sq_nonneg x)
    refine (hT hAdm hxT j k).trans ?_
    change ((4*D*R)^2 * (8*x ^ (-(12 : ℝ))) *
      ((smoothMajorantCarrier a.Q1).card : ℝ) * (a.alphaCarrier.card : ℝ)^2) *
        (∑ _d ∈ dyadicCarrier j, ((dyadicCarrier k).card : ℝ)^2) ≤ _
    calc
      _ ≤ ((16*x^2)^2 * (8*x ^ (-(12 : ℝ))) * (3*x) * (2*x)^2) * (16*x^3) := by
        gcongr
      _ = 393216 * (1 / x^2) := by
        rw [Real.rpow_neg hxpos.le, Real.rpow_ofNat]
        field_simp [hxpos.ne']
        norm_num
      _ ≤ _ := by
        simpa only [Y, mul_div_assoc, mul_assoc] using
          mul_le_mul_of_nonneg_left hscientific (by norm_num : (0 : ℝ) ≤ 393216)
  · have hr0 (d : ℕ) (hd : d ∈ dyadicCarrier j) (r : ℕ) (hr : r ∈ dyadicCarrier k) :
        actualDispersionLambda a d r = 0 := by
      by_contra hr'
      exact hocc ⟨d, hd, r, hr, hr'⟩
    have hfull :
        (∑ d ∈ dyadicCarrier j, E1Finite.sameCutoffFullS2FixedD
          (smoothMajorantCarrier a.Q1) (dyadicCarrier k) a.alphaCarrier d a.residue a.V
          (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha) = 0 := by
      unfold E1Finite.sameCutoffFullS2FixedD
      refine sum_eq_zero fun d hd => sum_eq_zero fun q _ => sum_eq_zero fun n _ =>
        sum_eq_zero fun s _ => sum_eq_zero fun n' _ => sum_eq_zero fun r hr => ?_
      simp [E1Finite.sameCutoffFullS2Fibre, hr0 d hd r hr]
    have hfinite : actualDyadicRetainedCrossE1 a j k = 0 := by
      unfold actualDyadicRetainedCrossE1
      apply div_eq_zero_iff.mpr
      left
      unfold E1Finite.retainedS2FixedD
      refine sum_eq_zero fun d hd => sum_eq_zero fun q _ => sum_eq_zero fun n _ =>
        sum_eq_zero fun s _ => sum_eq_zero fun n' _ => sum_eq_zero fun r hr => ?_
      simp [E1Finite.retainedS2Fibre, hr0 d hd r hr]
    rw [hfull, hfinite, mul_zero, sub_zero, norm_zero]
    exact div_nonneg (by positivity) hYl.le

/-- The complete Gevrey `ana:cross` estimate on the original block.
The same finite signed E1 occurs in the estimate and in the Poisson
window. The two constants have separate logarithmic and subpower roles. -/
theorem actualCross_fixedCutoff_log_saving (B A : ℕ) (sigma kappa c0 : ℝ)
    (hsigma : 0 < sigma) (hc0 : 0 < c0) :
    ∃ C_A : ℝ, 0 < C_A ∧ ∀ epsilon : ℝ, 0 < epsilon →
      ∃ C_epsilon : ℝ, 0 < C_epsilon ∧ ∃ x0 : ℝ, 1 < x0 ∧
        ∀ (a : MediumAtom), MediumAdmissible B sigma kappa c0 a → x0 ≤ a.scale →
        ∀ j k : ℕ,
          ‖actualDyadicDispersionS2 a j k GevreyCutoff.cutoff -
            ((a.V * ∫ t : ℝ, GevreyCutoff.cutoff t : ℝ) : ℂ) *
              mainBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
                (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a)
                (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) -
            (a.V : ℂ) * actualDyadicRetainedCrossE1 a j k‖ ≤
            C_A * a.V * a.U^2 / (a.Q1 * (2 : ℝ)^j * (Real.log a.scale)^A) +
              C_epsilon * (2 : ℝ)^k * a.U * a.scale^epsilon := by
  obtain ⟨C_R, hCR, xR, _, hR⟩ := actualCrossRejected_fixedCutoff_log_saving sigma kappa hsigma A
  obtain ⟨xT, hT⟩ := actualCross_tail_absorbed A
  obtain ⟨xZ, hZ⟩ := eventually_atTop.mp (eventually_roughCutoff_ceil_sub_one_ge_log_pow (52 + A))
  let I : ℝ := ∫ t : ℝ, GevreyCutoff.cutoff t
  let C_Z : ℝ := |I| * (320 * (3 + Real.log 8)^52)
  have hlog8 : 0 ≤ Real.log (8 : ℝ) := Real.log_nonneg (by norm_num)
  have hCZ : 0 ≤ C_Z := by dsimp only [C_Z]; positivity
  refine ⟨C_R + C_Z + 393216, by positivity, fun epsilon hepsilon => ?_⟩
  obtain ⟨C_E, hCE, xE, _, hE⟩ := actualCrossExactRestoration_fixedCutoff_subpower B kappa hepsilon
  let threshold := max (max xR xE) (max 2 (max xZ xT))
  have hthreshold : (1 : ℝ) < threshold :=
    (by norm_num : (1 : ℝ) < 2).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨C_E, hCE, threshold, hthreshold, fun a hAdm hx j k => ?_⟩
  change max (max xR xE) (max 2 (max xZ xT)) ≤ a.scale at hx
  obtain ⟨hRE, hRest⟩ := max_le_iff.mp hx
  obtain ⟨hxR, hxE⟩ := max_le_iff.mp hRE
  obtain ⟨hx2, hZT⟩ := max_le_iff.mp hRest
  obtain ⟨hxZ, hxT⟩ := max_le_iff.mp hZT
  let x := a.scale
  let L := Real.log x
  let z := x ^ (1 / (Real.log (Real.log x)) ^ 3)
  let Y := a.Q1 * (2 : ℝ)^j
  let R := (2 : ℝ)^k
  let P := a.V * a.U^2 / (Y * L^A)
  let w (q : ℕ) := GevreyCutoff.cutoff ((q : ℝ) / a.Q1)
  let M : ℂ := ((a.V * I : ℝ) : ℂ) *
    mainBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
      (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a) w
  let Z := ∑ d ∈ dyadicCarrier j, E1Finite.physicalSameCutoffS2ZeroFixedD
    (smoothMajorantCarrier a.Q1) (dyadicCarrier k) a.alphaCarrier d a.residue a.V
    w (actualDispersionLambda a d) a.alpha
  let N := ∑ d ∈ dyadicCarrier j, E1Finite.sameCutoffFullS2FixedD
    (smoothMajorantCarrier a.Q1) (dyadicCarrier k) a.alphaCarrier d a.residue a.V
    w (actualDispersionLambda a d) a.alpha
  let VE := (a.V : ℂ) * actualDyadicRetainedCrossE1 a j k
  let E := actualCrossExactRestoration a j k GevreyCutoff.cutoff
  let Rj := actualCrossRejected a j k GevreyCutoff.cutoff
  have hV : 0 ≤ a.V := zero_le_one.trans hAdm.2.1
  have hQ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hx0 : 0 < x := by dsimp only [x]; linarith
  have hL : 0 < L := Real.log_pos (by dsimp only [x]; linarith)
  have hz : 0 < z := Real.rpow_pos_of_pos hx0 _
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hZscale : L^(52+A) ≤ z :=
    (hZ x hxZ).trans (by linarith [Nat.ceil_lt_add_one hz.le])
  have hrat : L^52 / z ≤ 1 / L^A := by
    apply (div_le_div_iff₀ hz (pow_pos hL _)).mpr
    rw [one_mul, ← pow_add]
    exact hZscale
  have hGram : ‖Z-M‖ ≤ C_Z * P := by
    have h0 := actualCrossZero_sub_main_norm_le hsigma.le hAdm j k
    change ‖Z-M‖ ≤ (|a.V*I|/z) * ((320 * (3 + Real.log 8)^52) * a.U^2 * L^52 / Y) at h0
    rw [abs_mul, abs_of_nonneg hV] at h0
    refine h0.trans ?_
    calc
      _ = (C_Z * a.V * a.U^2 / Y) * (L^52 / z) := by dsimp only [C_Z]; ring
      _ ≤ (C_Z * a.V * a.U^2 / Y) * (1 / L^A) :=
        mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = C_Z * P := by dsimp only [P]; ring
  have hTail : ‖N-VE‖ ≤ (393216 : ℝ) * P := by
    convert hT hsigma.le hAdm hxT j k using 1
    dsimp only [P, Y, L, x]
    ring
  have hRej : ‖Rj‖ ≤ C_R * P := by
    convert hR B c0 a hAdm hxR j k using 1
    dsimp only [P, Y, L, x]
    ring
  have hEx : ‖E‖ ≤ C_E * R * a.U * x^epsilon := by
    convert hE sigma c0 a hsigma.le hc0 hAdm hxE j k using 1
    dsimp only [R, x]
    ring
  have hsplit : actualDyadicDispersionS2 a j k GevreyCutoff.cutoff = Z+N-Rj-E := by
    have hf := actualDyadicCrossSum_restored_sub_zero_eq_full hAdm j k
    change actualDyadicCrossSum a j k GevreyCutoff.cutoff (fun ell r _ n m =>
      n.Coprime (ell*r) ∧ crossCongruent a ell r n m) - Z = N at hf
    have hrest := sub_eq_iff_eq_add.mp hf
    rw [actualDyadicDispersionS2_eq_restored_sub_rejected_sub_exact hAdm, hrest, add_comm N Z]
    rfl
  change ‖actualDyadicDispersionS2 a j k GevreyCutoff.cutoff - M - VE‖ ≤ _
  calc
    _ = ‖(Z-M)+(N-VE)-Rj-E‖ := by rw [hsplit]; congr 1; ring
    _ ≤ ‖(Z-M)+(N-VE)-Rj‖ + ‖E‖ := norm_sub_le _ _
    _ ≤ (‖(Z-M)+(N-VE)‖ + ‖Rj‖) + ‖E‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ((‖Z-M‖ + ‖N-VE‖) + ‖Rj‖) + ‖E‖ :=
      add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ ((C_Z * P + 393216 * P) + C_R * P) + C_E * R * a.U * x^epsilon :=
      add_le_add (add_le_add (add_le_add hGram hTail) hRej) hEx
    _ = _ := by dsimp only [P, Y, L, R, x]; ring

/-- The same locked estimate for every real logarithmic accuracy. -/
theorem actualCross_fixedCutoff_real_log_saving (B : ℕ) (A sigma kappa c0 : ℝ)
    (hsigma : 0 < sigma) (hc0 : 0 < c0) :
    ∃ C_A : ℝ, 0 < C_A ∧ ∀ epsilon : ℝ, 0 < epsilon →
      ∃ C_epsilon : ℝ, 0 < C_epsilon ∧ ∃ x0 : ℝ, 1 < x0 ∧
        ∀ (a : MediumAtom), MediumAdmissible B sigma kappa c0 a → x0 ≤ a.scale →
        ∀ j k : ℕ,
          ‖actualDyadicDispersionS2 a j k GevreyCutoff.cutoff -
            ((a.V * ∫ t : ℝ, GevreyCutoff.cutoff t : ℝ) : ℂ) *
              mainBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
                (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a)
                (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) -
            (a.V : ℂ) * actualDyadicRetainedCrossE1 a j k‖ ≤
            C_A * a.V * a.U^2 / (a.Q1 * (2 : ℝ)^j * (Real.log a.scale)^A) +
              C_epsilon * (2 : ℝ)^k * a.U * a.scale^epsilon := by
  obtain ⟨C, hC, h⟩ := actualCross_fixedCutoff_log_saving B ⌈A⌉₊ sigma kappa c0 hsigma hc0
  refine ⟨C, hC, fun epsilon hepsilon => ?_⟩
  obtain ⟨Ce, hCe, x0, hx0, hh⟩ := h epsilon hepsilon
  refine ⟨Ce, hCe, x0, hx0, fun a hAdm hx j k => (hh a hAdm hx j k).trans ?_⟩
  have hU : 1 ≤ a.U := hAdm.1
  have hV : 1 ≤ a.V := hAdm.2.1
  have hQ : 1 ≤ a.Q1 := hAdm.2.2.1
  have hscale : Real.exp (Real.exp 1) < a.scale := hAdm.2.2.2.2.2.1
  have hlog : Real.exp 1 < Real.log a.scale := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hscale
  have hL : 1 ≤ Real.log a.scale := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hlog.le
  have hpow : (Real.log a.scale)^A ≤ (Real.log a.scale)^⌈A⌉₊ := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil A)
  refine add_le_add ?_ le_rfl
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr

end
end ImbalancedChen.Part3.M001
