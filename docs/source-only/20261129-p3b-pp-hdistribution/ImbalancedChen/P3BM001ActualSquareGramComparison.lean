import ImbalancedChen.P3BM001ActualSquareZero
import ImbalancedChen.P3BM001ActualSquareGramCarrier
import ImbalancedChen.P3BM001FiniteZeroFrequency
import ImbalancedChen.Part3E1MediumMargins

/-!
# Quantitative restoration of the actual S3 Gram zero frequency

The exact weighted carrier decomposition transports the full signed
clean-to-full comparison to three dyadic first-modulus sums. Each sum
uses the original alpha and the actual Lambda padded by zero.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter MeasureTheory
open scoped BigOperators Topology

private theorem square_gram_cover_geometry (a : MediumAtom) (j k : ℕ) (x Q : ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hsigma : 0 < sigma)
    (hAdm : MediumAdmissible B sigma kappa c0 a) (hax : a.scale = x) (hx : 2 ≤ x)
    (hQ : 1 ≤ Q) (hQmax : Q ≤ 2 * a.Q1)
    (hOcc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k, actualDispersionLambda a d r ≠ 0)
    (hReserve : (x ^ (1 / Real.log (Real.log x)))^2 ≤ x ^ (sigma / 2 / 2) ∧
      2 ≤ x ^ (sigma / 2 / 2))
    (hRcap : 4 ≤ x ^ (8 * sigma)) :
    a.U ≤ x ∧ Q ≤ x ∧ (2 : ℝ)^j ≤ x ∧ (2 : ℝ)^k ≤ x ∧
      Q * (2 : ℝ)^j ≤ a.U * x ^ (-(sigma / 2)) := by
  have hU : 1 ≤ a.U := hAdm.1
  have hV : 1 ≤ a.V := hAdm.2.1
  have hQ10 : 0 ≤ a.Q1 := zero_le_one.trans hAdm.2.2.1
  have hQ2 : 1 ≤ a.Q2 := hAdm.2.2.2.1
  have hQ3 : 1 ≤ a.Q3 := hAdm.2.2.2.2.1
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hUx : a.U ≤ x := by
    rw [← hax, MediumAtom.scale]
    exact le_mul_of_one_le_right (by positivity) hV
  let z := a.scale ^ (1 / (Real.log (Real.log a.scale))^3)
  let y := a.scale ^ (1 / Real.log (Real.log a.scale))
  obtain ⟨hD, hR⟩ := actualBlock_scale_bounds a z y j k hQ2 hQ3 hOcc
  have hDsmall : (2 : ℝ)^j ≤ x^(sigma / 2 / 2) :=
    hD.trans (by simpa only [y, hax] using hReserve.1)
  have hQLT : a.Q1 ≤ a.U * x^(-sigma) := by
    obtain ⟨_, _, _, _, _, _, _, _, hfirst, _⟩ := hAdm
    simpa only [hax] using hfirst.le
  have hMargin : Q * (2 : ℝ)^j ≤ a.U * x^(-(sigma / 2)) := by
    calc
      _ ≤ (2 * a.Q1) * (2 : ℝ)^j :=
        mul_le_mul_of_nonneg_right hQmax (by positivity)
      _ ≤ (x^(sigma / 2 / 2) * (a.U * x^(-sigma))) * x^(sigma / 2 / 2) :=
        mul_le_mul (mul_le_mul hReserve.2 hQLT hQ10 (by positivity))
          hDsmall (by positivity) (by positivity)
      _ = a.U * (x^(sigma / 2 / 2) * (x^(-sigma) * x^(sigma / 2 / 2))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        congr 2
        ring
  have hQD : Q * (2 : ℝ)^j ≤ x :=
    hMargin.trans ((mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith))).trans hUx)
  have hD1 : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
  have hQx : Q ≤ x := (le_mul_of_one_le_right (by positivity) hD1).trans hQD
  have hDx : (2 : ℝ)^j ≤ x := (le_mul_of_one_le_left (by positivity) hQ).trans hQD
  have hM : a.Q2 * a.Q3 ≤ x^(1 - 8 * sigma) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hsecond, _⟩ := hAdm
    have hsecond' : a.U^2 * a.Q2 * a.Q3^2 ≤ x^(1 - 8 * sigma) := by
      simpa only [hax] using hsecond.le
    calc
      _ = 1 * (a.Q2 * a.Q3) * 1 := by ring
      _ ≤ a.U^2 * (a.Q2 * a.Q3) * a.Q3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (one_le_pow₀ hU) (by positivity))
          hQ3 zero_le_one (by positivity)
      _ = a.U^2 * a.Q2 * a.Q3^2 := by ring
      _ ≤ _ := hsecond'
  have hRx : (2 : ℝ)^k ≤ x := by
    calc
      _ ≤ 4 * a.Q2 * a.Q3 := hR
      _ = 4 * (a.Q2 * a.Q3) := by ring
      _ ≤ 4 * x^(1 - 8 * sigma) := mul_le_mul_of_nonneg_left hM (by norm_num)
      _ ≤ x^(8 * sigma) * x^(1 - 8 * sigma) :=
        mul_le_mul_of_nonneg_right hRcap (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hx0, show 8 * sigma + (1 - 8 * sigma) = 1 by ring, Real.rpow_one]
  exact ⟨hUx, hQx, hDx, hRx, hMargin⟩

/-- The actual signed clean-to-full Gram difference, on the primitive
smooth q carrier and both half-open dyadic carriers. -/
theorem eventually_actualSquareGram_difference_logAccuracy
    (A : ℕ) {B : ℕ} {sigma kappa : ℝ} (hsigma : 0 < sigma) :
    ∀ᶠ x : ℝ in atTop, ∀ (a : MediumAtom) (c0 : ℝ),
      a.scale = x → MediumAdmissible B sigma kappa c0 a →
      ∀ (j k : ℕ) (psi : ℕ → ℝ), (∀ q, |psi q| ≤ 1) →
        ‖block a.alphaCarrier (primitiveSmoothMajorantCarrier a) (dyadicCarrier j) (dyadicCarrier k)
            a.alpha (actualDispersionLambda a) psi
            (cleanMask (Nat.ceil (x ^ (1 / (Real.log (Real.log x))^3)))
              (a.U / (Real.log x)^(A+24))) -
          block a.alphaCarrier (primitiveSmoothMajorantCarrier a) (dyadicCarrier j) (dyadicCarrier k)
            a.alpha (actualDispersionLambda a) psi (fun _ _ _ _ _ => True)‖ ≤
          6 * (9312 * (3 : ℝ)^24 + 160 * (3 : ℝ)^7) * a.U^2 /
            (a.Q1 * (2 : ℝ)^j * (Real.log x)^A) := by
  have hdelta : 0 < sigma / 2 := half_pos hsigma
  have hRcap : ∀ᶠ x : ℝ in atTop, 4 ≤ x^(8 * sigma) :=
    (tendsto_rpow_atTop (by positivity : 0 < 8 * sigma)).eventually_ge_atTop 4
  filter_upwards [eventually_finite_M001_restoration_logAccuracy A hdelta,
    eventually_e1SplitScale_reserve hdelta, hRcap, eventually_ge_atTop (2 : ℝ)]
    with x hOld hReserve hRx hx a c0 hax hAdm j k psi hpsi
  let D : ℝ := (2 : ℝ)^j
  let R : ℝ := (2 : ℝ)^k
  let L := Nat.ceil (x ^ (1 / (Real.log (Real.log x))^3))
  let T := a.U / (Real.log x)^(A+24)
  let C : ℝ := 9312 * (3 : ℝ)^24 + 160 * (3 : ℝ)^7
  let Cbase : ℝ := C * a.U^2 / (a.Q1 * D * (Real.log x)^A)
  let F (keep : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) :=
    block a.alphaCarrier (primitiveSmoothMajorantCarrier a) (dyadicCarrier j) (dyadicCarrier k)
      a.alpha (actualDispersionLambda a) psi keep
  let G (i : Fin 3) (keep : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) :=
    block a.alphaCarrier (factorCarrier (squareGramCoverScale a i)) (factorCarrier D)
      (factorCarrier R) a.alpha (squareGramPaddedLambda a j k) (squareGramCoverWeight a psi i) keep
  have hU : 1 ≤ a.U := hAdm.1
  have hQ1 : 1 ≤ a.Q1 := hAdm.2.2.1
  have hD1 : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hlog : 0 < (Real.log x)^A := pow_pos (Real.log_pos (by linarith)) _
  change ‖F (cleanMask L T) - F (fun _ _ _ _ _ => True)‖ ≤
    6 * C * a.U^2 / (a.Q1 * D * (Real.log x)^A)
  by_cases hOcc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k, actualDispersionLambda a d r ≠ 0
  · have hS : a.alphaCarrier ⊆ factorCarrier a.U := filter_subset _ _
    have ha : ∀ n ∈ a.alphaCarrier, ‖a.alpha n‖ ≤ 1 := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ha, _⟩ := hAdm
      exact ha
    have ⟨h2, h3⟩ : (∀ p ∈ factorCarrier a.Q2, ‖a.gamma2 p‖ ≤ 1) ∧
        (∀ p ∈ factorCarrier a.Q3, ‖a.gamma3 p‖ ≤ 1) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh2, hh3⟩ := hAdm
      exact ⟨fun p hp => (hh2 p hp).1, fun p hp => (hh3 p hp).1⟩
    have hEta (d r : ℕ) : ‖squareGramPaddedLambda a j k d r‖ ≤
        (d.divisors.card : ℝ) * (r.divisors.card : ℝ) :=
      (squareGramPaddedLambda_norm_le a j k d r).trans
        (literalLambda_norm_le a h2 h3 _ _ _ _ d r)
    have hWeight (i : Fin 3) (q : ℕ) : |squareGramCoverWeight a psi i q| ≤ 1 :=
      (squareGramCoverWeight_abs_le a psi i q).trans (hpsi q)
    have hPos (Y : ℝ) (hY : 1 ≤ Y) (n : ℕ) (hn : n ∈ factorCarrier Y) : 0 < n := by
      have h := hY.trans (e1FactorCarrier_bounds (zero_le_one.trans hY) hn).1
      exact_mod_cast (zero_lt_one.trans_le h)
    have hpart (i : Fin 3) :
        ‖G i (cleanMask L T) - G i (fun _ _ _ _ _ => True)‖ ≤ 2 * Cbase := by
      let Qi := squareGramCoverScale a i
      obtain ⟨hQi, hQiMin, hQiMax⟩ := squareGramCoverScale_bounds a hQ1 i
      obtain ⟨hUx, hQix, hDx, hRxx, hMargin⟩ :=
        square_gram_cover_geometry a j k x Qi hsigma hAdm hax hx hQi hQiMax hOcc hReserve hRx
      have hraw : ‖G i (cleanMask L T) -
          (mainBlock a.alphaCarrier (factorCarrier Qi) (factorCarrier D) (factorCarrier R)
            a.alpha (squareGramPaddedLambda a j k) (squareGramCoverWeight a psi i) +
           varianceBlock a.alphaCarrier (factorCarrier Qi) (factorCarrier D) (factorCarrier R)
            a.alpha (squareGramPaddedLambda a j k) (squareGramCoverWeight a psi i))‖ ≤
          C * a.U^2 / (Qi * D * (Real.log x)^A) :=
        hOld a.U Qi D R a.alphaCarrier a.alpha hU hS hQi hD1 hR1 hUx hQix hDx hRxx
          hMargin (squareGramCoverWeight a psi i) (squareGramPaddedLambda a j k)
          ha (fun q _ => hWeight i q) (fun d _ r _ => hEta d r)
      rw [← block_full_eq_main_add_variance a.alphaCarrier (factorCarrier Qi) (factorCarrier D)
        (factorCarrier R) a.alpha (squareGramPaddedLambda a j k) (squareGramCoverWeight a psi i)
        (hPos Qi hQi) (hPos D hD1)] at hraw
      refine hraw.trans ?_
      have hden : 0 < a.Q1 * D * (Real.log x)^A := by positivity
      have hdenle : (a.Q1 * D * (Real.log x)^A) / 2 ≤ Qi * D * (Real.log x)^A := by
        calc
          _ = (a.Q1 / 2) * D * (Real.log x)^A := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQiMin (by positivity)) hlog.le
      calc
        _ ≤ C * a.U^2 / ((a.Q1 * D * (Real.log x)^A) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hdenle
        _ = _ := by
          dsimp only [Cbase]
          rw [div_div_eq_mul_div]
          ring
    have hTransport (keep : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) :
        F keep = ∑ i : Fin 3, G i keep :=
      actualSquareGram_block_eq_cover a j k psi keep hQ1
    rw [hTransport, hTransport, ← sum_sub_distrib]
    calc
      _ ≤ ∑ i : Fin 3, ‖G i (cleanMask L T) - G i (fun _ _ _ _ _ => True)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, 2 * Cbase := sum_le_sum fun i _ => hpart i
      _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, Cbase]
        ring
  · have hzero (d : ℕ) (hd : d ∈ dyadicCarrier j) (r : ℕ) (hr : r ∈ dyadicCarrier k) :
        actualDispersionLambda a d r = 0 := not_not.mp (fun hn => hOcc ⟨d, hd, r, hr, hn⟩)
    have hfzero (keep : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : F keep = 0 := by
      unfold F block
      refine sum_eq_zero fun q _ => sum_eq_zero fun d hd => sum_eq_zero fun r hr => ?_
      simp only [hzero d hd r hr, mul_zero, zero_mul, sum_const_zero]
    rw [hfzero, hfzero, sub_zero, norm_zero]
    positivity

/-- With the same fixed Gevrey cutoff, the actual clean physical zero
frequency equals the full principal mean plus centered variance up to
arbitrary logarithmic accuracy. -/
theorem eventually_actualDyadicSquareZero_fullGram_logAccuracy
    (A : ℕ) {B : ℕ} {sigma kappa : ℝ} (hsigma : 0 < sigma) :
    ∀ᶠ x : ℝ in atTop, ∀ (a : MediumAtom) (c0 : ℝ),
      a.scale = x → MediumAdmissible B sigma kappa c0 a →
      ∀ j k : ℕ,
        let psi := fun q : ℕ => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)
        let h0 : ℝ := ∫ t : ℝ, GevreyCutoff.cutoff t
        ‖actualDyadicSquareCRTRows a j k GevreyCutoff.cutoff
            (a.U / (Real.log x)^(A+24)) (fun L _ => squareCRTZeroMode a.V L) -
          ((a.V * h0 : ℝ) : ℂ) *
            (mainBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
              (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a) psi +
             varianceBlock a.alphaCarrier (primitiveSmoothMajorantCarrier a)
              (dyadicCarrier j) (dyadicCarrier k) a.alpha (actualDispersionLambda a) psi)‖ ≤
          a.V * |h0| * (6 * (9312 * (3 : ℝ)^24 + 160 * (3 : ℝ)^7) * a.U^2 /
            (a.Q1 * (2 : ℝ)^j * (Real.log x)^A)) := by
  filter_upwards [eventually_actualSquareGram_difference_logAccuracy
    (B := B) (kappa := kappa) A hsigma] with x h a c0 hax hAdm j k
  dsimp only
  let psi := fun q : ℕ => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)
  have hWeight (q : ℕ) : |psi q| ≤ 1 := by
    have ht := GevreyCutoff.cutoff_mem_Icc ((q : ℝ) / a.Q1)
    simpa only [psi, abs_of_nonneg ht.1] using ht.2
  have hq (q : ℕ) (hm : q ∈ primitiveSmoothMajorantCarrier a) : 0 < q :=
    smoothMajorantCarrier_pos hAdm.2.2.1 (mem_filter.mp hm).1
  have hd (d : ℕ) (hm : d ∈ dyadicCarrier j) : 0 < d := dyadicCarrier_pos hm
  have hfull := block_full_eq_main_add_variance
    a.alphaCarrier (primitiveSmoothMajorantCarrier a) (dyadicCarrier j) (dyadicCarrier k)
    a.alpha (actualDispersionLambda a) psi hq hd
  have hRaw := h a c0 hax hAdm j k psi hWeight
  rw [actualDyadicSquareZero_eq_cleanGram _ _ _ _ hAdm, ← hfull, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hAdm.2.1] : 0 ≤ a.V), hax]
  exact mul_le_mul_of_nonneg_left hRaw (mul_nonneg (zero_le_one.trans hAdm.2.1) (abs_nonneg _))

end
end ImbalancedChen.Part3.M001
