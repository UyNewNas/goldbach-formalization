import ImbalancedChen.ActualThirdPrefixTailIntegralCore
import ImbalancedChen.Part5OriginalUpsilon5FloorKernel
import Mathlib.Analysis.Convex.Deriv

/-!
# Ordinary chord bound for the actual U5 kernel

The ordinary endpoint chord uses the normalized lower sieve factor from
the genuine Suzuki series. Its concavity follows from the source integral
recurrence and the monotonicity of the two parity series. The defect term
uses the divisor of the original U5 residual.
-/

namespace ImbalancedChen.Part5OriginalUpsilon5CausalDictionary

noncomputable section

open Filter Set Topology MeasureTheory
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

private abbrev oddLayer (k : ℕ) := suzukiLayer 1 2 (2 * k + 1)

private abbrev normalization : ℝ := 2 * Real.exp Real.eulerMascheroniConstant

private def normalizedUpper (s : ℝ) : ℝ := suzukiContinuousUpperFactor s / normalization

private theorem odd_domain {s : ℝ} (hs : 1 < s) (k : ℕ) :
    s ∈ suzukiParityDomainOne 2 (2 * k + 1) := by
  norm_num [suzukiParityDomainOne, KappaOneModel.parityDomain]
  exact hs

private theorem odd_layer_antitone (k : ℕ) : AntitoneOn (oddLayer k) (Ioi 1) := by
  intro s hs t ht hst
  exact suzukiLayer_one_antitoneOn_parityDomain (by norm_num) (2 * k + 1)
    (odd_domain hs k) (odd_domain ht k) hst

private theorem normalized_upper_antitone : AntitoneOn normalizedUpper (Ioi 1) := by
  intro s hs t ht hst
  have h := Summable.tsum_le_tsum (fun k => odd_layer_antitone k hs ht hst)
    (summable_suzukiProposition118SourceTPlus_of_sourceContract
      jr1965Section13HatSourceContract ht)
    (summable_suzukiProposition118SourceTPlus_of_sourceContract
      jr1965Section13HatSourceContract hs)
  exact div_le_div_of_nonneg_right (add_le_add_right h 1) (by positivity)

private theorem continuousAt_odd_sum {s : ℝ} (hs : 1 < s) :
    ContinuousAt suzukiProposition118SourceTPlus s := by
  let b := (1 + s) / 2
  have hb : 1 < b := by dsimp [b]; linarith
  have hbs : b < s := by dsimp [b]; linarith
  have hcont (k : ℕ) : ContinuousOn (oddLayer k) (Ici b) :=
    (suzukiLayer_one_continuousOn_parityDomain (by norm_num) (2 * k + 1)).mono
      (fun _ hu => odd_domain (hb.trans_le hu) k)
  have hbound (k : ℕ) (t : ℝ) (ht : t ∈ Ici b) : ‖oddLayer k t‖ ≤ oddLayer k b := by
    rw [Real.norm_eq_abs, abs_of_nonneg (suzukiLayer_one_two_odd_nonneg (hb.trans_le ht) k)]
    exact odd_layer_antitone k hb (hb.trans_le ht) ht
  have hsum : ContinuousOn suzukiProposition118SourceTPlus (Ici b) :=
    continuousOn_tsum hcont
      (summable_suzukiProposition118SourceTPlus_of_sourceContract
        jr1965Section13HatSourceContract hb) hbound
  exact hsum.continuousAt (Ici_mem_nhds hbs)

private theorem weighted_lower_sub {x y : ℝ} (hx : 2 < x) (hxy : x ≤ y) :
    y * thirdTailLowerFactor y - x * thirdTailLowerFactor x =
      ∫ t in x..y, normalizedUpper (t - 1) := by
  have hdde := suzukiProposition118SourceTMinus_weighted_sub
    jr1965Section13HatSourceContract hx.le hxy
  have hcont : ContinuousOn (fun t => suzukiProposition118SourceTPlus (t - 1)) (uIcc x y) := by
    rw [uIcc_of_le hxy]
    intro t ht
    exact ((continuousAt_odd_sum (by linarith [ht.1] : 1 < t - 1)).comp
      (f := fun t : ℝ => t - 1) (x := t)
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt
  simp only [normalizedUpper, suzukiContinuousUpperFactor, intervalIntegral.integral_div,
    thirdTailLowerFactor, suzukiContinuousLowerFactor, suzukiContinuousLowerTail]
  rw [intervalIntegral.integral_add continuousOn_const.intervalIntegrable hcont.intervalIntegrable,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one, ← mul_div_assoc, ← sub_div]
  apply congrArg (fun z : ℝ => z / normalization)
  linarith only [hdde]

private theorem weighted_lower_hasDerivAt {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * thirdTailLowerFactor t) (normalizedUpper (s - 1)) s := by
  let b := (2 + s) / 2
  let g : ℝ → ℝ := fun t => normalizedUpper (t - 1)
  have hb : 2 < b := by dsimp [b]; linarith
  have hbs : b < s := by dsimp [b]; linarith
  have hcont (t : ℝ) (ht : 2 < t) : ContinuousAt g t := by
    have hc := (continuousAt_odd_sum (by linarith : 1 < t - 1)).const_add (1 : ℝ)
    exact (hc.div_const normalization).comp
      (f := fun t : ℝ => t - 1) (x := t) (continuousAt_id.sub continuousAt_const)
  have hInt : IntervalIntegrable g volume b s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hbs.le]
    exact fun t ht => (hcont t (hb.trans_le ht.1)).continuousWithinAt
  have hmeas : StronglyMeasurableAtFilter g (𝓝 s) volume := by
    apply ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (s := Ioi (2 : ℝ)) _ s hs
    intro t ht
    exact hcont t ht
  have hd := intervalIntegral.integral_hasDerivAt_right hInt hmeas (hcont s hs)
  apply (hd.const_add (b * thirdTailLowerFactor b)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hbs] with t ht
  linarith only [weighted_lower_sub hb ht.le]

private def lowerSlope (s : ℝ) : ℝ := (normalizedUpper (s - 1) - thirdTailLowerFactor s) / s

private theorem lower_hasDerivAt {s : ℝ} (hs : 2 < s) :
    HasDerivAt thirdTailLowerFactor (lowerSlope s) s := by
  have hs0 : s ≠ 0 := by linarith
  have hd := (weighted_lower_hasDerivAt hs).fun_div (hasDerivAt_id s) hs0
  have hderiv : HasDerivAt (fun t => t * thirdTailLowerFactor t / t) (lowerSlope s) s := by
    apply hd.congr_deriv
    dsimp [lowerSlope]
    field_simp [hs0]
  apply hderiv.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  have ht0 : t ≠ 0 := by change 2 < t at ht; linarith
  simp [ht0]

private theorem normalized_lower_monotone : MonotoneOn thirdTailLowerFactor (Ici 2) := by
  intro s hs t ht hst
  exact div_le_div_of_nonneg_right (thirdTail_lowerFactor_monotone hs ht hst) (by positivity)

/-- The actual normalized lower sieve factor is concave on its closed
source domain, including the transition of the Suzuki formula at four. -/
theorem concaveOn_normalized_lower_sieve_factor : ConcaveOn ℝ (Ici 2) thirdTailLowerFactor := by
  have hcont : ContinuousOn thirdTailLowerFactor (Ici 2) := continuousOn_actualLowerFactor.div_const _
  have hdiff : DifferentiableOn ℝ thirdTailLowerFactor (interior (Ici 2)) := by
    rw [interior_Ici]
    exact fun s hs => (lower_hasDerivAt hs).differentiableAt.differentiableWithinAt
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 2) hcont hdiff ?_
  rw [interior_Ici]
  intro s hs t ht hst
  rw [(lower_hasDerivAt hs).deriv, (lower_hasDerivAt ht).deriv]
  change 2 < s at hs
  change 2 < t at ht
  have hnum : 0 ≤ normalizedUpper (s - 1) - thirdTailLowerFactor s := by
    apply sub_nonneg.mpr
    have hgap : suzukiContinuousLowerFactor s ≤ suzukiContinuousUpperFactor s :=
      sub_nonneg.mp (actualSieveGap_nonneg hs.le)
    exact (div_le_div_of_nonneg_right hgap (by positivity : 0 ≤ normalization)).trans
      (normalized_upper_antitone (by change 1 < s - 1; linarith)
        (by change 1 < s; linarith) (by linarith))
  have hup := normalized_upper_antitone (show s - 1 ∈ Ioi (1 : ℝ) by change 1 < s - 1; linarith)
    (show t - 1 ∈ Ioi (1 : ℝ) by change 1 < t - 1; linarith) (sub_le_sub_right hst 1)
  have hlo := normalized_lower_monotone hs.le ht.le hst
  exact div_le_div₀ hnum (sub_le_sub hup hlo) (by linarith) hst

/-- Lower estimates at both queries give the stated affine chord on the
whole interval. Both estimates refer to the same normalized factor. -/
theorem normalized_lower_sieve_chord {lo hi s fLo fHi : ℝ}
    (hlo : 2 ≤ lo) (hhi : lo < hi) (hs : s ∈ Icc lo hi)
    (hfl : fLo ≤ thirdTailLowerFactor lo) (hfh : fHi ≤ thirdTailLowerFactor hi) :
    fLo + (s - lo) / (hi - lo) * (fHi - fLo) ≤ thirdTailLowerFactor s := by
  let w := (s - lo) / (hi - lo)
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hhi.le)
  have hw' : 0 ≤ 1 - w := sub_nonneg.mpr
    ((div_le_one (sub_pos.mpr hhi)).mpr (sub_le_sub_right hs.2 lo))
  have hs' : (1 - w) * lo + w * hi = s := by
    dsimp [w]
    field_simp [sub_ne_zero.mpr hhi.ne']
    ring
  have hc := concaveOn_normalized_lower_sieve_factor.2 hlo (hlo.trans hhi.le) hw' hw
    (show (1 - w) + w = 1 by ring)
  simp only [smul_eq_mul, hs'] at hc
  calc
    _ = (1 - w) * fLo + w * fHi := by dsimp [w]; ring
    _ ≤ (1 - w) * thirdTailLowerFactor lo + w * thirdTailLowerFactor hi :=
      add_le_add (mul_le_mul_of_nonneg_left hfl hw') (mul_le_mul_of_nonneg_left hfh hw)
    _ ≤ _ := hc

/-- Pointwise bound containing the plain lower estimate and the positive
closed-cell correction at the original residual. -/
theorem adopted_kernel_ge_of_lower_sieve {x : Fin 2 → ℝ} (hx : x ∈ triangle) {f v top : ℝ}
    (hf : f ≤ thirdTailLowerFactor (argument x)) (hv : 0 ≤ v)
    (hfloor : v ≤ adoptedH248Floor (argument x)) (hTop : residual x ≤ top) :
    (4 / a) * f + 4 * v / top ≤ canonicalKernel adoptedH248Floor x := by
  have ha : 0 < a := by norm_num [a]
  have hxpos := residual_pos hx
  have hnonneg := hv.trans hfloor
  have hdefect : 4 * v / top ≤ 4 * adoptedH248Floor (argument x) / residual x :=
    div_le_div₀ (mul_nonneg (by norm_num) hnonneg)
      (mul_le_mul_of_nonneg_left hfloor (by norm_num)) hxpos hTop
  have heq : (4 / a) * thirdTailLowerFactor (argument x) =
      (2 * Real.exp (-Real.eulerMascheroniConstant) / a) *
        suzukiContinuousLowerFactor (argument x) := by
    rw [thirdTailLowerFactor, Real.exp_neg]
    field_simp [ha.ne', Real.exp_ne_zero]
    ring
  exact add_le_add ((mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq heq) hdefect

/-- A legal minorant query in an ordinary interval yields the chord
contribution and the separate H248 contribution to the actual U5 kernel. -/
theorem adopted_kernel_ge_of_lower_sieve_chord {x : Fin 2 → ℝ} (hx : x ∈ triangle)
    {lo hi s fLo fHi v top : ℝ} (hlo : 2 ≤ lo) (hhi : lo < hi) (hs : s ∈ Icc lo hi)
    (hle : s ≤ argument x) (hfl : fLo ≤ thirdTailLowerFactor lo) (hfh : fHi ≤ thirdTailLowerFactor hi)
    (hv : 0 ≤ v) (hfloor : v ≤ adoptedH248Floor (argument x)) (hTop : residual x ≤ top) :
    (4 / a) * (fLo + (s - lo) / (hi - lo) * (fHi - fLo)) + 4 * v / top ≤
      canonicalKernel adoptedH248Floor x :=
  adopted_kernel_ge_of_lower_sieve hx ((normalized_lower_sieve_chord hlo hhi hs hfl hfh).trans
    (normalized_lower_monotone (hlo.trans hs.1) (argument_mem hx).1 hle)) hv hfloor hTop

end

end ImbalancedChen.Part5OriginalUpsilon5CausalDictionary
