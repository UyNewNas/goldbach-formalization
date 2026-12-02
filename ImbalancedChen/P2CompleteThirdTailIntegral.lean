/-
SOURCE ONLY / UNCOMPILED.

This module does not redo the sharp full-cutoff certificate already supplied by
Part4ActualThirdTailBound. It adds the missing strict-domain and shrinking-cutoff
interface for that same actual ideal cap. The quantitative shrinking envelope is
obtained from the actual D(10) pointwise estimate and the existing improper
log-square integral, with a square enlargement for the xy ordering triangle.
No bound for the final integral is a hypothesis.

The imported Part4ActualThirdTailBound and SymmetricTriangleIntegral remain
source candidates: this file has not been compiled or kernel checked either.
No original constant, domain normalization, or global reserve is changed.
-/
import ImbalancedChen.Part4ActualThirdTailBound

set_option Elab.async false

namespace ImbalancedChen.P2CompleteThirdTailIntegral

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

/-- The literal all-strict ordered tail. Every radial variable may approach
zero; there is no positive lower truncation hidden in this definition. -/
def strictTailMass (h : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioo 0 h, ∫⁻ x in Ioo z thirdPrefixRho, ∫⁻ y in Ioo z x,
    ENNReal.ofReal (if x + y + 3 * z < thirdPrefixTheta then
      thirdPrefixCorrectionKernel thirdPrefixTheta
        (actualExtendedThirdIdealCap x y z) x y z else 0)

/-- All three closed upper faces have zero Lebesgue mass. This equality
requires no integrability or measurability premise on the kernel itself. -/
theorem strictTailMass_eq_actual (h : ℝ) :
    strictTailMass h = actualExtendedThirdIdealTailMass 0 h := by
  unfold strictTailMass actualExtendedThirdIdealTailMass thirdPrefixTailMass
  simp only [mul_zero, sub_zero, restrict_Ioo_eq_restrict_Ioc,
    actualExtendedThirdIdealCap]

/-- Nonnegative masses are monotone in the actual cutoff, with no positivity
restriction on either cutoff and no Bochner-integrability prerequisite. -/
theorem actualTailMass_mono {a b : ℝ} (hab : a ≤ b) :
    actualExtendedThirdIdealTailMass 0 a ≤ actualExtendedThirdIdealTailMass 0 b := by
  unfold actualExtendedThirdIdealTailMass thirdPrefixTailMass
  exact lintegral_mono_set (fun z hz => ⟨hz.1, hz.2.trans hab⟩)

theorem strictTailMass_mono {a b : ℝ} (hab : a ≤ b) :
    strictTailMass a ≤ strictTailMass b := by
  rw [strictTailMass_eq_actual, strictTailMass_eq_actual]
  exact actualTailMass_mono hab

theorem strictTailMass_eq_zero_of_nonpos {h : ℝ} (hh : h ≤ 0) :
    strictTailMass h = 0 := by
  simp [strictTailMass, Ioo_eq_empty_of_le hh]

/-- A fixed D(10) coefficient, valid simultaneously for every smaller
cutoff. It is independent of any final integral enclosure. -/
def d10EnvelopeCoefficient : ℝ :=
  400 * OriginalThirdTailActualIdealSourceOnly.d10 /
    (thirdPrefixRho - 1 / 100) ^ 2

theorem d10EnvelopeCoefficient_nonneg : 0 ≤ d10EnvelopeCoefficient := by
  norm_num [d10EnvelopeCoefficient, OriginalThirdTailActualIdealSourceOnly.d10,
    thirdPrefixRho]

/-- Quantitative modulus for deleting the strict small-z tail. The coefficient
uses the square enlargement, so it is not advertised as the sharp Tnew bound. -/
def cutoffEnvelope (h : ℝ) : ℝ :=
  d10EnvelopeCoefficient * thirdTailLogPrimitive thirdPrefixRho h

/-- Direct integration of the actual D(10) majorant on every smaller tail.
The only inequality supplier is the already-derived pointwise profile decay;
no hypothesis asserting the value of this improper integral appears. -/
theorem actualTailMass_le_cutoffEnvelope {h : ℝ}
    (hh : 0 < h) (hsmall : h ≤ 1 / 100) :
    actualExtendedThirdIdealTailMass 0 h ≤ ENNReal.ofReal (cutoffEnvelope h) := by
  have hrho : 0 < thirdPrefixRho := by norm_num [thirdPrefixRho]
  have hhrho : h ≤ thirdPrefixRho :=
    hsmall.trans (by norm_num [thirdPrefixRho])
  have hc := d10EnvelopeCoefficient_nonneg
  rw [actualExtendedThirdIdealTailMass, mul_zero, sub_zero]
  change thirdPrefixTailMass thirdPrefixTheta actualExtendedThirdIdealCap
    thirdPrefixRho h ≤ ENNReal.ofReal (cutoffEnvelope h)
  calc
    _ ≤ ∫⁻ z in Ioc 0 h, ∫⁻ x in Ioc z thirdPrefixRho, ∫⁻ y in Ioc z x,
        ENNReal.ofReal (d10EnvelopeCoefficient * (1 / x) * (1 / y)) := by
      unfold thirdPrefixTailMass
      apply setLIntegral_mono' measurableSet_Ioc
      intro z hz
      apply setLIntegral_mono' measurableSet_Ioc
      intro x hx
      apply setLIntegral_mono' measurableSet_Ioc
      intro y hy
      apply ENNReal.ofReal_le_ofReal
      split_ifs with hgate
      · simpa only [d10EnvelopeCoefficient] using
          (OriginalThirdTailActualIdealSourceOnly.ideal_kernel_bound
            hz.1 (hz.2.trans hsmall) hy.1.le hy.2 hx.2).2
      · exact mul_nonneg
          (mul_nonneg hc (one_div_nonneg.mpr (hz.1.trans hx.1).le))
          (one_div_nonneg.mpr (hz.1.trans hy.1).le)
    _ ≤ ∫⁻ z in Ioc 0 h, ∫⁻ x in Ioc z thirdPrefixRho,
        ∫⁻ y in Ioc z thirdPrefixRho,
          ENNReal.ofReal (d10EnvelopeCoefficient * (1 / x) * (1 / y)) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro z hz
      apply setLIntegral_mono' measurableSet_Ioc
      intro x hx
      exact lintegral_mono_set (fun y hy => ⟨hy.1, hy.2.trans hx.2⟩)
    _ = ENNReal.ofReal (cutoffEnvelope h) :=
      thirdTail_lintegral_majorant hc hrho hh hhrho

theorem strictTailMass_le_cutoffEnvelope {h : ℝ}
    (hh : 0 < h) (hsmall : h ≤ 1 / 100) :
    strictTailMass h ≤ ENNReal.ofReal (cutoffEnvelope h) := by
  rw [strictTailMass_eq_actual]
  exact actualTailMass_le_cutoffEnvelope hh hsmall

theorem strictTailMass_ne_top {h : ℝ}
    (hh : 0 < h) (hsmall : h ≤ 1 / 100) : strictTailMass h ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (strictTailMass_le_cutoffEnvelope hh hsmall)

/-- The sharp previously-written certificate propagates to every smaller
strict tail by a genuine measure-domain inclusion. -/
theorem strictTailMass_le_Tnew {h : ℝ} (hsmall : h ≤ 1 / 100) :
    strictTailMass h ≤ ENNReal.ofReal OriginalThirdTailActualIdealSourceOnly.Tnew := by
  rw [strictTailMass_eq_actual]
  exact (actualTailMass_mono hsmall).trans
    OriginalThirdTailActualIdealSourceOnly.ideal_tailMass_le_Tnew

/-- The new quantitative majorant really vanishes at the improper endpoint. -/
theorem cutoffEnvelope_tendsto_zero :
    Tendsto cutoffEnvelope (𝓝[>] 0) (𝓝 0) := by
  change Tendsto (fun h => d10EnvelopeCoefficient * thirdTailLogPrimitive thirdPrefixRho h) (𝓝[>] 0) (𝓝 0)
  simpa only [mul_zero] using
    (tendsto_thirdTailLogPrimitive_zero
      (by norm_num [thirdPrefixRho] : 0 < thirdPrefixRho)).const_mul
        d10EnvelopeCoefficient

/-- Vanishing is proved at the nonnegative-mass level before toReal is used. -/
theorem strictTailMass_tendsto_zero :
    Tendsto strictTailMass (𝓝[>] 0) (𝓝 (0 : ℝ≥0∞)) := by
  have hupper : Tendsto (fun h => ENNReal.ofReal (cutoffEnvelope h))
      (𝓝[>] 0) (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal cutoffEnvelope_tendsto_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper (Eventually.of_forall fun _ => bot_le) ?_
  have hsmall : Iio ((1 : ℝ) / 100) ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hsmall] with h hh hs
  exact strictTailMass_le_cutoffEnvelope hh hs.le

/-- The existing closed manuscript functional receives the same new cutoff
modulus, including its old own-cube boundary and actual ideal cap. -/
theorem manuscriptIntegral_le_cutoffEnvelope {h : ℝ}
    (hh : 0 < h) (hsmall : h ≤ 1 / 100) :
    (∫ t in actualExtendedThirdManuscriptTailRegion 0 h,
      actualExtendedThirdOrderedKernel 0 (t 0) (t 1) (t 2)) ≤ cutoffEnvelope h := by
  have hs : h ≤ thirdPrefixTailMargin / 4 :=
    hsmall.trans (by norm_num [thirdPrefixTailMargin])
  rw [integral_actualExtendedThirdManuscriptKernel_eq_core (by norm_num) hs]
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (actualTailMass_le_cutoffEnvelope hh hsmall)
  have hp : 0 ≤ thirdTailLogPrimitive thirdPrefixRho h := by
    have hlog : 0 ≤ Real.log (thirdPrefixRho / h) :=
      Real.log_nonneg ((le_div_iff₀ hh).2
        (by simpa only [one_mul] using hsmall.trans (by norm_num [thirdPrefixRho] : (1 : ℝ) / 100 ≤ thirdPrefixRho)))
    unfold thirdTailLogPrimitive
    positivity
  have hnonneg : 0 ≤ cutoffEnvelope h :=
    mul_nonneg d10EnvelopeCoefficient_nonneg hp
  simpa only [ENNReal.toReal_ofReal hnonneg] using hb

/-- At the initial/series join, the actual lower boundary is zero, so Q
has the same value A/2 from both sides. This removes the possible kink
in the imported DDE at s=3 without assuming differentiability. -/
private theorem sourceQ_continuousAt_two :
    ContinuousAt suzukiProposition118SourceQ (2 : ℝ) := by
  have hzero := suzukiLowerBoundaryLimit_eq_zero_of_sourceContract
    jr1965Section13HatSourceContract
  have htwo := suzukiProposition118SourceQ_at_two jr1965Section13HatSourceContract
  rw [hzero, sub_zero] at htwo
  have hleft : ContinuousWithinAt suzukiProposition118SourceQ (Icc (3/2 : ℝ) 2) 2 := by
    have h : ContinuousAt (fun x : ℝ => suzukiLowerSieveAmplitude / x) 2 :=
      continuousAt_const.div continuousAt_id (by norm_num)
    apply h.continuousWithinAt.congr _ htwo
    intro x hx
    rcases lt_or_eq_of_le hx.2 with hl | rfl
    · rw [suzukiProposition118SourceQ, if_pos hl]
    · exact htwo
  have hw := continuousOn_weighted_suzukiProposition118SourceQ
    jr1965Section13HatSourceContract (M := (3 : ℝ)) (by norm_num)
  have hdiv := (hw 2 (by norm_num : (2 : ℝ) ∈ Icc 2 3)).div
    continuousWithinAt_id (by norm_num : (2 : ℝ) ≠ 0)
  have hright : ContinuousWithinAt suzukiProposition118SourceQ (Icc (2 : ℝ) 3) 2 := by
    apply hdiv.congr
    · intro x hx
      change suzukiProposition118SourceQ x = x * suzukiProposition118SourceQ x / x
      field_simp [show x ≠ 0 by linarith [hx.1]]
    · change suzukiProposition118SourceQ 2 = 2 * suzukiProposition118SourceQ 2 / 2
      ring
  apply (hleft.union hright).continuousAt
  apply Filter.mem_of_superset (Ioo_mem_nhds (by norm_num : (3/2 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < 3))
  intro x hx
  by_cases h : x ≤ 2
  · exact Or.inl ⟨hx.1.le,h⟩
  · exact Or.inr ⟨le_of_not_ge h,hx.2.le⟩

private theorem weighted_sourceQ_deriv_at_three :
    HasDerivAt (fun u => u * suzukiProposition118SourceQ u)
      (-suzukiProposition118SourceQ 2) (3 : ℝ) := by
  let f : ℝ → ℝ := fun u => suzukiProposition118SourceQ (u-1)
  have hcont : ∀ u ∈ Ioi (2 : ℝ), ContinuousAt f u := by
    intro u hu
    have h1 : 1 < u-1 := by change 2 < u at hu; linarith
    have h : ContinuousAt suzukiProposition118SourceQ (u-1) := by
      rcases lt_trichotomy (u-1) 2 with hl | he | hr
      · exact continuousAt_suzukiProposition118SourceQ_of_one_lt_of_lt_two h1 hl
      · rw [he]
        exact sourceQ_continuousAt_two
      · exact continuousAt_suzukiProposition118SourceQ_of_two_lt jr1965Section13HatSourceContract hr
    exact ContinuousAt.comp (f := fun x : ℝ => x - 1) (g := suzukiProposition118SourceQ) h ((hasDerivAt_id u).sub_const 1).continuousAt
  have hint := suzukiProposition118SourceQ_shift_intervalIntegrable
    jr1965Section13HatSourceContract (x := (2 : ℝ)) (y := 3) (by norm_num) (by norm_num)
  have hf := intervalIntegral.integral_hasDerivAt_right hint
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hcont 3 (by norm_num)) (hcont 3 (by norm_num))
  have hg := hf.neg.const_add ((2 : ℝ) * suzukiProposition118SourceQ 2)
  have hh : HasDerivAt (fun s : ℝ => (2 : ℝ) * suzukiProposition118SourceQ 2 -
      ∫ u in (2 : ℝ)..s, f u) (-suzukiProposition118SourceQ 2) 3 := by
    have h3 : f 3 = suzukiProposition118SourceQ 2 := by norm_num [f]
    change HasDerivAt (fun s : ℝ => 2 * suzukiProposition118SourceQ 2 +
      -(∫ u in (2 : ℝ)..s, f u)) (-f 3) 3 at hg
    rw [h3] at hg
    simpa only [sub_eq_add_neg] using hg
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (by norm_num : (2 : ℝ) < 3)] with u hu
  have h := suzukiProposition118SourceQ_weighted_sub jr1965Section13HatSourceContract
    (x := (2 : ℝ)) (y := u) (by norm_num) hu.le
  dsimp [f]
  linarith

/-- The exact normalized DDE of the locked F033, including s=3. -/
theorem normalized_gap_hasDerivAt_F033 {s : ℝ} (hs : 3 ≤ s) :
    HasDerivAt (fun u => actualSieveGap u / (2 * Real.exp Real.eulerMascheroniConstant))
      (-((actualSieveGap s / (2 * Real.exp Real.eulerMascheroniConstant)) +
          (actualSieveGap (s-1) / (2 * Real.exp Real.eulerMascheroniConstant))) / s) s := by
  have hweighted : HasDerivAt (fun u => u * suzukiProposition118SourceQ u)
      (-suzukiProposition118SourceQ (s-1)) s := by
    rcases eq_or_lt_of_le hs with rfl | h
    · simpa only [show (3 : ℝ)-1 = 2 by norm_num] using weighted_sourceQ_deriv_at_three
    · exact hasDerivAt_weighted_suzukiProposition118SourceQ jr1965Section13HatSourceContract
        (by linarith) (by linarith)
  have hs0 : s ≠ 0 := by linarith
  have hA : (2 * Real.exp Real.eulerMascheroniConstant : ℝ) ≠ 0 := by positivity
  have hd := (hweighted.div (hasDerivAt_id s) hs0).div_const (2 * Real.exp Real.eulerMascheroniConstant)
  have hval :
      ((-suzukiProposition118SourceQ (s-1) * s -
        (s * suzukiProposition118SourceQ s) * 1) / s^2) /
        (2 * Real.exp Real.eulerMascheroniConstant) =
      -((actualSieveGap s / (2 * Real.exp Real.eulerMascheroniConstant)) +
        actualSieveGap (s-1) / (2 * Real.exp Real.eulerMascheroniConstant)) / s := by
    rw [actualSieveGap_eq_source (by linarith : 2 ≤ s),
      actualSieveGap_eq_source (by linarith : 2 ≤ s-1)]
    field_simp [hs0,hA]
    ring
  have hd' : HasDerivAt (fun u => (u * suzukiProposition118SourceQ u) / u /
      (2 * Real.exp Real.eulerMascheroniConstant)) _ s := hd
  apply (hd'.congr_deriv hval).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show (2 : ℝ) < s by linarith)] with u hu
  have hu0 : u ≠ 0 := by change 2 < u at hu; linarith
  rw [actualSieveGap_eq_source hu.le]
  field_simp [hu0]

theorem normalized_gap_deriv_le_F033 {s : ℝ} (hs : 3 ≤ s) :
    deriv (fun u => actualSieveGap u / (2 * Real.exp Real.eulerMascheroniConstant)) s ≤
      -2 * (actualSieveGap s / (2 * Real.exp Real.eulerMascheroniConstant)) / s := by
  rw [(normalized_gap_hasDerivAt_F033 hs).deriv]
  have ha : 0 < (2 * Real.exp Real.eulerMascheroniConstant : ℝ) := by positivity
  have h := antitoneOn_actualSieveGap
    (show s-1 ∈ Ici (2 : ℝ) by change 2 ≤ s-1; linarith)
    (show s ∈ Ici (2 : ℝ) by change 2 ≤ s; linarith)
    (by linarith : s-1 ≤ s)
  have hh := div_le_div_of_nonneg_right h ha.le
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem normalized_gap_decay_F033 {s : ℝ} (hs : 10 ≤ s) :
    actualSieveGap s / (2 * Real.exp Real.eulerMascheroniConstant) ≤
      (actualSieveGap 10 / (2 * Real.exp Real.eulerMascheroniConstant)) * (10 / s)^2 :=
  actualSieveGap_normalized_le_quadratic_tail (by norm_num : (3 : ℝ) ≤ 10) hs

/-- Actual D(10), not its rational enclosure, gives the sharp ordered
tail integrand majorant in the frozen numerical appendix. -/
theorem ideal_kernel_bound_exact_D10 {x y z : ℝ}
    (hz : 0 < z) (hzh : z ≤ 1 / 100) (hzy : z ≤ y)
    (hyx : y ≤ x) (hxrho : x ≤ thirdPrefixRho) :
    thirdPrefixCorrectionKernel thirdPrefixTheta
        (actualExtendedThirdIdealCap x y z) x y z ≤
      (400 * (actualSieveGap 10 / (2 * Real.exp Real.eulerMascheroniConstant)) /
        (thirdPrefixRho - 1 / 100)^2) * (1 / x) * (1 / y) := by
  let d : ℝ := actualSieveGap 10 / (2 * Real.exp Real.eulerMascheroniConstant)
  have hd : 0 ≤ d := div_nonneg (actualSieveGap_nonneg (by norm_num)) (by positivity)
  have hx : 0 < x := hz.trans_le (hzy.trans hyx)
  have hy : 0 < y := hz.trans_le hzy
  have hg := OriginalThirdIdealRhoMarginSourceOnly.literal_ideal_original_tail_geometry
    hz hzh hyx hxrho
  let R := actualExtendedThirdIdealCap x y z - x - y - z
  have hR : thirdPrefixRho - 1 / 100 ≤ R := by
    have hm : thirdPrefixRho ≤ actualExtendedThirdIdealCap x y z - x - y := hg.1
    dsimp [R]
    linarith
  have hlo : 0 < thirdPrefixRho - 1 / 100 := by norm_num [thirdPrefixRho]
  have hRpos : 0 < R := hlo.trans_le hR
  have hs : 10 ≤ R / z := hg.2.2.2.2
  have hst : R / z ≤ (thirdPrefixTheta - x - y - z) / z := by
    apply (div_le_div_iff_of_pos_right hz).mpr
    dsimp [R]
    linarith [hg.2.1]
  have hdiff := thirdTailLowerFactor_difference (by linarith : (2 : ℝ) ≤ R / z) hst
  have hdecay := normalized_gap_decay_F033 hs
  have hden : 0 < x * y * z^2 := by positivity
  unfold thirdPrefixCorrectionKernel
  change 4 * (thirdTailLowerFactor ((thirdPrefixTheta - x - y - z) / z) -
    thirdTailLowerFactor (R / z)) / (x * y * z^2) ≤
      (400 * d / (thirdPrefixRho - 1 / 100)^2) * (1/x) * (1/y)
  calc
    _ ≤ 4 * (d * (10 / (R / z))^2) / (x * y * z^2) :=
      (div_le_div_iff_of_pos_right hden).mpr
        (mul_le_mul_of_nonneg_left (hdiff.2.trans hdecay) (by norm_num))
    _ = 400 * d / (x * y * R^2) := by
      field_simp [hx.ne',hy.ne',hz.ne',hRpos.ne']; ring
    _ ≤ 400 * d / (x * y * (thirdPrefixRho - 1 / 100)^2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
    _ = _ := by field_simp [hx.ne',hy.ne',hlo.ne']

/-- The literal F033 tail bound, with the actual normalized D(10) and the
original ordered x,y triangle (factor 1/2). No positive lower z cutoff. -/
theorem original_manuscript_tail_integral_le_exact_D10 :
    (∫ t in actualExtendedThirdManuscriptTailRegion 0 (1 / 100),
      actualExtendedThirdOrderedKernel 0 (t 0) (t 1) (t 2)) ≤
    (200 * (actualSieveGap 10 / (2 * Real.exp Real.eulerMascheroniConstant)) *
      (1 / 100) / (thirdPrefixRho - 1 / 100)^2) *
      (Real.log (thirdPrefixRho / (1 / 100))^2 +
        2 * Real.log (thirdPrefixRho / (1 / 100)) + 2) := by
  let d : ℝ := actualSieveGap 10 / (2 * Real.exp Real.eulerMascheroniConstant)
  have hd : 0 ≤ d := div_nonneg (actualSieveGap_nonneg (by norm_num)) (by positivity)
  have h := OriginalThirdOrderedTailSourceOnly.originalNumericalTailMass_le_of_pointwise
    thirdPrefixTheta actualExtendedThirdIdealCap d hd
    (fun _ _ _ hz hzh hzy hyx hx => ideal_kernel_bound_exact_D10 hz hzh hzy hyx hx)
  have hcap : actualExtendedThirdIdealCap = actualExtendedThirdBufferedCap 0 := by
    funext x y z
    rfl
  rw [hcap] at h
  have h' : actualExtendedThirdIdealTailMass 0 (1 / 100) ≤
      ENNReal.ofReal ((200 * d * (1 / 100) / (thirdPrefixRho - 1 / 100)^2) *
      (Real.log (thirdPrefixRho / (1 / 100))^2 +
        2 * Real.log (thirdPrefixRho / (1 / 100)) + 2)) := by
    simpa only [actualExtendedThirdIdealTailMass,mul_zero,sub_zero,thirdPrefixRho,
      show ((19 / 96 : ℝ) / (1 / 100)) = 475 / 24 by norm_num,
      show ∀ d : ℝ, 2*d*100 = 200*d from fun d => by ring] using h
  have hnon : 0 ≤ Real.log (thirdPrefixRho / (1 / 100)) :=
    Real.log_nonneg (by norm_num [thirdPrefixRho])
  have hpos : 0 ≤ (200 * d * (1 / 100) / (thirdPrefixRho - 1 / 100)^2) *
      (Real.log (thirdPrefixRho / (1 / 100))^2 +
        2 * Real.log (thirdPrefixRho / (1 / 100)) + 2) := by positivity
  rw [integral_actualExtendedThirdManuscriptKernel_eq_core
    (by norm_num : (0 : ℝ) ≤ 1 / 384)
    (by norm_num [thirdPrefixTailMargin] : (1 / 100 : ℝ) ≤ thirdPrefixTailMargin / 4)]
  simpa only [ENNReal.toReal_ofReal hpos] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h'

/-- The frozen readable F031 third-tail cost, via the original full
D10 and rational-log certificate, not a quadrature premise. -/
theorem original_manuscript_tail_integral_le_readable_cost :
    (∫ t in actualExtendedThirdManuscriptTailRegion 0 (1 / 100),
      actualExtendedThirdOrderedKernel 0 (t 0) (t 1) (t 2)) ≤
      (12313775 : ℝ) / 10^14 := by
  exact OriginalThirdTailActualIdealSourceOnly.original_manuscript_tail_integral_le_Tnew.trans
    (by norm_num)

end
end ImbalancedChen.P2CompleteThirdTailIntegral
