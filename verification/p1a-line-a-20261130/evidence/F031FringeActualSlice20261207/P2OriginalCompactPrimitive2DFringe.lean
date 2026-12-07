import ImbalancedChen.P2OriginalCompactPrimitive2DCap

/-! The original box fringe charge, with its actual affine proxy on the
enlarged rectangle. Both directed bounds use the very same producer plane.
No global concavity of the zero extension and no off-domain cap assumption. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DFringe
noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DAffineCandidate
open P2OriginalCompactPrimitive2DPaired
open P2OriginalCompactPrimitive2D

def oldCoeff (p : Plane) (x y : ℝ) : ℝ :=
  (p.a:ℝ)+((p.b:ℝ)-1)*x+((p.c:ℝ)-1)*y

def proxyOld (p : Plane) (x y r : ℝ) : ℝ :=
  oldCoeff p x y*r+((C0 p:ℚ):ℝ)

def proxyNew (x y r : ℝ) : ℝ := (thirdPrefixTheta-x-y)*r-1

def proxyGap (p : Plane) (x y r : ℝ) : ℝ :=
  fbar (proxyNew x y r)-fbar (proxyOld p x y r)

def left (R : Rect) : ℚ := R.z1⁻¹
def right (R : Rect) : ℚ := R.z0⁻¹
def newMax (R : Rect) : ℚ := 299/500-R.x0-R.y0

def rawCharge (R : Rect) (p : Plane) : ℤ :=
  max 0 ((integral (newMax R) (-1) (left R) (right R)).2-
    (integral (A0 R p) (C0 p) (left R) (right R)).1)

def fringeCharge (R : Rect) (p : Plane) : ℤ :=
  min (rawCharge R p) (pairedUpper (left R) (right R) (A0 R p) (C0 p) (B0 R p) (D0 p))

private theorem reciprocal_order (R : Rect) (hz : 0<R.z0) (hzz : R.z0≤R.z1) :
    left R≤right R := by
  simpa only [left,right,one_div] using one_div_le_one_div_of_le hz hzz

private theorem reciprocal_mem (R : Rect) (hz : 0<R.z0) (hzz : R.z0≤R.z1)
    {r : ℝ} (hr : r∈Icc (left R:ℝ) (right R:ℝ)) :
    0<r ∧ r⁻¹∈Icc (R.z0:ℝ) (R.z1:ℝ) := by
  have hz0 : (0:ℝ)<(R.z0:ℝ) := by exact_mod_cast hz
  have hz1 : (0:ℝ)<(R.z1:ℝ) := hz0.trans_le (by exact_mod_cast hzz)
  simp only [left,right,Rat.cast_inv,mem_Icc] at hr
  have hp : 0<r := (inv_pos.mpr hz1).trans_le hr.1
  refine ⟨hp, ?_, ?_⟩
  · simpa only [one_div,inv_inv] using one_div_le_one_div_of_le hp hr.2
  · simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hz1) hr.1

private theorem q80_mono : Monotone q80 := by
  intro a b hab
  unfold q80
  exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)

/-- On the WHOLE rectangle the affine proxy is nonnegative and satisfies
the original raw and correlated argument bounds. The actual ordered cap
is not evaluated outside its domain. -/
theorem proxy_arguments (R : Rect) (p : Plane) (w : Witness)
    (hw : check R p w=true) (hz : 0<R.z0) (hzz : R.z0≤R.z1)
    {x y r : ℝ} (hx : x∈Icc (R.x0:ℝ) (R.x1:ℝ))
    (hy : y∈Icc (R.y0:ℝ) (R.y1:ℝ))
    (hr : r∈Icc (left R:ℝ) (right R:ℝ)) :
    (A0 R p:ℝ)*r+(C0 p:ℝ)≤proxyOld p x y r ∧
    proxyOld p x y r≤proxyNew x y r ∧
    proxyNew x y r≤(newMax R:ℝ)*r-1 ∧
    0≤(B0 R p:ℝ)*r+(D0 p:ℝ) ∧
    proxyNew x y r≤proxyOld p x y r+((B0 R p:ℝ)*r+(D0 p:ℝ)) := by
  obtain ⟨hp,hzr⟩ := reciprocal_mem R hz hzz hr
  have hrct : inRect R x y r⁻¹ := ⟨hx,hy,hzr⟩
  have hg := of_decide_eq_true hw
  have hb : (p.b:ℝ)≤1 := by exact_mod_cast hg.1
  have hc : (p.c:ℝ)≤1 := by exact_mod_cast hg.2.1
  have htop : value p x y r⁻¹≤thirdPrefixTheta := (upper_sound R p hrct).trans (by
    unfold thirdPrefixTheta
    have h : (upper R p:ℝ)≤((299/500:ℚ):ℝ) := by exact_mod_cast hg.2.2.1
    norm_num at h
    exact h)
  have hmin := capMin_sound R p hrct
  have hbx := mul_le_mul_of_nonpos_left hx.2 (sub_nonpos.mpr hb)
  have hcy := mul_le_mul_of_nonpos_left hy.2 (sub_nonpos.mpr hc)
  have hol : (A0 R p:ℝ)≤oldCoeff p x y := by
    unfold A0 oldCoeff
    push_cast
    linarith only [hbx,hcy]
  have hnew : thirdPrefixTheta-x-y≤(newMax R:ℝ) := by
    unfold thirdPrefixTheta newMax
    push_cast
    linarith only [hx.1,hy.1]
  have hid : proxyNew x y r-proxyOld p x y r =
      (thirdPrefixTheta-value p x y r⁻¹)*r := by
    unfold proxyNew proxyOld oldCoeff C0 value
    push_cast
    field_simp [hp.ne']
    ring
  have hdelta : (thirdPrefixTheta-((capMin R p:ℝ)+(p.d:ℝ)*r⁻¹))*r =
      (B0 R p:ℝ)*r+(D0 p:ℝ) := by
    unfold thirdPrefixTheta B0 D0
    push_cast
    field_simp [hp.ne']
    ring
  have hgap := mul_nonneg (sub_nonneg.mpr htop) hp.le
  have hd := mul_le_mul_of_nonneg_right (sub_le_sub_left hmin thirdPrefixTheta) hp.le
  rw [hdelta] at hd
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold proxyOld
    simpa only [add_comm] using add_le_add_right (mul_le_mul_of_nonneg_right hol hp.le) (C0 p:ℝ)
  · linarith only [hid,hgap]
  · unfold proxyNew
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right hnew hp.le) _
  · linarith only [hd,hgap]
  · linarith only [hid,hd]

private theorem continuous_proxyOld (p : Plane) (x y : ℝ) :
    Continuous (proxyOld p x y) :=
  (continuous_const.mul continuous_id).add continuous_const

private theorem continuous_proxyNew (x y : ℝ) : Continuous (proxyNew x y) :=
  (continuous_const.mul continuous_id).sub continuous_const

private theorem continuous_proxyGap (p : Plane) (x y : ℝ) :
    Continuous (proxyGap p x y) :=
  (continuous_actualExtendedThirdLowerFactor.comp (continuous_proxyNew x y)).sub
    (continuous_actualExtendedThirdLowerFactor.comp (continuous_proxyOld p x y))

/-- Exact producer fringe minimum, before the outer logarithmic weights. -/
theorem fringe_proxy_sound (R : Rect) (p : Plane) (w : Witness)
    (hw : check R p w=true) (hz : 0<R.z0) (hzz : R.z0≤R.z1)
    {x y : ℝ} (hx : x∈Icc (R.x0:ℝ) (R.x1:ℝ))
    (hy : y∈Icc (R.y0:ℝ) (R.y1:ℝ)) :
    (∫ r in (left R:ℝ)..(right R:ℝ), proxyGap p x y r)≤q80 (fringeCharge R p) := by
  have hlh := reciprocal_order R hz hzz
  have hlhR : (left R:ℝ)≤(right R:ℝ) := by exact_mod_cast hlh
  have hpair := pairedUpper_sound (left R) (right R) (A0 R p) (C0 p) (B0 R p) (D0 p)
    hlh (proxyOld p x y) (proxyNew x y) (continuous_proxyGap p x y).continuousOn
    (fun r hr => let h := proxy_arguments R p w hw hz hzz hx hy hr; ⟨h.1,h.2.2.2.1,h.2.2.2.2⟩)
  let g : ℝ→ℝ := fun r => fbar ((newMax R:ℝ)*r-1)
  let f : ℝ→ℝ := fun r => fbar ((A0 R p:ℝ)*r+(C0 p:ℝ))
  have hg : Continuous g := continuous_actualExtendedThirdLowerFactor.comp
    ((continuous_const.mul continuous_id).sub continuous_const)
  have hf : Continuous f := continuous_actualExtendedThirdLowerFactor.comp
    ((continuous_const.mul continuous_id).add continuous_const)
  have hi := intervalIntegral.integral_mono_on (μ := volume) hlhR
    ((continuous_proxyGap p x y).intervalIntegrable _ _)
    ((hg.sub hf).intervalIntegrable _ _) (fun r hr => by
      have h := proxy_arguments R p w hw hz hzz hx hy hr
      exact sub_le_sub (monotone_actualExtendedThirdLowerFactor h.2.2.1)
        (monotone_actualExtendedThirdLowerFactor h.1))
  change (∫ r in (left R:ℝ)..(right R:ℝ), proxyGap p x y r)≤
    ∫ r in (left R:ℝ)..(right R:ℝ), g r-f r at hi
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)] at hi
  have hgu := (integral_sound (newMax R) (-1) (left R) (right R) hlh).2
  have hfl := (integral_sound (A0 R p) (C0 p) (left R) (right R) hlh).1
  have hgu' : (∫ r in (left R:ℝ)..(right R:ℝ), g r)≤
      q80 (integral (newMax R) (-1) (left R) (right R)).2 := by
    simpa only [g,Rat.cast_neg,Rat.cast_one,sub_eq_add_neg] using hgu
  have hfl' : q80 (integral (A0 R p) (C0 p) (left R) (right R)).1≤
      ∫ r in (left R:ℝ)..(right R:ℝ), f r := hfl
  have hraw : (∫ r in (left R:ℝ)..(right R:ℝ), proxyGap p x y r)≤q80 (rawCharge R p) := by
    calc
      _ ≤ (∫ r in (left R:ℝ)..(right R:ℝ), g r)-
          (∫ r in (left R:ℝ)..(right R:ℝ), f r) := hi
      _ ≤ _ := sub_le_sub hgu' hfl'
      _ = q80 ((integral (newMax R) (-1) (left R) (right R)).2-
          (integral (A0 R p) (C0 p) (left R) (right R)).1) := by
            unfold q80
            push_cast
            ring
      _ ≤ _ := q80_mono (le_max_right _ _)
  unfold fringeCharge
  rcases le_total (rawCharge R p)
    (pairedUpper (left R) (right R) (A0 R p) (C0 p) (B0 R p) (D0 p)) with hh | hh
  · rw [min_eq_left hh]
    exact hraw
  · rw [min_eq_right hh]
    exact hpair

/-- Original ordered z-slice: only integrate the actual cap where z≤y≤x
and the original cube constraint holds. Outside this slice the producer
pays the nonnegative affine proxy, not an extension of the gated cap. -/
def sliceTop (R : Rect) (x y : ℝ) : ℝ :=
  min (R.z1:ℝ) (min y ((thirdPrefixTheta-x-y)/3))

def actualDensity (x y z : ℝ) : ℝ :=
  (fbar ((thirdPrefixTheta-x-y-z)/z) -
    fbar ((actualExtendedThirdBufferedCap 0 x y z-x-y-z)/z))/z^2

def proxyDensity (p : Plane) (x y z : ℝ) : ℝ :=
  proxyGap p x y z⁻¹ / z^2

private theorem proxyDensity_continuousOn (p : Plane) (x y : ℝ) {a b : ℝ}
    (ha : 0<a) : ContinuousOn (proxyDensity p x y) (Icc a b) := by
  have hne : ∀ z ∈ Icc a b, z ≠ 0 := fun z hz => (ha.trans_le hz.1).ne'
  exact ((continuous_proxyGap p x y).comp_continuousOn
    (continuous_id.continuousOn.inv₀ hne)).div
    (continuous_id.pow 2).continuousOn (fun z hz => pow_ne_zero 2 (hne z hz))

private theorem actualDensity_continuousOn (x y : ℝ) {a b : ℝ}
    (ha : 0<a) (hby : b≤y) (hyx : y≤x) :
    ContinuousOn (actualDensity x y) (Icc a b) := by
  have hne : ∀ z ∈ Icc a b, z ≠ 0 := fun z hz => (ha.trans_le hz.1).ne'
  have hc : ContinuousOn (fun z => actualExtendedThirdBufferedCap 0 x y z) (Icc a b) := by
    by_cases hxmu : x≤VariableEnvelope.mu
    · have hsix : Continuous (fun z : ℝ => VariableEnvelope.six x y z) :=
        VariableEnvelope.continuous_six.comp (continuous_const.prodMk
          (continuous_const.prodMk continuous_id))
      apply (continuous_const.min hsix).continuousOn.congr
      intro z hz
      unfold actualExtendedThirdBufferedCap thirdPrefixBufferedCap
      simp only [mul_zero,sub_zero]
      rw [actualExtendedThirdEnvelope_eq_six
        ⟨(ha.trans_le hz.1).le,hz.2.trans hby,hyx,hxmu⟩]
    · apply (continuous_const : Continuous (fun _ : ℝ =>
        min thirdPrefixTheta (VariableEnvelope.v x))).continuousOn.congr
      intro z _
      simp [actualExtendedThirdBufferedCap,thirdPrefixBufferedCap,
        actualExtendedThirdEnvelope,hxmu]
  have hnew : ContinuousOn (fun z : ℝ => (thirdPrefixTheta-x-y-z)/z) (Icc a b) :=
    (continuousOn_const.sub continuous_id.continuousOn).div continuous_id.continuousOn hne
  have hold : ContinuousOn (fun z : ℝ =>
      (actualExtendedThirdBufferedCap 0 x y z-x-y-z)/z) (Icc a b) :=
    (((hc.sub continuousOn_const).sub continuousOn_const).sub continuous_id.continuousOn).div
      continuous_id.continuousOn hne
  exact ((continuous_actualExtendedThirdLowerFactor.comp_continuousOn hnew).sub
    (continuous_actualExtendedThirdLowerFactor.comp_continuousOn hold)).div
    (continuous_id.pow 2).continuousOn (fun z hz => pow_ne_zero 2 (hne z hz))

private theorem proxyDensity_nonneg (R : Rect) (p : Plane) (w : Witness)
    (hw : check R p w=true) (hz : 0<R.z0) (hzz : R.z0≤R.z1)
    {x y z : ℝ} (hr : inRect R x y z) :
    0≤proxyDensity p x y z := by
  have hz0 : (0:ℝ)<(R.z0:ℝ) := by exact_mod_cast hz
  have hp : 0<z := hz0.trans_le hr.2.2.1
  have hr' : z⁻¹∈Icc (left R:ℝ) (right R:ℝ) := by
    simp only [left,right,Rat.cast_inv,mem_Icc]
    exact ⟨by simpa only [one_div] using one_div_le_one_div_of_le hp hr.2.2.2,
      by simpa only [one_div] using one_div_le_one_div_of_le hz0 hr.2.2.1⟩
  have h := proxy_arguments R p w hw hz hzz hr.1 hr.2.1 hr'
  exact div_nonneg (sub_nonneg.mpr (monotone_actualExtendedThirdLowerFactor h.2.1))
    (sq_nonneg z)

private theorem actualDensity_le_proxy (R : Rect) (p : Plane) (w : Witness)
    (hw : check R p w=true) {x y z : ℝ} (hr : inRect R x y z)
    (hz : 0<z) (hzy : z≤y) (hyx : y≤x) :
    actualDensity x y z≤proxyDensity p x y z := by
  have hcap := cap_sound R p w hw hr hz.le hzy hyx
  have hnew : proxyNew x y z⁻¹=(thirdPrefixTheta-x-y-z)/z := by
    unfold proxyNew
    field_simp [hz.ne']
  have hold : proxyOld p x y z⁻¹=(value p x y z-x-y-z)/z := by
    unfold proxyOld oldCoeff C0 value
    push_cast
    field_simp [hz.ne']
    ring
  unfold actualDensity proxyDensity proxyGap
  rw [hnew,hold]
  apply div_le_div_of_nonneg_right _ (sq_nonneg z)
  apply sub_le_sub_left
  apply monotone_actualExtendedThirdLowerFactor
  apply div_le_div_of_nonneg_right _ hz.le
  linarith only [hcap]

/-- Physical ordered slice, clipped exactly at min(z1,y,(Theta-x-y)/3).
The result consumes the checked cap and the original fringe minimum, and
pays enlargement by nonnegative proxy mass on the entire rectangle. -/
theorem fringe_actual_slice_sound (R : Rect) (p : Plane) (w : Witness)
    (hw : check R p w=true) (hz : 0<R.z0) (hzz : R.z0≤R.z1)
    {x y : ℝ} (hx : x∈Icc (R.x0:ℝ) (R.x1:ℝ))
    (hy : y∈Icc (R.y0:ℝ) (R.y1:ℝ)) (hyx : y≤x) :
    (if (R.z0:ℝ)≤sliceTop R x y then
      ∫ z in (R.z0:ℝ)..sliceTop R x y, actualDensity x y z
      else 0)≤q80 (fringeCharge R p) := by
  have ha : (0:ℝ)<(R.z0:ℝ) := by exact_mod_cast hz
  have hab : (R.z0:ℝ)≤(R.z1:ℝ) := by exact_mod_cast hzz
  have hp := fringe_proxy_sound R p w hw hz hzz hx hy
  have hfull : (∫ z in (R.z0:ℝ)..(R.z1:ℝ), proxyDensity p x y z)≤
      q80 (fringeCharge R p) := by
    have he := compact_inner_reciprocal_substitution (proxyGap p x y)
      (continuous_proxyGap p x y) ha hab 1 0
    simp only [one_div,add_zero,one_mul] at he
    unfold proxyDensity
    rw [he]
    simpa only [left,right,Rat.cast_inv] using hp
  have hnonneg : ∀ z∈Icc (R.z0:ℝ) (R.z1:ℝ), 0≤proxyDensity p x y z :=
    fun z h => proxyDensity_nonneg R p w hw hz hzz ⟨hx,hy,h⟩
  by_cases hcut : (R.z0:ℝ)≤sliceTop R x y
  · rw [if_pos hcut]
    have htop : sliceTop R x y≤(R.z1:ℝ) := min_le_left _ _
    have hty : sliceTop R x y≤y := (min_le_right _ _).trans (min_le_left _ _)
    have hc := proxyDensity_continuousOn p x y (b := (R.z1:ℝ)) ha
    have hsub : Icc (R.z0:ℝ) (sliceTop R x y)⊆Icc (R.z0:ℝ) (R.z1:ℝ) :=
      Icc_subset_Icc le_rfl htop
    have hi : IntervalIntegrable (proxyDensity p x y) volume (R.z0:ℝ) (R.z1:ℝ) :=
      (show ContinuousOn (proxyDensity p x y) (uIcc (R.z0:ℝ) (R.z1:ℝ)) by
        rwa [uIcc_of_le hab]).intervalIntegrable
    have hia : IntervalIntegrable (actualDensity x y) volume (R.z0:ℝ) (sliceTop R x y) :=
      (show ContinuousOn (actualDensity x y) (uIcc (R.z0:ℝ) (sliceTop R x y)) by
        rw [uIcc_of_le hcut]
        exact actualDensity_continuousOn x y ha hty hyx).intervalIntegrable
    have hip : IntervalIntegrable (proxyDensity p x y) volume (R.z0:ℝ) (sliceTop R x y) :=
      (show ContinuousOn (proxyDensity p x y) (uIcc (R.z0:ℝ) (sliceTop R x y)) by
        rw [uIcc_of_le hcut]
        exact hc.mono hsub).intervalIntegrable
    have hm := intervalIntegral.integral_mono_on hcut hia hip (fun z h =>
      actualDensity_le_proxy R p w hw ⟨hx,hy,hsub h⟩ (ha.trans_le h.1)
        (h.2.trans hty) hyx)
    have hnn : 0≤ᵐ[volume.restrict (Ioc (R.z0:ℝ) (R.z1:ℝ))] proxyDensity p x y :=
      (ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall (fun z h => hnonneg z (Ioc_subset_Icc_self h)))
    exact hm.trans ((intervalIntegral.integral_mono_interval le_rfl hcut htop hnn hi).trans hfull)
  · rw [if_neg hcut]
    exact (intervalIntegral.integral_nonneg hab hnonneg).trans hfull

/-- Exact physical kernel of the manuscript, including its factor four
and reciprocal x,y density. The diagonal half is an outer-domain question,
not a change to this kernel. -/
theorem fringe_actual_kernel_slice_sound (R : Rect) (p : Plane) (w : Witness)
    (hw : check R p w=true) (hz : 0<R.z0) (hzz : R.z0≤R.z1)
    {x y : ℝ} (hx : x∈Icc (R.x0:ℝ) (R.x1:ℝ))
    (hy : y∈Icc (R.y0:ℝ) (R.y1:ℝ)) (hyx : y≤x)
    (hypos : 0<y) :
    (if (R.z0:ℝ)≤sliceTop R x y then
      ∫ z in (R.z0:ℝ)..sliceTop R x y, actualExtendedThirdOrderedKernel 0 x y z
      else 0)≤(4/(x*y))*q80 (fringeCharge R p) := by
  have hxpos := hypos.trans_le hyx
  have hxy : 0<x*y := mul_pos hxpos hypos
  have hscale : 0≤(4:ℝ)/(x*y) := div_nonneg (by norm_num) hxy.le
  have hs := mul_le_mul_of_nonneg_left
    (fringe_actual_slice_sound R p w hw hz hzz hx hy hyx) hscale
  by_cases hc : (R.z0:ℝ)≤sliceTop R x y
  · rw [if_pos hc] at hs ⊢
    have ha : (0:ℝ)<(R.z0:ℝ) := by exact_mod_cast hz
    have he : (∫ z in (R.z0:ℝ)..sliceTop R x y, actualExtendedThirdOrderedKernel 0 x y z) =
        ∫ z in (R.z0:ℝ)..sliceTop R x y, (4/(x*y))*actualDensity x y z := by
      apply intervalIntegral.integral_congr
      intro z h
      rw [uIcc_of_le hc] at h
      have hzpos := ha.trans_le h.1
      unfold actualExtendedThirdOrderedKernel actualDensity
      simp only [mul_zero,sub_zero]
      ring
    rw [he,intervalIntegral.integral_const_mul]
    exact hs
  · rw [if_neg hc] at hs ⊢
    simpa only [mul_zero] using hs

end
end ImbalancedChen.P2OriginalCompactPrimitive2DFringe

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DFringe.proxy_arguments
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DFringe.fringe_proxy_sound

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DFringe.fringe_actual_slice_sound

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DFringe.fringe_actual_kernel_slice_sound
