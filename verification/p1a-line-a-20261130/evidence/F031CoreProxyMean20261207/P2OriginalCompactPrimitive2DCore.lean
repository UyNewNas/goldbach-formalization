import ImbalancedChen.P2OriginalCompactPrimitive2DFringe

/-! The original core Jensen/chord estimate, at a fixed reciprocal z
coordinate. Use the actual already proved box probability and its x,y
moments. The auxiliary z coordinate of this probability is not used by the
observables: z is integrated separately, as in the original producer. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DCore
noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DFringe
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DAffineCandidate
open OriginalThirdBoxMomentsSourceOnly
open OriginalU2CoupledRecurrenceSourceOnly

def lower (R : Rect) : BoxPoint := ![(R.x0:ℝ),(R.y0:ℝ),(R.z0:ℝ)]
def upperPoint (R : Rect) : BoxPoint := ![(R.x1:ℝ),(R.y1:ℝ),(R.z1:ℝ)]

def probability (R : Rect) : Measure BoxPoint :=
  boxProbability (lower R) (upperPoint R)

def EX (R : Rect) : ℝ := boxEX (lower R) (upperPoint R)
def EY (R : Rect) : ℝ := boxEY (lower R) (upperPoint R)

def A1 (R : Rect) (p : Plane) : ℚ :=
  p.a+(p.b-1)*R.x0+(p.c-1)*R.y0

def meanLo (p : Plane) (exh eyh : ℚ) : ℚ :=
  p.a+(p.b-1)*exh+(p.c-1)*eyh

def weight (R : Rect) (p : Plane) (exh eyh : ℚ) : ℚ :=
  if A0 R p < A1 R p then
    min 1 (max 0 ((meanLo p exh eyh-A0 R p)/(A1 R p-A0 R p)))
  else 0

def newMean (exl eyl : ℚ) : ℚ := 299/500-exl-eyl

private theorem prob_ae_mem (R : Rect) :
    ∀ᵐ t ∂probability R, t∈Icc (lower R) (upperPoint R) :=
  boxProbability_ae_mem _ _

private theorem prob_ae_xy (R : Rect) :
    ∀ᵐ t ∂probability R, t 0∈Icc (R.x0:ℝ) (R.x1:ℝ) ∧
      t 1∈Icc (R.y0:ℝ) (R.y1:ℝ) := by
  filter_upwards [prob_ae_mem R] with t ht
  exact ⟨⟨ht.1 0,ht.2 0⟩,⟨ht.1 1,ht.2 1⟩⟩

private theorem prob_cont_integrable (R : Rect)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    {g : BoxPoint→ℝ} (hc : Continuous g) : Integrable g (probability R) :=
  integrable_boxProbability_of_continuousOn _ _ hp hw hc.continuousOn

/-- Exact affine mean with the actual logarithmic x,y moments. -/
private theorem affine_mean (R : Rect)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (a b c : ℝ) :
    (∫ t : BoxPoint, a+b*t 0+c*t 1 ∂probability R)=a+b*EX R+c*EY R := by
  let : IsProbabilityMeasure (probability R) := boxProbability_isProbability _ _ hp hw
  have hx : Integrable (fun t : BoxPoint => t 0) (probability R) :=
    prob_cont_integrable R hp hw (continuous_apply 0)
  have hy : Integrable (fun t : BoxPoint => t 1) (probability R) :=
    prob_cont_integrable R hp hw (continuous_apply 1)
  have hxb := hx.const_mul b
  have hyc := hy.const_mul c
  rw [integral_add (f := fun t : BoxPoint => a+b*t 0) (g := fun t : BoxPoint => c*t 1) ((integrable_const a).add hxb) hyc,
    integral_add (f := fun _ : BoxPoint => a) (g := fun t : BoxPoint => b*t 0) (integrable_const a) hxb,
    integral_const_mul,integral_const_mul]
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  have hm := boxProbability_moments (lower R) (upperPoint R) hp hw
  have hxmean : (∫ t : BoxPoint, t 0 ∂probability R)=EX R := hm.1
  have hymean : (∫ t : BoxPoint, t 1 ∂probability R)=EY R := hm.2.1
  rw [hxmean,hymean]

private theorem oldCoeff_range (R : Rect) (p : Plane) (w : Witness)
    (hc : check R p w=true) {x y : ℝ}
    (hx : x∈Icc (R.x0:ℝ) (R.x1:ℝ)) (hy : y∈Icc (R.y0:ℝ) (R.y1:ℝ)) :
    (A0 R p:ℝ)≤oldCoeff p x y ∧ oldCoeff p x y≤(A1 R p:ℝ) := by
  have hg := of_decide_eq_true hc
  have hb : (p.b:ℝ)≤1 := by exact_mod_cast hg.1
  have hc' : (p.c:ℝ)≤1 := by exact_mod_cast hg.2.1
  unfold A0 A1 oldCoeff
  push_cast
  constructor
  · linarith only [mul_le_mul_of_nonpos_left hx.2 (sub_nonpos.mpr hb),
      mul_le_mul_of_nonpos_left hy.2 (sub_nonpos.mpr hc')]
  · linarith only [mul_le_mul_of_nonpos_left hx.1 (sub_nonpos.mpr hb),
      mul_le_mul_of_nonpos_left hy.1 (sub_nonpos.mpr hc')]

private theorem oldCoeff_mean (R : Rect) (p : Plane)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i) :
    (∫ t : BoxPoint, oldCoeff p (t 0) (t 1) ∂probability R)=
      oldCoeff p (EX R) (EY R) :=
  affine_mean R hp hw _ _ _

private theorem oldCoeff_cont (p : Plane) :
    Continuous (fun t : BoxPoint => oldCoeff p (t 0) (t 1)) := by
  unfold oldCoeff
  fun_prop

private theorem new_cont (r : ℝ) :
    Continuous (fun t : BoxPoint => proxyNew (t 0) (t 1) r) := by
  unfold proxyNew
  fun_prop

private theorem old_cont (p : Plane) (r : ℝ) :
    Continuous (fun t : BoxPoint => proxyOld p (t 0) (t 1) r) := by
  unfold proxyOld
  exact ((oldCoeff_cont p).mul continuous_const).add continuous_const

/-- The new argument is >=2 on the full core rectangle, even on the
reflected half of a diagonal square. Jensen is therefore legitimate. -/
theorem core_new_mean (R : Rect) (exl eyl : ℚ)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (hcore : (R.x1:ℝ)+(R.y1:ℝ)+3*(R.z1:ℝ)≤thirdPrefixTheta)
    (hex : (exl:ℝ)≤EX R) (hey : (eyl:ℝ)≤EY R)
    {r : ℝ} (hr : r∈Icc (left R:ℝ) (right R:ℝ)) :
    (∫ t : BoxPoint, fbar (proxyNew (t 0) (t 1) r) ∂probability R)≤
      fbar ((newMean exl eyl:ℝ)*r-1) := by
  let : IsProbabilityMeasure (probability R) := boxProbability_isProbability _ _ hp hw
  have hz1 : 0<(R.z1:ℝ) := (hp 2).trans (hw 2)
  have hrl : (R.z1:ℝ)⁻¹≤r := by simpa only [left,Rat.cast_inv] using hr.1
  have hrpos : 0<r := (inv_pos.mpr hz1).trans_le hrl
  have hprod : 1≤r*(R.z1:ℝ) := (div_le_iff₀ hz1).mp (by simpa only [one_div] using hrl)
  have hq : ∀ᵐ t ∂probability R, 2≤proxyNew (t 0) (t 1) r := by
    filter_upwards [prob_ae_xy R] with t ht
    have hsum : 3*(R.z1:ℝ)≤thirdPrefixTheta-t 0-t 1 := by
      linarith only [hcore,ht.1.2,ht.2.2]
    have hmul := mul_le_mul_of_nonneg_right hsum hrpos.le
    unfold proxyNew
    nlinarith only [hmul,hprod]
  have hi := prob_cont_integrable R hp hw (new_cont r)
  have hfi := prob_cont_integrable R hp hw
    (continuous_actualExtendedThirdLowerFactor.comp (new_cont r))
  have hj := actual_lower_Jensen_probability (probability R)
    (fun t => proxyNew (t 0) (t 1) r) hq hi hfi
  have he : (∫ t : BoxPoint, proxyNew (t 0) (t 1) r ∂probability R)=
      (thirdPrefixTheta-EX R-EY R)*r-1 := by
    have hh := affine_mean R hp hw (thirdPrefixTheta*r-1) (-r) (-r)
    have hf : (fun t : BoxPoint => proxyNew (t 0) (t 1) r)=
        (fun t => thirdPrefixTheta*r-1+(-r)*t 0+(-r)*t 1) := by
      funext t
      unfold proxyNew
      ring
    rw [hf,hh]
    ring
  rw [he] at hj
  apply hj.trans
  apply monotone_actualExtendedThirdLowerFactor
  have hh : thirdPrefixTheta-EX R-EY R≤(newMean exl eyl:ℝ) := by
    unfold thirdPrefixTheta newMean
    push_cast
    linarith only [hex,hey]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right hh hrpos.le) _

/-- Fallback old integral: no concavity across the zero-extension wall. -/
theorem core_old_raw_mean (R : Rect) (p : Plane) (w : Witness)
    (hc : check R p w=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    {r : ℝ} (hr : 0≤r) :
    fbar ((A0 R p:ℝ)*r+(C0 p:ℝ))≤
      ∫ t : BoxPoint, fbar (proxyOld p (t 0) (t 1) r) ∂probability R := by
  let : IsProbabilityMeasure (probability R) := boxProbability_isProbability _ _ hp hw
  have hfi := prob_cont_integrable R hp hw
    (continuous_actualExtendedThirdLowerFactor.comp (old_cont p r))
  have hi := integral_mono_ae (integrable_const (fbar ((A0 R p:ℝ)*r+(C0 p:ℝ)))) hfi
    (by
      filter_upwards [prob_ae_xy R] with t ht
      apply monotone_actualExtendedThirdLowerFactor
      have hh := (oldCoeff_range R p w hc ht.1 ht.2).1
      unfold proxyOld
      linarith only [mul_le_mul_of_nonneg_right hh hr])
  simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,Function.comp_apply] using hi

/-- The actual old chord uses exactly the producer's clamped weight. -/
theorem core_old_chord_mean (R : Rect) (p : Plane) (w : Witness)
    (hc : check R p w=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (exh eyh : ℚ) (hex : EX R≤(exh:ℝ)) (hey : EY R≤(eyh:ℝ))
    (hspan : A0 R p<A1 R p)
    {r : ℝ} (hr : 0≤r) (hbase : 2≤(A0 R p:ℝ)*r+(C0 p:ℝ)) :
    (1-(weight R p exh eyh:ℝ))*fbar ((A0 R p:ℝ)*r+(C0 p:ℝ))+
      (weight R p exh eyh:ℝ)*fbar ((A1 R p:ℝ)*r+(C0 p:ℝ))≤
        ∫ t : BoxPoint, fbar (proxyOld p (t 0) (t 1) r) ∂probability R := by
  let : IsProbabilityMeasure (probability R) := boxProbability_isProbability _ _ hp hw
  let a : ℝ := A0 R p
  let b : ℝ := A1 R p
  let c : ℝ := C0 p
  let L : ℝ := fbar (a*r+c)
  let H : ℝ := fbar (b*r+c)
  let m : ℝ := oldCoeff p (EX R) (EY R)
  have hab : a<b := by
    change (A0 R p:ℝ)<(A1 R p:ℝ)
    exact_mod_cast hspan
  have hden : 0<b-a := sub_pos.mpr hab
  have hH : L≤H := monotone_actualExtendedThirdLowerFactor (by
    linarith only [mul_le_mul_of_nonneg_right hab.le hr])
  have hI := prob_cont_integrable R hp hw (oldCoeff_cont p)
  have hfi := prob_cont_integrable R hp hw
    (continuous_actualExtendedThirdLowerFactor.comp (old_cont p r))
  have hma : a≤m := by
    have hh := integral_mono_ae (integrable_const a) hI (by
      filter_upwards [prob_ae_xy R] with t ht
      exact (oldCoeff_range R p w hc ht.1 ht.2).1)
    simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,
      oldCoeff_mean R p hp hw,m] using hh
  have hmb : m≤b := by
    have hh := integral_mono_ae hI (integrable_const b) (by
      filter_upwards [prob_ae_xy R] with t ht
      exact (oldCoeff_range R p w hc ht.1 ht.2).2)
    simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,
      oldCoeff_mean R p hp hw,m] using hh
  have hg := of_decide_eq_true hc
  have hb' : (p.b:ℝ)≤1 := by exact_mod_cast hg.1
  have hc' : (p.c:ℝ)≤1 := by exact_mod_cast hg.2.1
  have hml : (meanLo p exh eyh:ℝ)≤m := by
    unfold meanLo m oldCoeff
    push_cast
    linarith only [mul_le_mul_of_nonpos_left hex (sub_nonpos.mpr hb'),
      mul_le_mul_of_nonpos_left hey (sub_nonpos.mpr hc')]
  have hwm : (weight R p exh eyh:ℝ)≤(m-a)/(b-a) := by
    simp only [weight,if_pos hspan,Rat.cast_min,Rat.cast_max,Rat.cast_div,Rat.cast_sub,
      Rat.cast_zero,Rat.cast_one]
    change min 1 (max 0 (((meanLo p exh eyh:ℝ)-a)/(b-a)))≤(m-a)/(b-a)
    exact (min_le_right _ _).trans (max_le (div_nonneg (sub_nonneg.mpr hma) hden.le)
      (div_le_div_of_nonneg_right (sub_le_sub_right hml a) hden.le))
  let g : BoxPoint→ℝ := fun t => L+(oldCoeff p (t 0) (t 1)-a)/(b-a)*(H-L)
  have hgI := prob_cont_integrable R hp hw
    (show Continuous g from continuous_const.add (((oldCoeff_cont p).sub continuous_const).div_const _ |>.mul continuous_const))
  have hmono := integral_mono_ae hgI hfi (by
    filter_upwards [prob_ae_xy R] with t ht
    have h := oldCoeff_range R p w hc ht.1 ht.2
    let u : ℝ := (oldCoeff p (t 0) (t 1)-a)/(b-a)
    have hu0 : 0≤u := div_nonneg (sub_nonneg.mpr h.1) hden.le
    have hu1 : u≤1 := (div_le_one hden).2 (sub_le_sub_right h.2 a)
    have harg : (1-u)*(a*r+c)+u*(b*r+c)=proxyOld p (t 0) (t 1) r := by
      unfold u proxyOld
      change _=oldCoeff p (t 0) (t 1)*r+c
      field_simp [hden.ne']
      ring
    have hhi : 2≤b*r+c := hbase.trans (by linarith only [mul_le_mul_of_nonneg_right hab.le hr])
    have hh := actual_lower_query_chord hbase hhi hu0 hu1
      (le_refl L) (le_refl H)
    rw [harg] at hh
    exact hh)
  have hmean : (∫ t, g t ∂probability R)=L+(m-a)/(b-a)*(H-L) := by
    have hh : g=(fun t => L+(oldCoeff p (t 0) (t 1)-a)*((H-L)/(b-a))) := by
      funext t
      dsimp [g]
      ring
    rw [hh,integral_add (f := fun _ : BoxPoint => L) (g := fun t : BoxPoint => (oldCoeff p (t 0) (t 1)-a)*((H-L)/(b-a))) (integrable_const L) ((hI.sub (integrable_const a)).mul_const _),
      integral_mul_const,integral_sub (f := fun t : BoxPoint => oldCoeff p (t 0) (t 1)) (g := fun _ : BoxPoint => a) hI (integrable_const a),oldCoeff_mean R p hp hw]
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    change L+(m-a)*((H-L)/(b-a))=_
    ring
  rw [hmean] at hmono
  change (1-(weight R p exh eyh:ℝ))*L+(weight R p exh eyh:ℝ)*H≤_
  exact (show (1-(weight R p exh eyh:ℝ))*L+(weight R p exh eyh:ℝ)*H≤
      L+(m-a)/(b-a)*(H-L) by
    linarith only [mul_le_mul_of_nonneg_right hwm (sub_nonneg.mpr hH)]).trans hmono

/-- The actual x,y mean of the new and old proxy factors. The third
coordinate of the already normalized box measure is unused. -/
def newAvg (R : Rect) (r : ℝ) : ℝ :=
  ∫ t : BoxPoint, fbar (proxyNew (t 0) (t 1) r) ∂probability R
def oldAvg (R : Rect) (p : Plane) (r : ℝ) : ℝ :=
  ∫ t : BoxPoint, fbar (proxyOld p (t 0) (t 1) r) ∂probability R

private theorem fbar_abs_le_half (s : ℝ) : ‖fbar s‖≤1/2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (actualExtendedThirdLowerFactor_nonneg s)]
  by_cases hs : 2≤s
  · rw [←lower_eq_actual hs]
    exact (lower_le_upper hs).trans (upper_le_half hs)
  · rw [actualExtendedThirdLowerFactor_of_le_two (le_of_not_ge hs)]
    norm_num

private theorem continuous_newAvg (R : Rect)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i) :
    Continuous (newAvg R) := by
  let : IsProbabilityMeasure (probability R) := boxProbability_isProbability _ _ hp hw
  unfold newAvg
  apply continuous_of_dominated (bound := fun _ : BoxPoint => (1/2:ℝ))
  · intro r
    exact (continuous_actualExtendedThirdLowerFactor.comp (new_cont r)).aestronglyMeasurable
  · intro r
    exact Filter.Eventually.of_forall (fun t => fbar_abs_le_half _)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun t =>
      continuous_actualExtendedThirdLowerFactor.comp
        ((continuous_const.mul continuous_id).sub continuous_const))

private theorem continuous_oldAvg (R : Rect) (p : Plane)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i) :
    Continuous (oldAvg R p) := by
  let : IsProbabilityMeasure (probability R) := boxProbability_isProbability _ _ hp hw
  unfold oldAvg
  apply continuous_of_dominated (bound := fun _ : BoxPoint => (1/2:ℝ))
  · intro r
    exact (continuous_actualExtendedThirdLowerFactor.comp (old_cont p r)).aestronglyMeasurable
  · intro r
    exact Filter.Eventually.of_forall (fun t => fbar_abs_le_half _)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun t =>
      continuous_actualExtendedThirdLowerFactor.comp
        ((continuous_const.mul continuous_id).add continuous_const))

private theorem weight_bounds (R : Rect) (p : Plane) (exh eyh : ℚ) :
    0≤weight R p exh eyh ∧ weight R p exh eyh≤1 := by
  unfold weight
  split
  · exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  · norm_num

/-- Source rpieces old subinterval payment: use the chord ONLY in the
original midpoint branch, otherwise the unchanged raw lower query. -/
def oldPiece (R : Rect) (p : Plane) (exh eyh l h : ℚ) : ℤ :=
  let v := (integral (A0 R p) (C0 p) l h).1
  if 2≤A0 R p*((l+h)/2)+C0 p ∧ A0 R p<A1 R p then
    ⌊(1-weight R p exh eyh)*(v:ℚ)+weight R p exh eyh*((integral (A1 R p) (C0 p) l h).1:ℚ)⌋
  else v

private theorem q80_floor_mix (w : ℚ) (a b : ℤ) :
    q80 ⌊(1-w)*(a:ℚ)+w*(b:ℚ)⌋≤
      (1-(w:ℝ))*q80 a+(w:ℝ)*q80 b := by
  unfold q80
  have h : (⌊(1-w)*(a:ℚ)+w*(b:ℚ)⌋:ℝ)≤
      (((1-w)*(a:ℚ)+w*(b:ℚ):ℚ):ℝ) := by exact_mod_cast Int.floor_le ((1-w)*(a:ℚ)+w*(b:ℚ))
  calc
    _ ≤ (((1-w)*(a:ℚ)+w*(b:ℚ):ℚ):ℝ)/(2:ℝ)^80 :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by push_cast; ring

private theorem above_on_piece {a c l h : ℚ}
    (hside : (2≤a*l+c ∧ 2≤a*h+c) ∨ (a*l+c≤2 ∧ a*h+c≤2))
    (hm : 2≤a*((l+h)/2)+c) {r : ℝ}
    (hr : r∈Icc (l:ℝ) (h:ℝ)) : 2≤(a:ℝ)*r+(c:ℝ) := by
  have he : a*((l+h)/2)+c=((a*l+c)+(a*h+c))/2 := by ring
  have hs : 2≤a*l+c ∧ 2≤a*h+c := by
    rcases hside with hh | hh
    · exact hh
    · rw [he] at hm
      constructor <;> linarith only [hm,hh.1,hh.2]
  have h1 : (2:ℝ)≤(a:ℝ)*(l:ℝ)+(c:ℝ) := by exact_mod_cast hs.1
  have h2 : (2:ℝ)≤(a:ℝ)*(h:ℝ)+(c:ℝ) := by exact_mod_cast hs.2
  by_cases ha : 0≤(a:ℝ)
  · linarith only [h1,mul_le_mul_of_nonneg_left hr.1 ha]
  · linarith only [h2,mul_le_mul_of_nonpos_left hr.2 (le_of_not_ge ha)]

private theorem oldPiece_sound (R : Rect) (p : Plane) (wit : Witness)
    (hc : check R p wit=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (exh eyh l h : ℚ) (hex : EX R≤(exh:ℝ)) (hey : EY R≤(eyh:ℝ))
    (hl : 0≤l) (hlh : l≤h)
    (hside : (2≤A0 R p*l+C0 p ∧ 2≤A0 R p*h+C0 p) ∨
      (A0 R p*l+C0 p≤2 ∧ A0 R p*h+C0 p≤2)) :
    q80 (oldPiece R p exh eyh l h)≤∫ r in (l:ℝ)..(h:ℝ), oldAvg R p r := by
  have hlR : (0:ℝ)≤(l:ℝ) := by exact_mod_cast hl
  have hlhR : (l:ℝ)≤(h:ℝ) := by exact_mod_cast hlh
  let g : ℝ→ℝ := fun r => fbar ((A0 R p:ℝ)*r+(C0 p:ℝ))
  let f : ℝ→ℝ := fun r => fbar ((A1 R p:ℝ)*r+(C0 p:ℝ))
  have hg : Continuous g := continuous_actualExtendedThirdLowerFactor.comp
    ((continuous_const.mul continuous_id).add continuous_const)
  have hf : Continuous f := continuous_actualExtendedThirdLowerFactor.comp
    ((continuous_const.mul continuous_id).add continuous_const)
  have ho := continuous_oldAvg R p hp hw
  have hgl := (integral_sound (A0 R p) (C0 p) l h hlh).1
  have hfl := (integral_sound (A1 R p) (C0 p) l h hlh).1
  by_cases hb : 2≤A0 R p*((l+h)/2)+C0 p ∧ A0 R p<A1 R p
  · let w : ℚ := weight R p exh eyh
    have hwr0 : (0:ℝ)≤(w:ℝ) := by exact_mod_cast (weight_bounds R p exh eyh).1
    have hwr1 : (w:ℝ)≤1 := by exact_mod_cast (weight_bounds R p exh eyh).2
    have hm := intervalIntegral.integral_mono_on (μ := volume) hlhR
      (((hg.const_mul (1-(w:ℝ))).add (hf.const_mul (w:ℝ))).intervalIntegrable _ _)
      (ho.intervalIntegrable _ _) (fun r hr => by
        have hh := core_old_chord_mean R p wit hc hp hw exh eyh hex hey hb.2
          (hlR.trans hr.1) (above_on_piece hside hb.1 hr)
        exact hh)
    change (∫ r in (l:ℝ)..(h:ℝ), (1-(w:ℝ))*g r+(w:ℝ)*f r)≤
      ∫ r in (l:ℝ)..(h:ℝ), oldAvg R p r at hm
    rw [intervalIntegral.integral_add ((hg.const_mul _).intervalIntegrable _ _)
      ((hf.const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hm
    simp only [oldPiece,if_pos hb]
    apply (q80_floor_mix w _ _).trans
    exact (add_le_add (mul_le_mul_of_nonneg_left hgl (sub_nonneg.mpr hwr1))
      (mul_le_mul_of_nonneg_left hfl hwr0)).trans hm
  · simp only [oldPiece,if_neg hb]
    exact hgl.trans (intervalIntegral.integral_mono_on (μ := volume) hlhR
      (hg.intervalIntegrable _ _) (ho.intervalIntegrable _ _) (fun r hr =>
        core_old_raw_mean R p wit hc hp hw (hlR.trans hr.1)))

/-- Exact same split at 2 as rpieces(), including negative and zero slopes. -/
def oldCharge (R : Rect) (p : Plane) (exh eyh : ℚ) : ℤ :=
  let l := left R
  let h := right R
  let a := A0 R p
  let c := C0 p
  if a=0 then oldPiece R p exh eyh l h
  else
    let k := (2-c)/a
    if l<k ∧ k<h then oldPiece R p exh eyh l k+oldPiece R p exh eyh k h
    else oldPiece R p exh eyh l h

-- Same affine root geometry used by the original paired_upper proof.
private theorem root_eq {a c : ℚ} (ha : a≠0) : a*((2-c)/a)+c=2 := by
  field_simp [ha]
  ring

private theorem side_left {a c l h k : ℚ} (hk : a*k+c=2)
    (hkl : k≤l) (hlh : l≤h) :
    (2≤a*l+c ∧ 2≤a*h+c) ∨ (a*l+c≤2 ∧ a*h+c≤2) := by
  by_cases ha : 0≤a
  · left
    constructor
    · linarith [mul_le_mul_of_nonneg_left hkl ha]
    · linarith [mul_le_mul_of_nonneg_left (hkl.trans hlh) ha]
  · right
    constructor
    · linarith [mul_le_mul_of_nonpos_left hkl (le_of_not_ge ha)]
    · linarith [mul_le_mul_of_nonpos_left (hkl.trans hlh) (le_of_not_ge ha)]

private theorem side_right {a c l h k : ℚ} (hk : a*k+c=2)
    (hhk : h≤k) (hlh : l≤h) :
    (2≤a*l+c ∧ 2≤a*h+c) ∨ (a*l+c≤2 ∧ a*h+c≤2) := by
  by_cases ha : 0≤a
  · right
    constructor
    · linarith [mul_le_mul_of_nonneg_left (hlh.trans hhk) ha]
    · linarith [mul_le_mul_of_nonneg_left hhk ha]
  · left
    constructor
    · linarith [mul_le_mul_of_nonpos_left (hlh.trans hhk) (le_of_not_ge ha)]
    · linarith [mul_le_mul_of_nonpos_left hhk (le_of_not_ge ha)]

private theorem q80_add (a b : ℤ) : q80 (a+b)=q80 a+q80 b := by
  unfold q80
  push_cast
  ring

private theorem oldCharge_sound (R : Rect) (p : Plane) (wit : Witness)
    (hc : check R p wit=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (exh eyh : ℚ) (hex : EX R≤(exh:ℝ)) (hey : EY R≤(eyh:ℝ))
    (hl : 0≤left R) (hlh : left R≤right R) :
    q80 (oldCharge R p exh eyh)≤∫ r in (left R:ℝ)..(right R:ℝ), oldAvg R p r := by
  let l := left R
  let h := right R
  let a := A0 R p
  let c := C0 p
  change q80 (if a=0 then oldPiece R p exh eyh l h else
    if l<(2-c)/a ∧ (2-c)/a<h then
      oldPiece R p exh eyh l ((2-c)/a)+oldPiece R p exh eyh ((2-c)/a) h
    else oldPiece R p exh eyh l h)≤∫ r in (l:ℝ)..(h:ℝ), oldAvg R p r
  by_cases ha : a=0
  · have hs : (2≤a*l+c ∧ 2≤a*h+c) ∨ (a*l+c≤2 ∧ a*h+c≤2) := by
      rw [ha]
      simp only [zero_mul,zero_add]
      rcases le_total 2 c with h' | h'
      · exact Or.inl ⟨h',h'⟩
      · exact Or.inr ⟨h',h'⟩
    rw [if_pos ha]
    exact oldPiece_sound R p wit hc hp hw exh eyh l h
      hex hey hl hlh hs
  · let k := (2-c)/a
    have hk : a*k+c=2 := root_eq ha
    by_cases hs : l<k ∧ k<h
    · have h₁ := oldPiece_sound R p wit hc hp hw exh eyh l k hex hey hl hs.1.le
        (side_right hk le_rfl hs.1.le)
      have h₂ := oldPiece_sound R p wit hc hp hw exh eyh k h hex hey (hl.trans hs.1.le) hs.2.le
        (side_left hk le_rfl hs.2.le)
      have ho := continuous_oldAvg R p hp hw
      have hi := intervalIntegral.integral_add_adjacent_intervals
        (ho.intervalIntegrable (μ := volume) (l:ℝ) (k:ℝ))
        (ho.intervalIntegrable (μ := volume) (k:ℝ) (h:ℝ))
      rw [←hi]
      rw [if_neg ha]
      change q80 (if l<k ∧ k<h then _ else _)≤_
      rw [if_pos hs,q80_add]
      exact add_le_add h₁ h₂
    · have hh : k≤l ∨ h≤k := by
        by_cases ht : l<k
        · exact Or.inr (le_of_not_gt (fun h' => hs ⟨ht,h'⟩))
        · exact Or.inl (le_of_not_gt ht)
      have hside := hh.elim (fun hkl => side_left hk hkl hlh)
        (fun hhk => side_right hk hhk hlh)
      rw [if_neg ha]
      change q80 (if l<k ∧ k<h then _ else _)≤_
      rw [if_neg hs]
      exact oldPiece_sound R p wit hc hp hw exh eyh l h hex hey hl hlh hside

def coreCharge (R : Rect) (p : Plane) (exl exh eyl eyh : ℚ) : ℤ :=
  max 0 ((integral (newMean exl eyl) (-1) (left R) (right R)).2-
    oldCharge R p exh eyh)

/-- The original core Q80 charge bounds the z-integrated x,y mean. The
remaining physical outer Fubini/log-mass and diagonal half are separate. -/
theorem core_proxy_mean_sound (R : Rect) (p : Plane) (wit : Witness)
    (hc : check R p wit=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (hcore : (R.x1:ℝ)+(R.y1:ℝ)+3*(R.z1:ℝ)≤thirdPrefixTheta)
    (exl exh eyl eyh : ℚ)
    (hxl : (exl:ℝ)≤EX R) (hxh : EX R≤(exh:ℝ))
    (hyl : (eyl:ℝ)≤EY R) (hyh : EY R≤(eyh:ℝ)) :
    (∫ r in (left R:ℝ)..(right R:ℝ), newAvg R r-oldAvg R p r)≤
      q80 (coreCharge R p exl exh eyl eyh) := by
  have hz0 : 0<R.z0 := by exact_mod_cast (show (0:ℝ)<(R.z0:ℝ) from hp 2)
  have hz1 : R.z0<R.z1 := by exact_mod_cast (show (R.z0:ℝ)<(R.z1:ℝ) from hw 2)
  have hl : 0≤left R := inv_nonneg.mpr (hz0.trans hz1).le
  have hlh : left R≤right R := by
    simpa only [left,right,one_div] using one_div_le_one_div_of_le hz0 hz1.le
  have hlhR : (left R:ℝ)≤(right R:ℝ) := by exact_mod_cast hlh
  have hnew := continuous_newAvg R hp hw
  have hold := continuous_oldAvg R p hp hw
  let g : ℝ→ℝ := fun r => fbar ((newMean exl eyl:ℝ)*r-1)
  have hg : Continuous g := continuous_actualExtendedThirdLowerFactor.comp
    ((continuous_const.mul continuous_id).sub continuous_const)
  have hnu := intervalIntegral.integral_mono_on (μ := volume) hlhR
    (hnew.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (fun r hr =>
      core_new_mean R exl eyl hp hw hcore hxl hyl hr)
  have hn := (integral_sound (newMean exl eyl) (-1) (left R) (right R) hlh).2
  have hn' : (∫ r in (left R:ℝ)..(right R:ℝ), g r)≤
      q80 (integral (newMean exl eyl) (-1) (left R) (right R)).2 := by
    simpa only [g,Rat.cast_neg,Rat.cast_one,sub_eq_add_neg] using hn
  have ho := oldCharge_sound R p wit hc hp hw exh eyh hxh hyh hl hlh
  rw [intervalIntegral.integral_sub (hnew.intervalIntegrable _ _) (hold.intervalIntegrable _ _)]
  calc
    _ ≤ q80 (integral (newMean exl eyl) (-1) (left R) (right R)).2-
        q80 (oldCharge R p exh eyh) := sub_le_sub (hnu.trans hn') ho
    _ = q80 ((integral (newMean exl eyl) (-1) (left R) (right R)).2-
        oldCharge R p exh eyh) := by unfold q80; push_cast; ring
    _ ≤ q80 (coreCharge R p exl exh eyl eyh) := by
      unfold q80 coreCharge
      have hm := le_max_right (0:ℤ) ((integral (newMean exl eyl) (-1) (left R) (right R)).2-oldCharge R p exh eyh)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)

end
end ImbalancedChen.P2OriginalCompactPrimitive2DCore

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCore.core_new_mean
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCore.core_old_raw_mean
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCore.core_old_chord_mean

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DCore.core_proxy_mean_sound
