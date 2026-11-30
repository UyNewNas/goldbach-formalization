import ImbalancedChen.Part5OriginalU34OrdinaryChord
import ImbalancedChen.P5OriginalU7IntegralCertificate

/-! A rational upper enclosure on the actual U3/U4 ordinary query range.
The delayed correction above 5 is retained, rather than extending the
logarithmic lower strip past its validity at 4. Reuse the U7 polynomial
and tail proofs. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34

noncomputable section
open Set MeasureTheory
open scoped BigOperators
open OriginalU2CoupledRecurrenceSourceOnly (H L upper lower H_sub H_sub_delayed
  L_sub_delayed H_eq_one L_eq_log lower_eq_log lower_nonneg)
open P5OriginalU7IntegralCertificate (eval addCoeffs mulCoeffs eval_add eval_mul
  continuous_eval logCoeffs geomCoeffs log_approx_error geom_approx_error)
open P2ContinuousSieveRational (logLower logUpper log_bounds)

set_option maxHeartbeats 2000000

private def integrated (k : ℕ) : List ℚ → List ℚ
  | [] => []
  | c::cs => (c/(k+1))::integrated (k+1) cs

private def anti (cs : List ℚ) : List ℚ := 0::integrated 0 cs

private theorem integral_power_eval (b : ℝ) (k : ℕ) (cs : List ℚ) :
    (∫ x in (0:ℝ)..b, x^k*eval cs x) = b^(k+1)*eval (integrated k cs) b := by
  induction cs generalizing k with
  | nil => simp [eval,integrated]
  | cons c cs ih =>
    calc
      _ = ∫ x in (0:ℝ)..b, (c:ℝ)*x^k+x^(k+1)*eval cs x := by
        apply intervalIntegral.integral_congr
        intro x _
        simp only [eval,pow_succ]
        ring
      _ = (∫ x in (0:ℝ)..b, (c:ℝ)*x^k) +
          ∫ x in (0:ℝ)..b, x^(k+1)*eval cs x := by
        apply intervalIntegral.integral_add
        · exact (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _
        · exact ((continuous_id.pow (k+1)).mul (continuous_eval cs)).intervalIntegrable _ _
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, ih]
        simp only [integrated,eval,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,
          zero_pow (Nat.succ_ne_zero k),sub_zero,pow_succ]
        ring

private theorem integral_anti (b : ℝ) (cs : List ℚ) :
    (∫ x in (0:ℝ)..b, eval cs x) = eval (anti cs) b := by
  simpa only [pow_zero,one_mul,anti,eval,Rat.cast_zero,zero_add,pow_one] using
    integral_power_eval b 0 cs

private theorem integral_eval_between (l u : ℝ) (cs : List ℚ) :
    (∫ x in l..u, eval cs x) = eval (anti cs) u-eval (anti cs) l := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_eval cs).intervalIntegrable (μ := volume) 0 l)
    ((continuous_eval cs).intervalIntegrable (μ := volume) l u)
  rw [integral_anti,integral_anti] at h
  linarith only [h]

private def eps : ℚ := 1/10^12
private def logMajor (n : ℕ) (r c : ℚ) := addCoeffs (logCoeffs n r c) [eps]
private def geomMajor (n : ℕ) (r c : ℚ) := addCoeffs (geomCoeffs n r c) [eps]

private theorem log_le_major (n : ℕ) (r c : ℚ) {x C R : ℝ}
    (hC : 0 < C) (hc : |Real.log C-(c:ℝ)| ≤ 1/10^15)
    (hz : |(r:ℝ)*x| ≤ R) (hR : R < 1)
    (he : 1/10^15+R^(n+1)/(1-R) ≤ (eps:ℝ)) :
    Real.log (C*(1-(r:ℝ)*x)) ≤ eval (logMajor n r c) x := by
  have h := abs_le.mp (log_approx_error n r c hC hc hz hR)
  rw [logMajor,eval_add]
  simp only [eval,mul_zero,add_zero]
  linarith only [h.2,he]

private theorem geom_le_major (n : ℕ) (r c : ℚ) {x R : ℝ}
    (hz : |(r:ℝ)*x| ≤ R) (hR : R < 1)
    (he : |(c:ℝ)| * (R^n/(1-R)) ≤ (eps:ℝ)) :
    (c:ℝ)/(1-(r:ℝ)*x) ≤ eval (geomMajor n r c) x := by
  have h := abs_le.mp (geom_approx_error n r c hz hR)
  rw [geomMajor,eval_add]
  simp only [eval,mul_zero,add_zero]
  linarith only [h.2,he]

private def logC : ℚ := 810930216216328/10^15

private theorem logC_error : |Real.log (9/4:ℝ)-(logC:ℝ)| ≤ 1/10^15 := by
  have h := log_bounds 24 (13/4:ℚ) (by norm_num)
  have hl : logC ≤ logLower 24 (13/4:ℚ) := by decide_cbv
  have hu : logUpper 24 (13/4:ℚ) ≤ logC+1/10^15 := by decide_cbv
  have hL : (logC:ℝ) ≤ (logLower 24 (13/4:ℚ):ℝ) := by exact_mod_cast hl
  have hU : (logUpper 24 (13/4:ℚ):ℝ) ≤ (logC:ℝ)+1/10^15 := by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hu
  norm_num at h
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,hL,hU]

-- Center t-17/4 in [-5/4,5/4]. The positive slack eps is already in
-- each polynomial; no numerical assumption is attached to this majorant.
private def basePoly := mulCoeffs (logMajor 55 (-4/9) logC) (geomMajor 38 (-4/13) (4/13))
private def smallPoly := mulCoeffs (logMajor 45 (-1) 0) (geomMajor 26 (-1/2) (1/2))
private def innerPoly := mulCoeffs (anti smallPoly) (geomMajor 20 (-1/3) (1/3))
private def outerPoly := mulCoeffs (anti innerPoly) (geomMajor 18 (-1/4) (1/4))

private theorem base_major {w : ℝ} (hw : w ∈ Icc (-5/4:ℝ) (5/4)) :
    Real.log (9/4+w)/(13/4+w) ≤ eval basePoly w := by
  have hl := log_le_major 55 (-4/9) logC (x:=w) (C:=9/4) (R:=5/9)
    (by norm_num) logC_error (by
      rw [abs_le]
      push_cast
      constructor <;> linarith only [hw.1,hw.2]) (by norm_num) (by norm_num [eps])
  have hd := geom_le_major 38 (-4/13) (4/13) (x:=w) (R:=5/13)
    (by rw [abs_le]; push_cast; constructor <;> linarith only [hw.1,hw.2])
    (by norm_num) (by norm_num [eps])
  have hl' : Real.log (9/4+w) ≤ eval (logMajor 55 (-4/9) logC) w := by
    convert hl using 1
    congr 1
    push_cast
    ring
  have hd' : 1/(13/4+w) ≤ eval (geomMajor 38 (-4/13) (4/13)) w := by
    convert hd using 1
    push_cast
    have h : (13/4+w:ℝ) ≠ 0 := by linarith only [hw.1]
    have he : (1-(-4/13:ℝ)*w) = (4/13)*(13/4+w) := by ring
    rw [he]
    field_simp [h]
  have hlog : 0 ≤ Real.log (9/4+w) := Real.log_nonneg (by linarith only [hw.1])
  have hden : 0 ≤ (1/(13/4+w):ℝ) := one_div_nonneg.mpr (by linarith only [hw.1])
  rw [basePoly,eval_mul,div_eq_mul_inv,← one_div]
  exact mul_le_mul hl' hd' hden (hlog.trans hl')

private theorem small_major {x : ℝ} (hx : x ∈ Icc 0 (1/2:ℝ)) :
    Real.log (1+x)/(2+x) ≤ eval smallPoly x := by
  have hl := log_le_major 45 (-1) 0 (x:=x) (C:=1) (R:=1/2) (by norm_num)
    (by norm_num) (by rw [abs_le]; push_cast; constructor <;> linarith only [hx.1,hx.2])
    (by norm_num) (by norm_num [eps])
  have hd := geom_le_major 26 (-1/2) (1/2) (x:=x) (R:=1/4)
    (by rw [abs_le]; push_cast; constructor <;> linarith only [hx.1,hx.2])
    (by norm_num) (by norm_num [eps])
  have hl' : Real.log (1+x) ≤ eval (logMajor 45 (-1) 0) x := by
    convert hl using 1
    congr 1
    push_cast
    ring
  have hd' : 1/(2+x) ≤ eval (geomMajor 26 (-1/2) (1/2)) x := by
    convert hd using 1
    push_cast
    have h : (2+x:ℝ) ≠ 0 := by linarith only [hx.1]
    rw [show 1-(-1/2:ℝ)*x=(1/2)*(2+x) by ring]
    field_simp [h]
  have hlog : 0 ≤ Real.log (1+x) := Real.log_nonneg (by linarith only [hx.1])
  have hden : 0 ≤ (1/(2+x):ℝ) := one_div_nonneg.mpr (by linarith only [hx.1])
  rw [smallPoly,eval_mul,div_eq_mul_inv,← one_div]
  exact mul_le_mul hl' hd' hden (hlog.trans hl')

private theorem inv3_major {x : ℝ} (hx : x ∈ Icc 0 (1/2:ℝ)) :
    1/(3+x) ≤ eval (geomMajor 20 (-1/3) (1/3)) x := by
  have h := geom_le_major 20 (-1/3) (1/3) (x:=x) (R:=1/6)
    (by rw [abs_le]; push_cast; constructor <;> linarith only [hx.1,hx.2])
    (by norm_num) (by norm_num [eps])
  convert h using 1
  push_cast
  have hne : (3+x:ℝ) ≠ 0 := by linarith only [hx.1]
  rw [show 1-(-1/3:ℝ)*x=(1/3)*(3+x) by ring]
  field_simp [hne]

private theorem inv4_major {x : ℝ} (hx : x ∈ Icc 0 (1/2:ℝ)) :
    1/(4+x) ≤ eval (geomMajor 18 (-1/4) (1/4)) x := by
  have h := geom_le_major 18 (-1/4) (1/4) (x:=x) (R:=1/8)
    (by rw [abs_le]; push_cast; constructor <;> linarith only [hx.1,hx.2])
    (by norm_num) (by norm_num [eps])
  convert h using 1
  push_cast
  have hne : (4+x:ℝ) ≠ 0 := by linarith only [hx.1]
  rw [show 1-(-1/4:ℝ)*x=(1/4)*(4+x) by ring]
  field_simp [hne]

private def baseKernel (t : ℝ) := Real.log (t-2)/(t-1)

private theorem base_continuous {s : ℝ} (_hs : 3 ≤ s) :
    ContinuousOn baseKernel (Icc 3 s) := by
  unfold baseKernel
  apply ContinuousOn.div
  · apply ContinuousOn.log (continuous_id.sub continuous_const).continuousOn
    intro t ht
    change t-2 ≠ 0
    linarith only [ht.1]
  · exact (continuous_id.sub continuous_const).continuousOn
  · intro t ht
    change t-1 ≠ 0
    linarith only [ht.1]

private theorem base_integral_le {s : ℝ} (hs : s ∈ Icc 3 (11/2:ℝ)) :
    (∫ t in (3:ℝ)..s, baseKernel t) ≤
      eval (anti basePoly) (s-17/4)-eval (anti basePoly) (-5/4) := by
  have hb := (base_continuous hs.1).intervalIntegrable_of_Icc (μ:=volume) hs.1
  have hp : IntervalIntegrable (fun t => eval basePoly (t-17/4)) volume 3 s :=
    ((continuous_eval basePoly).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hs.1 hb hp (fun t ht => by
    have hw : t-17/4 ∈ Icc (-5/4:ℝ) (5/4) :=
      ⟨by linarith only [ht.1],by linarith only [ht.2,hs.2]⟩
    have hh := base_major hw
    unfold baseKernel
    convert hh using 1
    ring_nf)
  rw [intervalIntegral.integral_comp_sub_right,show (3:ℝ)-17/4 = -5/4 by norm_num,
    integral_eval_between] at h
  exact h

private theorem H_small_bound {x : ℝ} (hx : x ∈ Icc 0 (1/2:ℝ)) :
    1 ≤ H (3+x) ∧ H (3+x)-1 ≤ eval (anti smallPoly) x := by
  have h3 : (3:ℝ) ≤ 3+x := by linarith only [hx.1]
  have he := H_sub (x := 3) (by norm_num) h3
  rw [H_eq_one (s:=3) (by norm_num) (by norm_num)] at he
  have hkernel : (∫ t in (3:ℝ)..(3+x), lower (t-1)) =
      ∫ y in (0:ℝ)..x, Real.log (1+y)/(2+y) := by
    calc
      _ = ∫ t in (3:ℝ)..(3+x), Real.log (1+(t-3))/(2+(t-3)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le h3] at ht
        change lower (t-1) = _
        rw [lower_eq_log (s:=t-1) (by linarith only [ht.1]) (by linarith only [ht.2,hx.2])]
        congr 2
        all_goals ring
      _ = _ := by
        change (∫ t in (3:ℝ)..(3+x), (fun y : ℝ => Real.log (1+y)/(2+y)) (t-3)) = _
        have h := intervalIntegral.integral_comp_sub_right
          (fun y : ℝ => Real.log (1+y)/(2+y)) (a := (3:ℝ)) (b := 3+x) (3:ℝ)
        simpa only [sub_self,show 3+x-3=x by ring] using h
  rw [hkernel] at he
  have hf : ContinuousOn (fun y : ℝ => Real.log (1+y)/(2+y)) (Icc 0 x) := by
    apply ContinuousOn.div
    · apply ContinuousOn.log (continuous_const.add continuous_id).continuousOn
      intro y hy
      change 1+y ≠ 0
      linarith only [hy.1]
    · exact (continuous_const.add continuous_id).continuousOn
    · intro y hy
      change 2+y ≠ 0
      linarith only [hy.1]
  have hnonneg : 0 ≤ (∫ y in (0:ℝ)..x, Real.log (1+y)/(2+y)) :=
    intervalIntegral.integral_nonneg hx.1 (fun y hy => by
      exact div_nonneg (Real.log_nonneg (by linarith only [hy.1])) (by linarith only [hy.1]))
  have hu := intervalIntegral.integral_mono_on hx.1
    (hf.intervalIntegrable_of_Icc (μ:=volume) hx.1)
    ((continuous_eval smallPoly).intervalIntegrable (μ:=volume) 0 x)
    (fun y hy => small_major ⟨hy.1,hy.2.trans hx.2⟩)
  rw [integral_anti] at hu
  constructor <;> linarith only [he,hnonneg,hu]

private theorem small_anti_nonneg {x : ℝ} (hx : x ∈ Icc 0 (1/2:ℝ)) :
    0 ≤ eval (anti smallPoly) x := by
  have h := H_small_bound hx
  linarith only [h.1,h.2]

/-- Actual L on its next strip: the logarithmic part plus the integrated
upper correction. Both terms originate from the genuine delayed equation. -/
private theorem L_next_bound {y : ℝ} (hy : y ∈ Icc 0 (1/2:ℝ)) :
    L (4+y) ≤ Real.log (3+y)+eval (anti innerPoly) y := by
  have h4 : (4:ℝ) ≤ 4+y := by linarith only [hy.1]
  have he := L_sub_delayed (x:=4) (by norm_num) h4
  rw [L_eq_log (s:=4) (by norm_num) (by norm_num)] at he
  norm_num at he
  have h3 : (3:ℝ) ≤ 3+y := by linarith only [hy.1]
  have hH : ContinuousOn H (Icc 3 (3+y)) :=
    OriginalU2CoupledRecurrenceSourceOnly.continuousOn_H.mono fun _ ht => ht.1
  have hF : ContinuousOn (fun t : ℝ => H t/t) (Icc 3 (3+y)) :=
    hH.div continuousOn_id (fun t ht => by change t ≠ 0; linarith only [ht.1])
  have hG : ContinuousOn (fun t : ℝ => 1/t+eval innerPoly (t-3)) (Icc 3 (3+y)) :=
    (continuousOn_const.div continuousOn_id (fun t ht => by change t ≠ 0; linarith only [ht.1])).add
      ((continuous_eval innerPoly).comp (continuous_id.sub continuous_const)).continuousOn
  have hm := intervalIntegral.integral_mono_on h3
    (hF.intervalIntegrable_of_Icc (μ:=volume) h3)
    (hG.intervalIntegrable_of_Icc (μ:=volume) h3) (fun t ht => by
      have hx : t-3 ∈ Icc 0 (1/2:ℝ) :=
        ⟨by linarith only [ht.1],by linarith only [ht.2,hy.2]⟩
      have h := (H_small_bound hx).2
      rw [show 3+(t-3)=t by ring] at h
      have hp : 0 < t := by linarith only [ht.1]
      have hrec := inv3_major hx
      rw [show 3+(t-3)=t by ring] at hrec
      have hc := mul_le_mul_of_nonneg_left hrec (small_anti_nonneg hx)
      rw [innerPoly,eval_mul]
      have hh := div_le_div_of_nonneg_right h hp.le
      have eq : eval (anti smallPoly) (t-3)/t =
          eval (anti smallPoly) (t-3)*(1/t) := by ring
      rw [← eq] at hc
      rw [sub_div] at hh
      linarith only [hh,hc])
  have hi : IntervalIntegrable (fun t : ℝ => 1/t) volume 3 (3+y) :=
    (continuousOn_const.div continuousOn_id (fun t ht => by change t ≠ 0; linarith only [ht.1])).intervalIntegrable_of_Icc h3
  have hp : IntervalIntegrable (fun t => eval innerPoly (t-3)) volume 3 (3+y) :=
    ((continuous_eval innerPoly).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi hp, integral_one_div_of_pos (by norm_num) (by linarith only [hy.1]),
    intervalIntegral.integral_comp_sub_right,show (3:ℝ)-3=0 by ring,show 3+y-3=y by ring,
    integral_anti,Real.log_div (by linarith only [hy.1] : (3+y:ℝ)≠0) (by norm_num : (3:ℝ)≠0)] at hm
  have hbase : (∫ t in (3:ℝ)..(4+y-1), H t/t) =
      ∫ t in (3:ℝ)..(3+y), H t/t := by rw [show 4+y-1=3+y by ring]
  rw [hbase] at he
  linarith only [he,hm]

private theorem inner_anti_nonneg {y : ℝ} (hy : y ∈ Icc 0 (1/2:ℝ)) :
    0 ≤ eval (anti innerPoly) y := by
  rw [← integral_anti]
  apply intervalIntegral.integral_nonneg hy.1
  intro x hx
  have hx' : x ∈ Icc 0 (1/2:ℝ) := ⟨hx.1,hx.2.trans hy.2⟩
  rw [innerPoly,eval_mul]
  exact mul_nonneg (small_anti_nonneg hx')
    ((one_div_nonneg.mpr (by linarith only [hx.1] : (0:ℝ) ≤ 3+x)).trans (inv3_major hx'))

private theorem lower_next_bound {y : ℝ} (hy : y ∈ Icc 0 (1/2:ℝ)) :
    lower (4+y) ≤ Real.log (3+y)/(4+y)+eval outerPoly y := by
  have hp : 0 < (4+y:ℝ) := by linarith only [hy.1]
  have h := div_le_div_of_nonneg_right (L_next_bound hy) hp.le
  rw [L, mul_div_cancel_left₀ _ hp.ne',add_div] at h
  have hmul := mul_le_mul_of_nonneg_left (inv4_major hy) (inner_anti_nonneg hy)
  rw [outerPoly,eval_mul]
  apply h.trans
  have he : eval (anti innerPoly) y/(4+y) = eval (anti innerPoly) y*(1/(4+y)) := by ring
  rw [he]
  exact add_le_add_right hmul _

private def HMajor (s : ℝ) : ℝ :=
  1+eval (anti basePoly) (s-17/4)-eval (anti basePoly) (-5/4) +
    eval (anti outerPoly) (max 0 (s-5))

/-- Actual upper numerator bound through 5.5, including the complete next
delay correction. All ordinary U3/U4 endpoints lie in this range. -/
theorem H_le_HMajor {s : ℝ} (hs : s ∈ Icc 3 (11/2:ℝ)) :
    H s ≤ HMajor s := by
  have he := H_sub (x:=3) (by norm_num) hs.1
  rw [H_eq_one (s:=3) (by norm_num) (by norm_num)] at he
  have hb := base_integral_le hs
  by_cases h5 : s ≤ 5
  · have hi : (∫ t in (3:ℝ)..s, lower (t-1)) = ∫ t in (3:ℝ)..s, baseKernel t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hs.1] at ht
      change lower (t-1) = _
      rw [lower_eq_log (s:=t-1) (by linarith only [ht.1]) (by linarith only [ht.2,h5])]
      unfold baseKernel
      congr 2
      all_goals ring
    rw [hi] at he
    unfold HMajor
    rw [max_eq_left (by linarith only [h5]),show eval (anti outerPoly) 0 = 0 by simp [anti,eval],add_zero]
    linarith only [he,hb]
  · have h5' : (5:ℝ) ≤ s := (lt_of_not_ge h5).le
    have h35 : (3:ℝ) ≤ 5 := by norm_num
    have hf := (OriginalU2CoupledRecurrenceSourceOnly.shifted_factors_integrable
      (x:=3) (y:=5) (by norm_num) h35).2
    have hg := (OriginalU2CoupledRecurrenceSourceOnly.shifted_factors_integrable
      (x:=5) (y:=s) (by norm_num) h5').2
    have hbase0 := (base_continuous (s:=5) h35).intervalIntegrable_of_Icc (μ:=volume) h35
    have hbase1 := (base_continuous hs.1).mono
      (show Icc (5:ℝ) s ⊆ Icc 3 s from fun _ ht => ⟨h35.trans ht.1,ht.2⟩)
    have hbase1i := hbase1.intervalIntegrable_of_Icc (μ:=volume) h5'
    have houteri : IntervalIntegrable (fun t => eval outerPoly (t-5)) volume 5 s :=
      ((continuous_eval outerPoly).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
    have h0 : (∫ t in (3:ℝ)..5, lower (t-1)) = ∫ t in (3:ℝ)..5, baseKernel t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le h35] at ht
      change lower (t-1) = _
      rw [lower_eq_log (s:=t-1) (by linarith only [ht.1]) (by linarith only [ht.2])]
      unfold baseKernel
      congr 2
      all_goals ring
    have h1 := intervalIntegral.integral_mono_on h5' hg (hbase1i.add houteri) (fun t ht => by
      have hy : t-5 ∈ Icc 0 (1/2:ℝ) :=
        ⟨by linarith only [ht.1],by linarith only [ht.2,hs.2]⟩
      have hh := lower_next_bound hy
      change lower (t-1) ≤ baseKernel t + eval outerPoly (t-5)
      simpa only [baseKernel,show 4+(t-5)=t-1 by ring,show 3+(t-5)=t-2 by ring] using hh)
    have houtereq : (∫ t in (5:ℝ)..s, eval outerPoly (t-5)) =
        eval (anti outerPoly) (s-5) := by
      rw [intervalIntegral.integral_comp_sub_right,show (5:ℝ)-5=0 by ring,integral_anti]
    rw [intervalIntegral.integral_add hbase1i houteri,houtereq] at h1
    rw [← intervalIntegral.integral_add_adjacent_intervals hf hg,h0] at he
    rw [← intervalIntegral.integral_add_adjacent_intervals hbase0 hbase1i] at hb
    unfold HMajor
    rw [max_eq_right (by linarith only [h5'])]
    linarith only [he,hb,h1]

private def evalQ (cs : List ℚ) (x : ℚ) : ℚ :=
  match cs with
  | [] => 0
  | c::cs => c+x*evalQ cs x

private theorem evalQ_cast (cs : List ℚ) (x : ℚ) :
    (evalQ cs x:ℝ) = eval cs (x:ℝ) := by
  induction cs with
  | nil => simp [evalQ,eval]
  | cons c cs ih => simp only [evalQ,eval,Rat.cast_add,Rat.cast_mul,ih]

/-- Executable rational endpoint: evaluation uses only short polynomial lists. -/
def ordinaryUpperEndpoint (q : ℚ) : ℚ :=
  (1+evalQ (anti basePoly) (q-17/4)-evalQ (anti basePoly) (-5/4) +
    evalQ (anti outerPoly) (max 0 (q-5)))/q

/-- No stored numerical endpoint or table validity is a premise. -/
theorem upper_le_ordinaryUpperEndpoint (q : ℚ) (hq3 : 3 ≤ q) (hqhi : q ≤ 11/2) :
    upper (q:ℝ) ≤ (ordinaryUpperEndpoint q:ℝ) := by
  have h3 : (3:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq3
  have hhi : (q:ℝ) ≤ 11/2 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hqhi
  have hp : (0:ℝ) < (q:ℝ) := by linarith
  have hh := H_le_HMajor ⟨h3,hhi⟩
  have hcast : (ordinaryUpperEndpoint q:ℝ) = HMajor (q:ℝ)/(q:ℝ) := by
    unfold ordinaryUpperEndpoint HMajor
    push_cast
    simp only [evalQ_cast, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat]
  rw [hcast]
  have hv := div_le_div_of_nonneg_right hh hp.le
  simpa only [H,mul_div_cancel_left₀ _ hp.ne'] using hv

end
end ImbalancedChen.Part5UpperTables.OriginalU34
