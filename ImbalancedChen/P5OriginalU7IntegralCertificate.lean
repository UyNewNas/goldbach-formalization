import ImbalancedChen.P5OriginalU7OneDimensional
import ImbalancedChen.P2ContinuousSieveRational
import ImbalancedChen.P5OriginalKFeedbackBudget

/-! Scalar polynomial certificate for the two exact U7 pieces.
The small coefficient lists are evaluated and integrated in exact rationals.
The original endpoints and original K feedback are retained. -/
namespace ImbalancedChen.P5OriginalU7IntegralCertificate

open Set MeasureTheory
open scoped BigOperators
open P5OriginalU7OneDimensional
open P2ContinuousSieveRational (logLower logUpper log_bounds)
open P5OriginalCoefficientArithmetic (K0 savedU7 lowerU7AtK0)

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

private def eval : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c::cs, x => (c:ℝ)+x*eval cs x

private def addCoeffs : List ℚ → List ℚ → List ℚ
  | [], bs => bs
  | as, [] => as
  | a::as, b::bs => (a+b)::addCoeffs as bs

private def scaleCoeffs (a : ℚ) (cs : List ℚ) : List ℚ := cs.map (a*·)

private def mulCoeffs : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a::as, bs => addCoeffs (scaleCoeffs a bs) (0::mulCoeffs as bs)

private theorem eval_add (as bs : List ℚ) (x : ℝ) :
    eval (addCoeffs as bs) x = eval as x + eval bs x := by
  induction as generalizing bs with
  | nil => simp [addCoeffs,eval]
  | cons a as ih =>
    cases bs with
    | nil => simp [addCoeffs,eval]
    | cons b bs =>
      simp only [addCoeffs,eval,Rat.cast_add,ih]
      ring

private theorem eval_scale (a : ℚ) (cs : List ℚ) (x : ℝ) :
    eval (scaleCoeffs a cs) x = (a:ℝ)*eval cs x := by
  induction cs with
  | nil => simp [scaleCoeffs,eval]
  | cons c cs ih =>
    simp only [scaleCoeffs,List.map_cons,eval,Rat.cast_mul] at ih ⊢
    rw [ih]
    ring

private theorem eval_mul (as bs : List ℚ) (x : ℝ) :
    eval (mulCoeffs as bs) x = eval as x * eval bs x := by
  induction as with
  | nil => simp [mulCoeffs,eval]
  | cons a as ih =>
    simp only [mulCoeffs,eval_add,eval_scale,eval,Rat.cast_zero,zero_add,ih]
    ring

private theorem eval_append (as bs : List ℚ) (x : ℝ) :
    eval (as++bs) x = eval as x + x^as.length*eval bs x := by
  induction as with
  | nil => simp [eval]
  | cons a as ih =>
    simp only [List.cons_append,eval,ih,List.length_cons,pow_succ]
    ring

private def coeffList (n : ℕ) (f : ℕ → ℚ) := (List.range n).map f

private theorem eval_range (n : ℕ) (f : ℕ → ℚ) (x : ℝ) :
    eval (coeffList n f) x = ∑ i ∈ Finset.range n, (f i:ℝ)*x^i := by
  induction n with
  | zero => simp [coeffList,eval]
  | succ n ih =>
    simp only [coeffList,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      eval_append,eval,List.length_map,List.length_range,Finset.sum_range_succ]
    change eval (coeffList n f) x + x^n*((f n:ℝ)+x*0) = _
    rw [ih]
    ring

private theorem continuous_eval (cs : List ℚ) : Continuous (eval cs) := by
  induction cs with
  | nil => exact continuous_const
  | cons c cs ih => exact continuous_const.add (continuous_id.mul ih)

private def primitive (b : ℚ) (k : ℕ) : List ℚ → ℚ
  | [] => 0
  | c::cs => c*b^(k+1)/(k+1)+primitive b (k+1) cs

private theorem integral_eval (b : ℚ) (k : ℕ) (cs : List ℚ) :
    (∫ x in (0:ℝ)..(b:ℝ), x^k*eval cs x) = (primitive b k cs:ℝ) := by
  induction cs generalizing k with
  | nil => simp [eval,primitive]
  | cons c cs ih =>
    calc
      _ = ∫ x in (0:ℝ)..(b:ℝ), (c:ℝ)*x^k+x^(k+1)*eval cs x := by
        apply intervalIntegral.integral_congr
        intro x _
        simp only [eval,pow_succ]
        ring
      _ = (∫ x in (0:ℝ)..(b:ℝ), (c:ℝ)*x^k) +
          ∫ x in (0:ℝ)..(b:ℝ), x^(k+1)*eval cs x := by
        apply intervalIntegral.integral_add
        · exact (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _
        · exact ((continuous_id.pow (k+1)).mul (continuous_eval cs)).intervalIntegrable _ _
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, ih]
        simp [primitive,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_pow]
        ring

private def logCoeffs (n : ℕ) (r L : ℚ) :=
  L :: coeffList n (fun i => -(r^(i+1)/(i+1)))
private def geomCoeffs (n : ℕ) (r c : ℚ) :=
  coeffList n (fun i => c*r^i)

private theorem eval_log (n : ℕ) (r L : ℚ) (x : ℝ) :
    eval (logCoeffs n r L) x =
      (L:ℝ) - ∑ i ∈ Finset.range n, ((r:ℝ)*x)^(i+1)/(i+1) := by
  simp only [logCoeffs,eval,eval_range,Finset.mul_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  rw [mul_pow,pow_succ x]
  ring

private theorem eval_geom (n : ℕ) (r c : ℚ) (x : ℝ) :
    eval (geomCoeffs n r c) x = (c:ℝ)*∑ i ∈ Finset.range n, ((r:ℝ)*x)^i := by
  simp only [geomCoeffs,eval_range,Finset.mul_sum,Rat.cast_mul,Rat.cast_pow,mul_pow]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem log_tail (n : ℕ) {z R : ℝ} (hz : |z| ≤ R) (hR : R < 1) :
    |Real.log (1-z)+(∑ i ∈ Finset.range n, z^(i+1)/(i+1))| ≤ R^(n+1)/(1-R) := by
  have hz1 := hz.trans_lt hR
  have h := Real.abs_log_sub_add_sum_range_le hz1 n
  rw [add_comm] at h
  refine h.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg z) hz _) (by linarith : 0 ≤ 1-|z|)).trans ?_)
  exact div_le_div_of_nonneg_left (pow_nonneg ((abs_nonneg z).trans hz) _) (sub_pos.mpr hR) (by linarith)

private theorem geom_tail (n : ℕ) {z R : ℝ} (hz : |z| ≤ R) (hR : R < 1) :
    |1/(1-z)-∑ i ∈ Finset.range n, z^i| ≤ R^n/(1-R) := by
  have hz1 := (le_abs_self z).trans_lt (hz.trans_lt hR)
  have hp : 0 < 1-z := sub_pos.mpr hz1
  have he : 1/(1-z)-∑ i ∈ Finset.range n, z^i = z^n/(1-z) := by
    rw [geom_sum_eq (ne_of_lt hz1)]
    field_simp [hp.ne', show z-1 ≠ 0 by linarith]
    ring
  rw [he,abs_div,abs_pow,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg z) hz _) hp.le).trans ?_
  exact div_le_div_of_nonneg_left (pow_nonneg ((abs_nonneg z).trans hz) _) (sub_pos.mpr hR)
    (by linarith only [le_abs_self z,hz])

private theorem log_approx_error (n : ℕ) (r L : ℚ) {x C R : ℝ}
    (hC : 0 < C) (hL : |Real.log C-(L:ℝ)| ≤ 1/10^15)
    (hz : |(r:ℝ)*x| ≤ R) (hR : R < 1) :
    |Real.log (C*(1-(r:ℝ)*x))-eval (logCoeffs n r L) x| ≤
      1/10^15 + R^(n+1)/(1-R) := by
  have hp : 0 < 1-(r:ℝ)*x := by linarith only [le_abs_self ((r:ℝ)*x),hz,hR]
  rw [Real.log_mul hC.ne' hp.ne',eval_log]
  have he : Real.log C + Real.log (1-(r:ℝ)*x) -
      ((L:ℝ)-∑ i ∈ Finset.range n, ((r:ℝ)*x)^(i+1)/(i+1)) =
      (Real.log C-(L:ℝ))+
        (Real.log (1-(r:ℝ)*x)+∑ i ∈ Finset.range n, ((r:ℝ)*x)^(i+1)/(i+1)) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hL (log_tail n hz hR))

private theorem geom_approx_error (n : ℕ) (r c : ℚ) {x R : ℝ}
    (hz : |(r:ℝ)*x| ≤ R) (hR : R < 1) :
    |(c:ℝ)/(1-(r:ℝ)*x)-eval (geomCoeffs n r c) x| ≤ |(c:ℝ)| * (R^n/(1-R)) := by
  rw [eval_geom, div_eq_mul_inv, ← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [one_div] using geom_tail n hz hR

private theorem product_error (a b c d : ℝ) :
    |a*b-c*d| ≤ |a-c| * |b|+|c| * |b-d| := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  simpa only [abs_mul] using abs_add_le ((a-c)*b) (c*(b-d))

private theorem approx_bound {a b : ℝ} (h : |a-b| ≤ 1/10^13) (ha : |a| ≤ 1) : |b| ≤ 2 := by
  calc
    |b| = |(b-a)+a| := by congr 1; ring
    _ ≤ |b-a|+|a| := abs_add_le _ _
    _ ≤ 2 := by rw [abs_sub_comm]; linarith

private def L1 : ℚ := 4815888035809651/10000000000000000
private def L2 : ℚ := 761236954728007/10000000000000000

private theorem logC1 : |Real.log (191/118:ℝ)-(L1:ℝ)| ≤ 1/10^15 := by
  have h := log_bounds 20 (309/118:ℚ) (by norm_num)
  have hl : L1 ≤ logLower 20 (309/118:ℚ) := by decide_cbv
  have hu : logUpper 20 (309/118:ℚ) ≤ L1+1/10^15 := by decide_cbv
  have hlR : (L1:ℝ) ≤ (logLower 20 (309/118:ℚ):ℝ) := by exact_mod_cast hl
  have huR : (logUpper 20 (309/118:ℚ):ℝ) ≤ (L1:ℝ)+1/10^15 := by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hu
  norm_num at h
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,hlR,huR]

private theorem logC2 : |Real.log (191/177:ℝ)-(L2:ℝ)| ≤ 1/10^15 := by
  have h := log_bounds 20 (368/177:ℚ) (by norm_num)
  have hl : L2 ≤ logLower 20 (368/177:ℚ) := by decide_cbv
  have hu : logUpper 20 (368/177:ℚ) ≤ L2+1/10^15 := by decide_cbv
  have hlR : (L2:ℝ) ≤ (logLower 20 (368/177:ℚ):ℝ) := by exact_mod_cast hl
  have huR : (logUpper 20 (368/177:ℚ):ℝ) ≤ (L2:ℝ)+1/10^15 := by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hu
  norm_num at h
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,hlR,huR]

private def mainLog := logCoeffs 35 1 L1
private def mainDen := addCoeffs (geomCoeffs 36 1 1) (geomCoeffs 36 (-1) 1)
private def mainPoly := mulCoeffs mainLog mainDen

private def corrLog1 := logCoeffs 18 (3/2) L2
private def corrLog2 := addCoeffs (logCoeffs 18 (-3) 0) (scaleCoeffs (-1) (logCoeffs 18 (3/2) 0))
private def corrDen := addCoeffs (geomCoeffs 16 (3/2) (3/2)) (geomCoeffs 16 (-3/4) (3/4))
private def corrPoly := mulCoeffs (mulCoeffs corrLog1 corrLog2) corrDen

private theorem log_bound {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : |Real.log x| ≤ 1 := by
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)

private theorem main_error {w : ℝ} (hw : w ∈ Icc 0 (73/191:ℝ)) :
    |baseKernel w-eval mainPoly w| ≤ 1/10^13 := by
  have hz : |w| ≤ 2/5 := by rw [abs_of_nonneg hw.1]; linarith only [hw.2]
  have hl := log_approx_error 35 1 L1 (x:=w) (C:=191/118) (R:=2/5)
    (by norm_num) logC1 (by simpa using hz) (by norm_num)
  have hl' : |Real.log ((191/118)*(1-w))-eval mainLog w| ≤ 1/10^14 := by
    apply (show _ ≤ _ from by simpa only [mainLog,Rat.cast_one,one_mul] using hl).trans
    norm_num
  have hq : 0 ≤ w := hw.1
  have hpos : 0 < 1-w := by linarith only [hw.2]
  have hpos' : 0 < 1+w := by linarith only [hw.1]
  have hden : (2/(1-w^2):ℝ) = 1/(1-w)+1/(1+w) := by
    rw [show 1-w^2=(1-w)*(1+w) by ring]
    field_simp [hpos.ne',hpos'.ne']
    ring
  have hD1 := geom_approx_error 36 1 1 (x:=w) (R:=2/5) (by simpa using hz) (by norm_num)
  have hD2 := geom_approx_error 36 (-1) 1 (x:=w) (R:=2/5) (by simpa using hz) (by norm_num)
  have hD : |(2/(1-w^2):ℝ)-eval mainDen w| ≤ 2/10^14 := by
    rw [hden,mainDen,eval_add]
    rw [show 1/(1-w)+1/(1+w)-(eval (geomCoeffs 36 1 1) w+
        eval (geomCoeffs 36 (-1) 1) w) =
      (1/(1-w)-eval (geomCoeffs 36 1 1) w)+(1/(1+w)-eval (geomCoeffs 36 (-1) 1) w) by ring]
    apply (abs_add_le _ _).trans
    have ha : |1/(1-w)-eval (geomCoeffs 36 1 1) w| ≤ 1/10^14 := by
      apply (show _ ≤ _ from by simpa using hD1).trans
      norm_num
    have hb : |1/(1+w)-eval (geomCoeffs 36 (-1) 1) w| ≤ 1/10^14 := by
      apply (show _ ≤ _ from by simpa [sub_eq_add_neg] using hD2).trans
      norm_num
    linarith only [ha,hb]
  have hLog : |Real.log ((191/118)*(1-w))| ≤ 1 :=
    log_bound (by linarith only [hw.2]) (by linarith only [hw.1])
  have ha := approx_bound (hl'.trans (by norm_num)) hLog
  have hDen : |(2/(1-w^2):ℝ)| ≤ 3 := by
    have hs := pow_le_pow_left₀ hw.1 (show w ≤ 2/5 by linarith only [hw.2]) 2
    have hp : 0 < 1-w^2 := by linarith only [hs]
    rw [abs_of_nonneg (div_nonneg (by norm_num) hp.le)]
    apply (div_le_iff₀ hp).mpr
    linarith only [hs]
  rw [mainPoly,eval_mul,baseKernel]
  rw [show 2*Real.log ((191/118)*(1-w))/(1-w^2) =
      Real.log ((191/118)*(1-w))*(2/(1-w^2)) by ring]
  refine (product_error _ _ _ _).trans ?_
  have h1 := mul_le_mul hl' hDen (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/10^14)
  have h2 := mul_le_mul ha hD (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  linarith only [h1,h2]

private theorem corr_error {z : ℝ} (hz : z ∈ Icc 0 (28/573:ℝ)) :
    |correctionKernel z-eval corrPoly z| ≤ 1/10^13 := by
  let A := Real.log ((191/177)*(1-(3/2)*z))
  let B := Real.log ((1+3*z)/(1-(3/2)*z))
  let D := 1/(2/3-z)+1/(4/3+z)
  have hsmall : |(3/2:ℝ)*z| ≤ 3/40 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hz.1)]
    linarith only [hz.2]
  have hbig : |(-3:ℝ)*z| ≤ 3/20 := by
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hz.1)]
    linarith only [hz.2]
  have hquarter : |(-3/4:ℝ)*z| ≤ 3/40 := by
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hz.1)]
    linarith only [hz.2]
  have ha0 := log_approx_error 18 (3/2) L2 (x:=z) (C:=191/177) (R:=3/40)
    (by norm_num) logC2 (by simpa using hsmall) (by norm_num)
  have ha : |A-eval corrLog1 z| ≤ 2/10^15 := by
    apply (show _ ≤ _ from by simpa [A,corrLog1] using ha0).trans
    norm_num
  have hpos1 : 0 < (1+3*z:ℝ) := by linarith only [hz.1]
  have hpos2 : 0 < (1-(3/2)*z:ℝ) := by linarith only [hz.2]
  have hb1 := log_tail 18 hbig (by norm_num)
  have hb2 := log_tail 18 hsmall (by norm_num)
  have hb : |B-eval corrLog2 z| ≤ 1/10^15 := by
    change |Real.log ((1+3*z)/(1-(3/2)*z))-eval corrLog2 z| ≤ _
    rw [Real.log_div hpos1.ne' hpos2.ne',corrLog2,eval_add,eval_scale,eval_log,eval_log]
    push_cast
    have he : Real.log (1+3*z)-Real.log (1-3/2*z)-
        ((0-∑ i ∈ Finset.range 18, ((-3:ℝ)*z)^(i+1)/(i+1))+
          (-1)*(0-∑ i ∈ Finset.range 18, ((3/2:ℝ)*z)^(i+1)/(i+1))) =
        (Real.log (1-(-3)*z)+∑ i ∈ Finset.range 18, ((-3:ℝ)*z)^(i+1)/(i+1))-
          (Real.log (1-3/2*z)+∑ i ∈ Finset.range 18, ((3/2:ℝ)*z)^(i+1)/(i+1)) := by
      rw [show 1-(-3:ℝ)*z=1+3*z by ring]
      ring
    rw [he]
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith only [hb1,hb2]
  have hd1 := geom_approx_error 16 (3/2) (3/2) (x:=z) (R:=3/40) (by simpa using hsmall) (by norm_num)
  have hd2 := geom_approx_error 16 (-3/4) (3/4) (x:=z) (R:=3/40) (by simpa using hquarter) (by norm_num)
  have hD : |D-eval corrDen z| ≤ 1/10^15 := by
    have h1 : (1/(2/3-z):ℝ) = (3/2)/(1-(3/2)*z) := by
      rw [show 1-(3/2:ℝ)*z=(3/2)*(2/3-z) by ring]
      field_simp
    have h2 : (1/(4/3+z):ℝ) = (3/4)/(1-(-3/4)*z) := by
      rw [show 1-(-3/4:ℝ)*z=(3/4)*(4/3+z) by ring]
      field_simp
    change |(1/(2/3-z)+1/(4/3+z):ℝ)-eval corrDen z| ≤ _
    rw [corrDen,eval_add,h1,h2]
    rw [show (3/2)/(1-(3/2)*z)+(3/4)/(1-(-3/4)*z) -
        (eval (geomCoeffs 16 (3/2) (3/2)) z+eval (geomCoeffs 16 (-3/4) (3/4)) z) =
      ((3/2)/(1-(3/2)*z)-eval (geomCoeffs 16 (3/2) (3/2)) z)+
      ((3/4)/(1-(-3/4)*z)-eval (geomCoeffs 16 (-3/4) (3/4)) z) by ring]
    apply (abs_add_le _ _).trans
    rw [show (1-(-3/4:ℝ)*z) = 1+3/4*z by ring]
    norm_num at hd1 hd2
    linarith only [hd1,hd2]
  have hA : |A| ≤ 1 := log_bound (by linarith only [hz.2]) (by linarith only [hz.1])
  have hB : |B| ≤ 1 := by
    apply log_bound
    · apply (le_div_iff₀ hpos2).mpr; linarith only [hz.1]
    · apply (div_le_iff₀ hpos2).mpr; linarith only [hz.2]
  have ha' := approx_bound (ha.trans (by norm_num)) hA
  have hb' := approx_bound (hb.trans (by norm_num)) hB
  have hd' : |D| ≤ 3 := by
    have h1 : 0 < (2/3-z:ℝ) := by linarith only [hz.2]
    have h2 : 0 < (4/3+z:ℝ) := by linarith only [hz.1]
    change |(1/(2/3-z)+1/(4/3+z):ℝ)| ≤ 3
    rw [abs_of_nonneg (add_nonneg (one_div_nonneg.mpr h1.le) (one_div_nonneg.mpr h2.le))]
    have h3 : (1/(2/3-z):ℝ) ≤ 2 := by apply (div_le_iff₀ h1).mpr; linarith only [hz.2]
    have h4 : (1/(4/3+z):ℝ) ≤ 1 := by apply (div_le_iff₀ h2).mpr; linarith only [hz.1]
    linarith only [h3,h4]
  have hp : |A*B-eval corrLog1 z*eval corrLog2 z| ≤ 4/10^15 := by
    apply (product_error _ _ _ _).trans
    have h1 := mul_le_mul ha hB (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2/10^15)
    have h2 := mul_le_mul ha' hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    linarith only [h1,h2]
  have hprod : |eval corrLog1 z*eval corrLog2 z| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul ha' hb' (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)
  have he : correctionKernel z = A*B*D := by
    unfold correctionKernel baseKernel
    rw [show (191/118)*(1-(1/3+z)) = (191/177)*(1-(3/2)*z) by ring,
      show 2*(1/3+z)/(1-(1/3+z))=(1+3*z)/(1-(3/2)*z) by
        rw [show 2*(1/3+z)=(2/3)*(1+3*z) by ring,
          show 1-(1/3+z)=(2/3)*(1-(3/2)*z) by ring]
        field_simp [hpos2.ne'],
      show 1-(1/3+z)^2=(2/3-z)*(4/3+z) by ring]
    have h1 : (2/3-z:ℝ) ≠ 0 := by linarith only [hz.2]
    have h2 : (4/3+z:ℝ) ≠ 0 := by linarith only [hz.1]
    have hfrac (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hs : a+b=2) :
        2/(a*b) = 1/a+1/b := by
      field_simp [ha,hb]
      linarith
    have hde : (2/((2/3-z)*(4/3+z)):ℝ) = 1/(2/3-z)+1/(4/3+z) :=
      hfrac _ _ h1 h2 (by ring)
    change 2*A/((2/3-z)*(4/3+z))*B = A*B*D
    rw [show 2*A/((2/3-z)*(4/3+z)) = A*(2/((2/3-z)*(4/3+z))) by ring, hde]
    change A*D*B = A*B*D
    ring
  rw [he,corrPoly,eval_mul,eval_mul]
  apply (product_error _ _ _ _).trans
  have h1 := mul_le_mul hp hd' (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4/10^15)
  have h2 := mul_le_mul hprod hD (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
  linarith only [h1,h2]

private theorem base_continuous :
    ContinuousOn baseKernel (Icc 0 (73/191:ℝ)) := by
  unfold baseKernel
  apply ContinuousOn.div
  · apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.log
    · fun_prop
    · intro w hw
      change (191/118)*(1-w) ≠ 0
      intro h
      linarith only [hw.2,h]
  · fun_prop
  · intro w hw
    change 1-w^2 ≠ 0
    rw [show 1-w^2 = (1-w)*(1+w) by ring]
    exact mul_ne_zero (by linarith only [hw.2]) (by linarith only [hw.1])

private theorem correction_continuous :
    ContinuousOn correctionKernel (Icc 0 (28/573:ℝ)) := by
  unfold correctionKernel
  have hbase : ContinuousOn (fun z : ℝ => baseKernel (1/3+z)) (Icc 0 (28/573:ℝ)) :=
    base_continuous.comp (continuous_const.add continuous_id).continuousOn (by
      intro z hz
      exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩)
  apply hbase.mul
  apply ContinuousOn.log
  · apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro z hz
      change 1-(1/3+z) ≠ 0
      linarith only [hz.2]
  · intro z hz
    exact div_ne_zero (by linarith only [hz.1]) (by linarith only [hz.2])

private theorem integral_poly_error {f : ℝ → ℝ} {cs : List ℚ} {b : ℚ}
    (hb : 0 ≤ b) (hf : ContinuousOn f (Icc 0 (b:ℝ)))
    (hp : ∀ x ∈ Icc 0 (b:ℝ), |f x-eval cs x| ≤ 1/10^13) :
    |(∫ x in (0:ℝ)..(b:ℝ), f x)-(primitive b 0 cs:ℝ)| ≤
      (b:ℝ)*(1/10^13) := by
  have hbR : (0:ℝ) ≤ b := by exact_mod_cast hb
  have hF := hf.intervalIntegrable_of_Icc (μ := volume) hbR
  have hP := (continuous_eval cs).intervalIntegrable (μ := volume) 0 (b:ℝ)
  have he := integral_eval b 0 cs
  simp only [pow_zero,one_mul] at he
  rw [← he, ← intervalIntegral.integral_sub hF hP]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := (b:ℝ)) (C := (1/10^13:ℝ))
    (f := fun x => f x-eval cs x) (by
      intro x hx
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le hbR] at hx
      exact hp x ⟨hx.1.le,hx.2⟩)
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hbR,mul_comm] using h

private def rationalIntegral : ℚ :=
  primitive (73/191) 0 mainPoly + primitive (28/573) 0 corrPoly

/-- Total error of the actual U7 scalar integral is below one unit in
10^13, including the second Buchstab branch. -/
theorem integral_enclosure :
    |p5U7OriginalOmegaIntegral 1-(rationalIntegral:ℝ)| ≤ 1/10^13 := by
  have h1 := integral_poly_error (b:=73/191) (cs:=mainPoly) (by norm_num)
    (by simpa using base_continuous) (by
      intro w hw
      exact main_error (by simpa using hw))
  have h2 := integral_poly_error (b:=28/573) (cs:=corrPoly) (by norm_num)
    (by simpa using correction_continuous) (by
      intro z hz
      exact corr_error (by simpa using hz))
  rw [split_integral,rationalIntegral,Rat.cast_add]
  rw [show (∫ w in (0:ℝ)..(73/191:ℝ),baseKernel w) +
      (∫ z in (0:ℝ)..(28/573:ℝ),correctionKernel z) -
      ((primitive (73/191) 0 mainPoly:ℝ)+(primitive (28/573) 0 corrPoly:ℝ)) =
      ((∫ w in (0:ℝ)..(73/191:ℝ),baseKernel w)-(primitive (73/191) 0 mainPoly:ℝ)) +
      ((∫ z in (0:ℝ)..(28/573:ℝ),correctionKernel z)-(primitive (28/573) 0 corrPoly:ℝ)) by ring]
  apply (abs_add_le _ _).trans
  norm_num at h1 h2
  linarith only [h1,h2]

set_option cbv.maxSteps 5000000 in
private theorem main_exact :
    primitive (73/191) 0 mainPoly = 426497185616802533517563721409614192529811801967524383390282299337499444141802288526580886073724049408610967361517053402672033568536336513585956426600411009460264969321704147623637107191272668993330391480658257/2087821282370499766710744821566351503697547378728719009946702611047275205038952382898343928495028828989792230857888760007261390105144508134190850419016017725759373112667437534095975086332611246593750000000000000 := by
  decide_cbv

set_option cbv.maxSteps 5000000 in
private theorem correction_exact :
    primitive (28/573) 0 corrPoly = 100347684062608511889939925561500043570725375460326198960210682537115835346185479450423675606360462206414681993677249399729854423525793114349505531717779/320233134525595533643918943774619848933314099883759010389966628111788137546929812267683445055671745098974025796638242115256305166390476459531250000000000000 := by
  decide_cbv

private theorem rationalIntegral_exact :
    rationalIntegral = 96052472290180396051770161744950298706493012762827262994061244708676502682360589631845540620987915133694087960415169934943966152501930092799817989210648355182149234928416351188252328332276821069235358910444850105379/469483152213448356290828411163571546757708235186280221969190149389673157169096624961393353340855895202862104472436300740932850639468582682865161056598084365947195833412745009698326677725898459493420078125000000000000 := by
  rw [rationalIntegral,main_exact,correction_exact]
  norm_num

/-- Both original independent U7 endpoint premises are discharged. -/
theorem original_integral_endpoints :
    p5U7OriginalOmegaIntegral 1 ≤ savedU7/K0 ∧
      lowerU7AtK0/K0 ≤ p5U7OriginalOmegaIntegral 1 := by
  have hL : (7183180737282426411788973366247539/5192296858534827628530496329220096/
      (67619/10000):ℚ) ≤ rationalIntegral-1/10000000000000 := by
    rw [rationalIntegral_exact]
    norm_num
  have hU : rationalIntegral+1/10000000000000 ≤
      (1672464594622060236183097/1208925819614629174706176/(67619/10000):ℚ) := by
    rw [rationalIntegral_exact]
    norm_num
  have hLR : lowerU7AtK0/K0 ≤ (rationalIntegral:ℝ)-1/10000000000000 := by
    unfold lowerU7AtK0 K0
    simpa only [Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr hL
  have hUR : (rationalIntegral:ℝ)+1/10000000000000 ≤ savedU7/K0 := by
    unfold savedU7 K0
    simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr hU
  have he := abs_le.mp integral_enclosure
  norm_num at he
  constructor <;> linarith only [hLR,hUR,he.1,he.2]

end
end ImbalancedChen.P5OriginalU7IntegralCertificate
