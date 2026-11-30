import ImbalancedChen.P2NegativeDomainCover
import ImbalancedChen.CurrentChenUpsilon9HarmonicIntegral
import ImbalancedChen.P2ContinuousSieveRational
import ImbalancedChen.P5OriginalKFeedbackBudget

/-! Sharp rational certificate for the original U8 integral (F060/F083).
The actual log-integral dictionary is reused. A finite Taylor/geometry
expansion about the midpoint gives both original saved endpoints.
No approximation to the arithmetic source or signed PP is asserted. -/
namespace ImbalancedChen.P5OriginalU8IntegralCertificate

open Set MeasureTheory
open scoped BigOperators
open P2ContinuousSieveRational (logLower logUpper log_bounds)
open P5OriginalCoefficientArithmetic (K0 savedU8 lowerU8AtK0)

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

private def L0 : ℚ := 318381001201051 / 1000000000000000

set_option cbv.maxSteps 5000000 in
private theorem logConstant_error :
    |Real.log (13749 / 10000 : ℝ) - (L0 : ℝ)| ≤ 1 / 1000000000000000 := by
  have h := log_bounds 20 (23749 / 10000 : ℚ) (by norm_num)
  have hl : L0 ≤ logLower 20 (23749 / 10000 : ℚ) := by decide_cbv
  have hu : logUpper 20 (23749 / 10000 : ℚ) ≤ L0 + 1 / 1000000000000000 := by decide_cbv
  have hlR : (L0 : ℝ) ≤ (logLower 20 (23749 / 10000 : ℚ) : ℝ) := by exact_mod_cast hl
  have huR : (logUpper 20 (23749 / 10000 : ℚ) : ℝ) ≤
      (L0 : ℝ) + 1 / 1000000000000000 := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hu
  norm_num at h
  rw [abs_le]
  constructor <;> linarith only [h.1, h.2, hlR, huR]

private theorem geom_error {z : ℝ} (hz : |z| ≤ 3 / 5) :
    |1 / (1-z) - ∑ j ∈ Finset.range 48, z^j| ≤ 6 / 100000000000 := by
  have hz1 : z < 1 := lt_of_le_of_lt ((le_abs_self z).trans hz) (by norm_num)
  have hpos : 0 < 1-z := sub_pos.mpr hz1
  have he : 1 / (1-z) - ∑ j ∈ Finset.range 48, z^j = z^48 / (1-z) := by
    rw [geom_sum_eq (ne_of_lt hz1)]
    field_simp [hpos.ne', show z - 1 ≠ 0 by linarith]
    ring
  rw [he, abs_div, abs_pow, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  have hp := pow_le_pow_left₀ (abs_nonneg z) hz 48
  have hden : 2/5 ≤ 1-z := by linarith only [le_abs_self z,hz]
  calc
    |z|^48 ≤ (3/5 : ℝ)^48 := hp
    _ ≤ (6/100000000000 : ℝ)*(2/5) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by norm_num)

private def trueLog (u : ℝ) : ℝ := Real.log ((4583/10000+u)/(1/3))
private def trueDen (u : ℝ) : ℝ := 1/(6251/30000-u) + 1/(23749/30000+u)

private def logApprox (u : ℝ) : ℝ :=
  (L0 : ℝ) - ∑ i ∈ Finset.range 22, (-u/(4583/10000))^(i+1)/(i+1)

private def denApprox (u : ℝ) : ℝ :=
  (∑ j ∈ Finset.range 48, (u/(6251/30000))^j)/(6251/30000) +
  (∑ j ∈ Finset.range 48, (-u/(23749/30000))^j)/(23749/30000)

private theorem log_error {u : ℝ} (hu : u ∈ Icc (-3749/30000 : ℝ) (3749/30000 : ℝ)) :
    |trueLog u-logApprox u| ≤ 3/10000000000000 := by
  have ht : |(-u/(4583/10000) : ℝ)| ≤ 7/25 := by
    rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2]
  have ht1 : |(-u/(4583/10000) : ℝ)| < 1 := ht.trans_lt (by norm_num)
  have htail := Real.abs_log_sub_add_sum_range_le ht1 22
  have hpow := pow_le_pow_left₀ (abs_nonneg (-u/(4583/10000) : ℝ)) ht 23
  have htail' : |(∑ i ∈ Finset.range 22, (-u/(4583/10000))^(i+1)/(i+1)) +
      Real.log (1-(-u/(4583/10000)))| ≤ (28/100000000000000 : ℝ) := by
    apply htail.trans
    apply (div_le_iff₀ (sub_pos.mpr ht1)).mpr
    calc
      _ ≤ (7/25 : ℝ)^23 := hpow
      _ ≤ (28/100000000000000 : ℝ)*(18/25) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [ht]) (by norm_num)
  have he : trueLog u = Real.log (13749/10000 : ℝ) + Real.log (1-(-u/(4583/10000))) := by
    unfold trueLog
    rw [← Real.log_mul (by norm_num : (13749/10000 : ℝ) ≠ 0)
      (by linarith only [hu.1] : (1-(-u/(4583/10000)) : ℝ) ≠ 0)]
    congr 1
    ring
  rw [he, logApprox]
  have ha := abs_le.mp logConstant_error
  have hb := abs_le.mp htail'
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

private theorem den_error {u : ℝ} (hu : u ∈ Icc (-3749/30000 : ℝ) (3749/30000 : ℝ)) :
    |trueDen u-denApprox u| ≤ 4/10000000000 := by
  have hz : |(u/(6251/30000) : ℝ)| ≤ 3/5 := by
    rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2]
  have ht : |(-u/(23749/30000) : ℝ)| ≤ 3/5 := by
    rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2]
  have ha := abs_le.mp (geom_error hz)
  have hb := abs_le.mp (geom_error ht)
  have h1 : (1/(6251/30000-u) : ℝ) = (1/(1-u/(6251/30000)))/(6251/30000) := by
    field_simp
  have h2 : (1/(23749/30000+u) : ℝ) = (1/(1-(-u/(23749/30000))))/(23749/30000) := by
    field_simp
    ring
  rw [trueDen, denApprox, h1, h2, abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

private theorem den_bound {u : ℝ} (hu : u ∈ Icc (-3749/30000 : ℝ) (3749/30000 : ℝ)) :
    |trueDen u| ≤ 14 := by
  have h1 : 0 < (6251/30000-u : ℝ) := by linarith only [hu.2]
  have h2 : 0 < (23749/30000+u : ℝ) := by linarith only [hu.1]
  rw [trueDen, abs_of_nonneg (add_nonneg (one_div_nonneg.mpr h1.le) (one_div_nonneg.mpr h2.le))]
  have h3 : (1/(6251/30000-u) : ℝ) ≤ 5000/417 := by
    apply (div_le_iff₀ h1).mpr
    linarith only [hu.2]
  have h4 : (1/(23749/30000+u) : ℝ) ≤ 3/2 := by
    apply (div_le_iff₀ h2).mpr
    linarith only [hu.1]
  linarith only [h3,h4]

private theorem log_bound {u : ℝ} (hu : u ∈ Icc (-3749/30000 : ℝ) (3749/30000 : ℝ)) :
    |logApprox u| ≤ 1 := by
  have harg : 1 ≤ ((4583/10000+u)/(1/3) : ℝ) := by linarith only [hu.1]
  have hlog0 := Real.log_nonneg harg
  have hlog := Real.log_le_sub_one_of_pos (show 0 < ((4583/10000+u)/(1/3) : ℝ) by linarith)
  have hlog' : trueLog u ≤ 3/4 := by
    unfold trueLog
    linarith only [hlog,hu.2]
  have he := abs_le.mp (log_error hu)
  rw [abs_le]
  unfold trueLog at he
  unfold trueLog at hlog'
  constructor <;> linarith only [hlog0,hlog',he.1,he.2]

private def approx (u : ℝ) : ℝ := logApprox u * denApprox u
private def integrand (u : ℝ) : ℝ := trueLog u * trueDen u

private theorem uniform_error {u : ℝ} (hu : u ∈ Icc (-3749/30000 : ℝ) (3749/30000 : ℝ)) :
    |integrand u-approx u| ≤ 5/10000000000 := by
  have he : integrand u-approx u =
      (trueLog u-logApprox u)*trueDen u + logApprox u*(trueDen u-denApprox u) := by
    unfold integrand approx
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (log_error hu) (den_bound hu) (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul (log_bound hu) (den_error hu) (abs_nonneg _) (by norm_num)
  linarith only [h1,h2]

private theorem integral_dictionary :
    currentChenUpsilon8HarmonicIntegral = ∫ u in (-3749/30000:ℝ)..(3749/30000:ℝ), integrand u := by
  rw [P2NegativeDomainCover.eighthHarmonicIntegral_eq_nested]
  have hlog : (∫ x in Ico (417/5000:ℝ) (1/3:ℝ),
      ∫ y in Ico (1/3:ℝ) ((1-x)/2), 1/(x*y*(1-x-y))) =
      ∫ x in Ico (417/5000:ℝ) (1/3:ℝ), Real.log ((1-x-1/3)/(1/3))/(x*(1-x)) := by
    apply setIntegral_congr_fun measurableSet_Ico
    intro x hx
    exact currentChenUpsilon9Harmonic_inner_integral
      (lt_of_lt_of_le (by norm_num) hx.1) (by linarith only [hx.2]) (by norm_num)
      (by linarith only [hx.2])
  rw [hlog, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (417/5000:ℝ) ≤ 1/3)]
  calc
    _ = ∫ x in (417/5000:ℝ)..(1/3:ℝ), integrand (6251/30000-x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (417/5000:ℝ) ≤ 1/3)] at hx
      simp only [integrand, trueLog, trueDen]
      have h1 : x ≠ 0 := by linarith only [hx.1]
      have h2 : 1-x ≠ 0 := by linarith only [hx.2]
      have harg : (4583/10000+(6251/30000-x))/(1/3) = (1-x-1/3)/(1/3) := by ring
      rw [harg]
      have hden1 : (6251/30000-(6251/30000-x) : ℝ) = x := by ring
      have hden2 : (23749/30000+(6251/30000-x) : ℝ) = 1-x := by ring
      rw [hden1,hden2]
      field_simp [h1,h2]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left]
      norm_num

private theorem continuousOn_integrand :
    ContinuousOn integrand (Icc (-3749/30000:ℝ) (3749/30000:ℝ)) := by
  unfold integrand trueLog trueDen
  apply ContinuousOn.mul
  · apply ContinuousOn.log
    · fun_prop
    · intro u hu
      linarith only [hu.1]
  · apply ContinuousOn.add
    · apply continuousOn_const.div
      · fun_prop
      · intro u hu
        linarith only [hu.2]
    · apply continuousOn_const.div
      · fun_prop
      · intro u hu
        linarith only [hu.1]

private theorem continuous_approx : Continuous approx := by
  unfold approx logApprox denApprox
  fun_prop

private theorem integral_error :
    |currentChenUpsilon8HarmonicIntegral -
      ∫ u in (-3749/30000:ℝ)..(3749/30000:ℝ), approx u| ≤ 2/10000000000 := by
  have hab : (-3749/30000:ℝ) ≤ 3749/30000 := by norm_num
  have hF := continuousOn_integrand.intervalIntegrable_of_Icc (μ := volume) hab
  have hP := continuous_approx.intervalIntegrable (μ := volume) (-3749/30000) (3749/30000)
  rw [integral_dictionary, ← intervalIntegral.integral_sub hF hP]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (-3749/30000:ℝ)) (b := (3749/30000:ℝ)) (C := (5/10000000000:ℝ))
    (f := fun u => integrand u - approx u) (by
      intro u hu
      rw [Real.norm_eq_abs]
      apply uniform_error
      rw [uIoc_of_le hab] at hu
      exact ⟨hu.1.le,hu.2⟩)
  rw [Real.norm_eq_abs] at h
  exact h.trans (by norm_num)

private def Dcoeff (j : ℕ) : ℚ := (1/(6251/30000 : ℚ))^j/(6251/30000) + (-1/(23749/30000 : ℚ))^j/(23749/30000)
private def Lcoeff (i : ℕ) : ℚ := (-1/(4583/10000 : ℚ))^(i+1)/(i+1)
private def moment (k : ℕ) : ℚ := ((3749/30000 : ℚ)^(k+1)-(-3749/30000 : ℚ)^(k+1))/(k+1)

private theorem approx_eq (u : ℝ) :
    approx u =
      ∑ j ∈ Finset.range 48, (Dcoeff j : ℝ) *
        ((L0 : ℝ)*u^j - ∑ i ∈ Finset.range 22, (Lcoeff i : ℝ)*u^(i+1+j)) := by
  have hd : denApprox u = ∑ j ∈ Finset.range 48, (Dcoeff j : ℝ)*u^j := by
    simp only [denApprox, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    unfold Dcoeff
    push_cast
    rw [show u/(6251/30000 : ℝ) = (1/(6251/30000 : ℝ))*u by ring,
      show -u/(23749/30000 : ℝ) = (-1/(23749/30000 : ℝ))*u by ring, mul_pow, mul_pow]
    ring
  have hl (i : ℕ) : (-u/(4583/10000 : ℝ))^(i+1)/(i+1) = (Lcoeff i : ℝ)*u^(i+1) := by
    simp only [Lcoeff, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      Rat.cast_ofNat, Rat.cast_add, Rat.cast_natCast, div_pow]
    rw [show -u = (-1:ℝ)*u by ring, mul_pow]
    ring
  simp only [approx, logApprox, hd, hl, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [sub_mul, Finset.sum_mul, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i hi
    rw [pow_add]
    ring

private def rationalIntegral : ℚ :=
  ∑ j ∈ Finset.range 48, Dcoeff j *
    (L0*moment j - ∑ i ∈ Finset.range 22, Lcoeff i*moment (i+1+j))

private theorem integral_moment (k : ℕ) :
    (∫ u in (-3749/30000:ℝ)..(3749/30000:ℝ), u^k) = (moment k : ℝ) := by
  rw [integral_pow]
  simp [moment]

private theorem integral_approx :
    (∫ u in (-3749/30000:ℝ)..(3749/30000:ℝ), approx u) = (rationalIntegral : ℝ) := by
  simp only [approx_eq, rationalIntegral, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, integral_moment,
      intervalIntegral.integral_finsetSum]
    · congr 2
      apply Finset.sum_congr rfl
      intro i hi
      rw [intervalIntegral.integral_const_mul, integral_moment]
    all_goals
      first
      | apply Continuous.intervalIntegrable; fun_prop
      | intro i hi; apply Continuous.intervalIntegrable; fun_prop
  · intro j hj
    apply Continuous.intervalIntegrable
    fun_prop

/-- Absolute rational enclosure of the literal original eighth integral. -/
theorem integral_enclosure :
    |currentChenUpsilon8HarmonicIntegral - (rationalIntegral : ℝ)| ≤
      2/10000000000 := by
  rw [← integral_approx]
  exact integral_error

set_option cbv.maxSteps 5000000 in
private theorem rationalIntegral_exact :
    rationalIntegral = 2528107177138613782208596056146570748974981420228186275804209710343673569546023850328837442375293591751105865971396548329151314293942934275749108749302756755240425708027559993873362972771501429766667737072627596686922169291085466717198192334307871559940352976738147347309995946881143608583816534236255337555348023360631111301565886269989549283165469484679290563982114275710108228092105961159887233238259139107000887873194846770046935722279944461959542088305672995902276147571043701459618004726520987394810886050347 / 4213578489595717280293253664866167437079988807777141406004315647535265719415354802529582844865772885323704862085224377051316121506294813044670312603685312864886998234314668114690493979083818462500286818367842112223802780232484662123768587216145857587341497014214191083858802175365133412019494520047888504170202082886031477849498250974321773429464681151754647419827363321723776720380484371916401818419661346690209888274223640169556815181078495064204959043083841421368460287092062716310241011660795524819268750000000 := by
  decide_cbv

/-- The two original independent endpoints are genuine integral inequalities. -/
theorem original_integral_endpoints :
    currentChenUpsilon8HarmonicIntegral ≤ savedU8 / K0 ∧
      lowerU8AtK0 / K0 ≤ currentChenUpsilon8HarmonicIntegral := by
  have hL : (21065542644621920270107869035005941 / 5192296858534827628530496329220096 /
      (67619/10000) : ℚ) ≤ rationalIntegral - 2/10000000000 := by
    rw [rationalIntegral_exact]
    norm_num
  have hU : rationalIntegral + 2/10000000000 ≤
      (4904703865205402441361491 / 1208925819614629174706176 / (67619/10000) : ℚ) := by
    rw [rationalIntegral_exact]
    norm_num
  have hLR : lowerU8AtK0 / K0 ≤ (rationalIntegral : ℝ) - 2/10000000000 := by
    unfold lowerU8AtK0 K0
    simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hL
  have hUR : (rationalIntegral : ℝ) + 2/10000000000 ≤ savedU8 / K0 := by
    unfold savedU8 K0
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hU
  have he := abs_le.mp integral_enclosure
  constructor <;> linarith only [hLR,hUR,he.1,he.2]

end
end ImbalancedChen.P5OriginalU8IntegralCertificate
