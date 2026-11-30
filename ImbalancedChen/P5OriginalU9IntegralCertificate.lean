import ImbalancedChen.CurrentChenUpsilon9HarmonicIntegral
import ImbalancedChen.P2ContinuousSieveRational
import ImbalancedChen.P5OriginalKFeedbackBudget

/-! Sharp rational certificate for the original U9 integral (F061/F083).
The actual log-integral dictionary is reused. A finite Taylor/geometry
expansion about the right endpoint gives both original saved endpoints.
No approximation to the arithmetic source or signed PP is asserted. -/
namespace ImbalancedChen.P5OriginalU9IntegralCertificate

open Set MeasureTheory
open scoped BigOperators
open P2ContinuousSieveRational (logLower logUpper log_bounds)
open P5OriginalCoefficientArithmetic (K0 savedU9 lowerU9AtK0)

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

private def L0 : ℚ := 805264478680651 / 1000000000000000

set_option cbv.maxSteps 5000000 in
private theorem logConstant_error :
    |Real.log (132 / 59 : ℝ) - (L0 : ℝ)| ≤ 1 / 1000000000000000 := by
  have h := log_bounds 20 (191 / 59 : ℚ) (by norm_num)
  have hl : L0 ≤ logLower 20 (191 / 59 : ℚ) := by decide_cbv
  have hu : logUpper 20 (191 / 59 : ℚ) ≤ L0 + 1 / 1000000000000000 := by decide_cbv
  have hlR : (L0 : ℝ) ≤ (logLower 20 (191 / 59 : ℚ) : ℝ) := by exact_mod_cast hl
  have huR : (logUpper 20 (191 / 59 : ℚ) : ℝ) ≤
      (L0 : ℝ) + 1 / 1000000000000000 := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hu
  norm_num at h
  rw [abs_le]
  constructor <;> linarith only [h.1, h.2, hlR, huR]

private theorem geom_error {z : ℝ} (hz : |z| ≤ 3 / 8) :
    |1 / (1-z) - ∑ j ∈ Finset.range 32, z^j| ≤ 4 / 100000000000000 := by
  have hz1 : z < 1 := lt_of_le_of_lt ((le_abs_self z).trans hz) (by norm_num)
  have hpos : 0 < 1-z := sub_pos.mpr hz1
  have he : 1 / (1-z) - ∑ j ∈ Finset.range 32, z^j = z^32 / (1-z) := by
    rw [geom_sum_eq (ne_of_lt hz1)]
    field_simp [hpos.ne', show z - 1 ≠ 0 by linarith]
    ring
  rw [he, abs_div, abs_pow, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  have hp := pow_le_pow_left₀ (abs_nonneg z) hz 32
  have hden : 5/8 ≤ 1-z := by linarith only [le_abs_self z,hz]
  calc
    |z|^32 ≤ (3/8 : ℝ)^32 := hp
    _ ≤ (4/100000000000000 : ℝ)*(5/8) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by norm_num)

private def trueLog (u : ℝ) : ℝ := Real.log ((66/125+u)/(59/250))
private def trueDen (u : ℝ) : ℝ := 1/(59/250-u) + 1/(191/250+u)

private def logApprox (u : ℝ) : ℝ :=
  (L0 : ℝ) - ∑ i ∈ Finset.range 20, (-u/(66/125))^(i+1)/(i+1)

private def denApprox (u : ℝ) : ℝ :=
  (∑ j ∈ Finset.range 32, (u/(59/250))^j)/(59/250) +
  (∑ j ∈ Finset.range 32, (-u/(191/250))^j)/(191/250)

private theorem log_error {u : ℝ} (hu : u ∈ Icc 0 (21/250 : ℝ)) :
    |trueLog u-logApprox u| ≤ 2/1000000000000000 := by
  have ht : |(-u/(66/125) : ℝ)| ≤ 1/6 := by
    rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2]
  have ht1 : |(-u/(66/125) : ℝ)| < 1 := ht.trans_lt (by norm_num)
  have htail := Real.abs_log_sub_add_sum_range_le ht1 20
  have hpow := pow_le_pow_left₀ (abs_nonneg (-u/(66/125) : ℝ)) ht 21
  have htail' : |(∑ i ∈ Finset.range 20, (-u/(66/125))^(i+1)/(i+1)) +
      Real.log (1-(-u/(66/125)))| ≤ (1/1000000000000000 : ℝ) := by
    apply htail.trans
    apply (div_le_iff₀ (sub_pos.mpr ht1)).mpr
    calc
      _ ≤ (1/6 : ℝ)^21 := hpow
      _ ≤ (1/1000000000000000 : ℝ)*(5/6) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [ht]) (by norm_num)
  have he : trueLog u = Real.log (132/59 : ℝ) + Real.log (1-(-u/(66/125))) := by
    unfold trueLog
    rw [← Real.log_mul (by norm_num : (132/59 : ℝ) ≠ 0)
      (by linarith only [hu.1] : (1-(-u/(66/125)) : ℝ) ≠ 0)]
    congr 1
    ring
  rw [he, logApprox]
  have ha := abs_le.mp logConstant_error
  have hb := abs_le.mp htail'
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

private theorem den_error {u : ℝ} (hu : u ∈ Icc 0 (21/250 : ℝ)) :
    |trueDen u-denApprox u| ≤ 3/10000000000000 := by
  have hz : |(u/(59/250) : ℝ)| ≤ 3/8 := by
    rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2]
  have ht : |(-u/(191/250) : ℝ)| ≤ 3/8 := by
    rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2]
  have ha := abs_le.mp (geom_error hz)
  have hb := abs_le.mp (geom_error ht)
  have h1 : (1/(59/250-u) : ℝ) = (1/(1-u/(59/250)))/(59/250) := by
    field_simp
  have h2 : (1/(191/250+u) : ℝ) = (1/(1-(-u/(191/250))))/(191/250) := by
    field_simp
    ring
  rw [trueDen, denApprox, h1, h2, abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

private theorem den_bound {u : ℝ} (hu : u ∈ Icc 0 (21/250 : ℝ)) :
    |trueDen u| ≤ 8 := by
  have h1 : 0 < (59/250-u : ℝ) := by linarith only [hu.2]
  have h2 : 0 < (191/250+u : ℝ) := by linarith only [hu.1]
  rw [trueDen, abs_of_nonneg (add_nonneg (one_div_nonneg.mpr h1.le) (one_div_nonneg.mpr h2.le))]
  have h3 : (1/(59/250-u) : ℝ) ≤ 125/19 := by
    apply (div_le_iff₀ h1).mpr
    linarith only [hu.2]
  have h4 : (1/(191/250+u) : ℝ) ≤ 250/191 := by
    apply (div_le_iff₀ h2).mpr
    linarith only [hu.1]
  linarith only [h3,h4]

private theorem log_bound {u : ℝ} (hu : u ∈ Icc 0 (21/250 : ℝ)) :
    |logApprox u| ≤ 2 := by
  have harg : 1 ≤ ((66/125+u)/(59/250) : ℝ) := by linarith only [hu.1]
  have hlog0 := Real.log_nonneg harg
  have hlog := Real.log_le_sub_one_of_pos (show 0 < ((66/125+u)/(59/250) : ℝ) by linarith)
  have hlog' : trueLog u ≤ 8/5 := by
    unfold trueLog
    linarith only [hlog,hu.2]
  have he := abs_le.mp (log_error hu)
  rw [abs_le]
  unfold trueLog at he
  unfold trueLog at hlog'
  constructor <;> linarith only [hlog0,hlog',he.1,he.2]

private def approx (u : ℝ) : ℝ := logApprox u * denApprox u
private def integrand (u : ℝ) : ℝ := trueLog u * trueDen u

private theorem uniform_error {u : ℝ} (hu : u ∈ Icc 0 (21/250 : ℝ)) :
    |integrand u-approx u| ≤ 1/1000000000000 := by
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
    currentChenUpsilon9HarmonicIntegral = ∫ u in (0:ℝ)..(21/250:ℝ), integrand u := by
  rw [currentChenUpsilon9HarmonicIntegral_eq_logIntegral, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (19/125:ℝ) ≤ 59/250)]
  calc
    _ = ∫ x in (19/125:ℝ)..(59/250:ℝ), integrand (59/250-x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (19/125:ℝ) ≤ 59/250)] at hx
      simp only [integrand, trueLog, trueDen]
      have h1 : x ≠ 0 := by linarith only [hx.1]
      have h2 : 1-x ≠ 0 := by linarith only [hx.2]
      have harg : (66/125+(59/250-x))/(59/250) = (1-x-59/250)/(59/250) := by ring
      rw [harg]
      have hden1 : (59/250-(59/250-x) : ℝ) = x := by ring
      have hden2 : (191/250+(59/250-x) : ℝ) = 1-x := by ring
      rw [hden1,hden2]
      field_simp [h1,h2]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left]
      norm_num

private theorem continuousOn_integrand :
    ContinuousOn integrand (Icc 0 (21/250:ℝ)) := by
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
    |currentChenUpsilon9HarmonicIntegral -
      ∫ u in (0:ℝ)..(21/250:ℝ), approx u| ≤ 1/10000000000000 := by
  have hab : (0:ℝ) ≤ 21/250 := by norm_num
  have hF := continuousOn_integrand.intervalIntegrable_of_Icc (μ := volume) hab
  have hP := continuous_approx.intervalIntegrable (μ := volume) 0 (21/250)
  rw [integral_dictionary, ← intervalIntegral.integral_sub hF hP]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := (21/250:ℝ)) (C := (1/1000000000000:ℝ))
    (f := fun u => integrand u - approx u) (by
      intro u hu
      rw [Real.norm_eq_abs]
      apply uniform_error
      rw [uIoc_of_le hab] at hu
      exact ⟨hu.1.le,hu.2⟩)
  rw [Real.norm_eq_abs] at h
  exact h.trans (by norm_num)

private def Dcoeff (j : ℕ) : ℚ := (1/(59/250 : ℚ))^j/(59/250) + (-1/(191/250 : ℚ))^j/(191/250)
private def Lcoeff (i : ℕ) : ℚ := (-1/(66/125 : ℚ))^(i+1)/(i+1)
private def moment (k : ℕ) : ℚ := (21/250 : ℚ)^(k+1)/(k+1)

private theorem approx_eq (u : ℝ) :
    approx u =
      ∑ j ∈ Finset.range 32, (Dcoeff j : ℝ) *
        ((L0 : ℝ)*u^j - ∑ i ∈ Finset.range 20, (Lcoeff i : ℝ)*u^(i+1+j)) := by
  have hd : denApprox u = ∑ j ∈ Finset.range 32, (Dcoeff j : ℝ)*u^j := by
    simp only [denApprox, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    unfold Dcoeff
    push_cast
    rw [show u/(59/250 : ℝ) = (1/(59/250 : ℝ))*u by ring,
      show -u/(191/250 : ℝ) = (-1/(191/250 : ℝ))*u by ring, mul_pow, mul_pow]
    ring
  have hl (i : ℕ) : (-u/(66/125 : ℝ))^(i+1)/(i+1) = (Lcoeff i : ℝ)*u^(i+1) := by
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
  ∑ j ∈ Finset.range 32, Dcoeff j *
    (L0*moment j - ∑ i ∈ Finset.range 20, Lcoeff i*moment (i+1+j))

private theorem integral_moment (k : ℕ) :
    (∫ u in (0:ℝ)..(21/250:ℝ), u^k) = (moment k : ℝ) := by
  rw [integral_pow]
  simp [moment]

private theorem integral_approx :
    (∫ u in (0:ℝ)..(21/250:ℝ), approx u) = (rationalIntegral : ℝ) := by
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

/-- Absolute rational enclosure of the literal original ninth integral. -/
theorem integral_enclosure :
    |currentChenUpsilon9HarmonicIntegral - (rationalIntegral : ℝ)| ≤
      1/10000000000000 := by
  rw [← integral_approx]
  exact integral_error

set_option cbv.maxSteps 5000000 in
/-- Exact evaluation of the finite rational polynomial integral. -/
private theorem rationalIntegral_exact :
    rationalIntegral = 46316564961269159491058139402958324981783591517239918846636349859056957475345854385815835996590465197542388005527615230873586672894821639577554454414789865774530047458945410320112771354747 / 96157428524870507207396888934810173971883298261683169111701278457071164404111048060257491781813195429381960172547716793117096457899554522942965709625260177622559580106176174489600000000000 := by
  decide_cbv

/-- The two original independent endpoints are genuine integral inequalities. -/
theorem original_integral_endpoints :
    currentChenUpsilon9HarmonicIntegral ≤ savedU9 / K0 ∧
      lowerU9AtK0 / K0 ≤ currentChenUpsilon9HarmonicIntegral := by
  have hL : (16911485600294926597530591281091713 / 5192296858534827628530496329220096 /
      (67619/10000) : ℚ) ≤ rationalIntegral - 1/10000000000000 := by
    rw [rationalIntegral_exact]
    norm_num
  have hU : rationalIntegral + 1/10000000000000 ≤
      (3937512077512215599969887 / 1208925819614629174706176 / (67619/10000) : ℚ) := by
    rw [rationalIntegral_exact]
    norm_num
  have hLR : lowerU9AtK0 / K0 ≤ (rationalIntegral : ℝ) - 1/10000000000000 := by
    unfold lowerU9AtK0 K0
    simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hL
  have hUR : (rationalIntegral : ℝ) + 1/10000000000000 ≤ savedU9 / K0 := by
    unfold savedU9 K0
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hU
  have he := abs_le.mp integral_enclosure
  constructor <;> linarith only [hLR,hUR,he.1,he.2]

end
end ImbalancedChen.P5OriginalU9IntegralCertificate
