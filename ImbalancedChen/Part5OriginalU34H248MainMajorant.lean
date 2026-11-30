import ImbalancedChen.Part5OriginalU34H248MainDirect

/-! Actual ordinary U3/U4 integrals in the residual coordinate.
The positive weight is preserved, and the already certified polynomial
numerator is integrated without a mesh. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
noncomputable section
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a)
open OriginalU2CoupledRecurrenceSourceOnly (H continuousOn_H)
open P5OriginalU7IntegralCertificate (eval eval_add continuous_eval addCoeffs)
open P5OriginalCoefficientArithmetic (savedU3 savedU4)

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def baseOffset : ℚ :=
  1-(intEval (-5) 4 baseAntiNums:ℚ)/((baseAntiDen:ℚ)*(4:ℚ)^baseAntiNums.length)

def baseCoeffs : List ℚ := addCoeffs (decode baseAntiDen baseAntiNums) [baseOffset]
def outerCoeffs : List ℚ := decode outerAntiDen outerAntiNums

theorem HMajor_eq_cached (s : ℝ) :
    HMajor s = eval baseCoeffs (s-17/4) + eval outerCoeffs (max 0 (s-5)) := by
  have hconst : (baseOffset:ℝ) = 1-eval (decode baseAntiDen baseAntiNums) (-5/4) := by
    unfold baseOffset
    have h := evalQ_decode baseAntiDen (-5) 4 baseAntiNums (by decide) (by decide)
    norm_num only [Int.cast_ofNat,Int.cast_neg] at h
    rw [← h]
    simp only [Rat.cast_sub,Rat.cast_one,evalQ_cast,Rat.cast_div,Rat.cast_neg]
    norm_num
  unfold HMajor baseCoeffs outerCoeffs
  rw [baseAnti_eq,outerAnti_eq,eval_add]
  simp only [eval,mul_zero,add_zero]
  rw [hconst]
  ring

private theorem outer_zero : eval outerCoeffs 0 = 0 := by
  rw [outerCoeffs,← outerAnti_eq]
  simp [anti,eval]

private def weight (d s : ℝ) : ℝ := 1/s+1/(d-s)

private theorem weight_nonneg {d l u s : ℝ} (hl : 0 < l) (hu : u < d)
    (hs : s ∈ Icc l u) : 0 ≤ weight d s := by
  unfold weight
  exact add_nonneg (one_div_nonneg.mpr (hl.trans_le hs.1).le)
    (one_div_nonneg.mpr (sub_pos.mpr (hs.2.trans_lt hu)).le)

private theorem weight_continuous {d l u : ℝ} (hl : 0 < l) (hu : u < d) :
    ContinuousOn (weight d) (Icc l u) := by
  unfold weight
  exact (continuousOn_const.div continuousOn_id (fun s hs => (hl.trans_le hs.1).ne')).add
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun s hs => (sub_pos.mpr (hs.2.trans_lt hu)).ne'))

/-- Exact change of variable from the literal prime coordinate to the
ordinary upper-sieve query; both denominators retain their signs. -/
theorem mainOrdinary_affine_integral_eq
    (α β l u : ℝ) (hα : 0 < α) (hβ : β < 0) (hl : 0 < l) (hlu : l ≤ u)
    (hAffine : ∀ t ∈ Icc l u, mainResidual t = α+β*t)
    (hs3 : 3 ≤ (α+β*u)/a) :
    (∫ t in l..u, mainOrdinary t) =
      (4/α)*(∫ s in (α+β*u)/a..(α+β*l)/a, H s*weight (α/a) s) := by
  have ha : 0 < a := by norm_num [a]
  let s0 := (α+β*u)/a
  let s1 := (α+β*l)/a
  have hspan : s0 ≤ s1 := by
    apply (div_le_div_iff_of_pos_right ha).2
    linarith only [mul_nonpos_of_nonpos_of_nonneg hβ.le (sub_nonneg.mpr hlu)]
  have hneg : a/β < 0 := div_neg_of_pos_of_neg ha hβ
  have ht0 : (a/β)*s0+(-α/β)=u := by
    dsimp [s0]
    field_simp [ha.ne',hβ.ne]
    ring
  have ht1 : (a/β)*s1+(-α/β)=l := by
    dsimp [s1]
    field_simp [ha.ne',hβ.ne]
    ring
  have hsub := intervalIntegral.smul_integral_comp_mul_add
    (f:=mainOrdinary) (a:=s1) (b:=s0) (a/β) (-α/β)
  simp only [smul_eq_mul,ht0,ht1] at hsub
  change (∫ t in l..u, mainOrdinary t) = (4/α)*(∫ s in s0..s1, H s*weight (α/a) s)
  calc
    _ = (a/β)*(∫ s in s1..s0, mainOrdinary ((a/β)*s+(-α/β))) := hsub.symm
    _ = (-a/β)*(∫ s in s0..s1, mainOrdinary ((a/β)*s+(-α/β))) := by
      rw [intervalIntegral.integral_symm (a:=s1) (b:=s0)]
      ring
    _ = ∫ s in s0..s1, (-a/β)*mainOrdinary ((a/β)*s+(-α/β)) := by
      rw [intervalIntegral.integral_const_mul]
    _ = ∫ s in s0..s1, (4/α)*(H s*weight (α/a) s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hspan] at hs
      let t := (a/β)*s+(-α/β)
      have ht : t ∈ Icc l u := by
        have h1 := mul_le_mul_of_nonpos_left hs.2 hneg.le
        have h2 := mul_le_mul_of_nonpos_left hs.1 hneg.le
        change l ≤ (a/β)*s+(-α/β) ∧ (a/β)*s+(-α/β) ≤ u
        constructor <;> linarith only [h1,h2,ht0,ht1]
      have htpos : 0 < t := hl.trans_le ht.1
      have hspos : 0 < s := by
        have h := hs.1
        change 3 ≤ s0 at hs3
        linarith only [h,hs3]
      have hs2 : 2 ≤ s := by
        change 3 ≤ s0 at hs3
        linarith only [hs.1,hs3]
      have hr : α+β*t=a*s := by
        dsimp [t]
        field_simp [hβ.ne]
        ring
      have hres : mainResidual t = a*s := (hAffine t ht).trans hr
      have hden : α/a-s = (-β/a)*t := by
        -- the actual identity is supplied by hr; no approximation
        field_simp [ha.ne']
        linarith only [hr]
      change (-a/β)*mainOrdinary t = (4/α)*(H s*weight (α/a) s)
      unfold mainOrdinary rootArgument branchWeight weight
      rw [hres,mul_div_cancel_left₀ _ ha.ne',max_eq_right hs2,upperAmplitude_eq_H,hden]
      have hW : 1/s+1/((-β/a)*t) = -α/(β*s*t) := by
        have hT : (-β/a)*t ≠ 0 := mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hβ.ne) ha.ne') htpos.ne'
        calc
          _ = 1/s+(-a)/(β*t) := by
            congr 1
            field_simp [ha.ne',hβ.ne,htpos.ne']
          _ = _ := by
            field_simp [hβ.ne,htpos.ne',hspos.ne']
            linarith only [hr]
      rw [hW]
      field_simp [ha.ne',hβ.ne,hα.ne',htpos.ne',hspos.ne']
    _ = _ := intervalIntegral.integral_const_mul _ _

private theorem HMajor_continuous : Continuous HMajor := by
  unfold HMajor
  exact (continuous_const.add ((continuous_eval (anti basePoly)).comp
    (continuous_id.sub continuous_const))).sub continuous_const |>.add
      ((continuous_eval (anti outerPoly)).comp (continuous_const.max
        (continuous_id.sub continuous_const)))

theorem actual_weighted_le_major (d l u : ℝ) (hl : 3 ≤ l) (hlu : l ≤ u)
    (hu : u ≤ 11/2) (hd : u < d) :
    (∫ s in l..u, H s*weight d s) ≤ ∫ s in l..u, HMajor s*weight d s := by
  have hp : 0 < l := by linarith
  have hc := weight_continuous hp hd
  have hH : ContinuousOn H (Icc l u) := continuousOn_H.mono fun s hs => by
    change _ ≤ s
    linarith only [hl,hs.1]
  apply intervalIntegral.integral_mono_on hlu
    ((hH.mul hc).intervalIntegrable_of_Icc (μ:=volume) hlu)
    ((HMajor_continuous.continuousOn.mul hc).intervalIntegrable_of_Icc (μ:=volume) hlu)
  intro s hs
  exact mul_le_mul_of_nonneg_right (H_le_HMajor ⟨hl.trans hs.1,hs.2.trans hu⟩)
    (weight_nonneg hp hd hs)

def majorCost (d l u : ℚ) : ℚ :=
  weightedCost baseCoeffs (17/4) d l u +
    if u ≤ 5 then 0 else weightedCost outerCoeffs 5 d 5 u

theorem majorCost_sound (d l u : ℚ) (hl : 0 < l) (hlu : l ≤ u)
    (hu : u < d) (hl5 : l ≤ 5) :
    (∫ s in (l:ℝ)..(u:ℝ), HMajor s*weight (d:ℝ) s) ≤ (majorCost d l u:ℝ) := by
  have hlR : 0 < (l:ℝ) := by exact_mod_cast hl
  have hluR : (l:ℝ) ≤ u := by exact_mod_cast hlu
  have huR : (u:ℝ) < d := by exact_mod_cast hu
  have hbase := weightedCost_sound baseCoeffs (17/4) d l u hl hlu hu
  have hbaseR : (∫ s in (l:ℝ)..(u:ℝ), eval baseCoeffs (s-17/4)*weight (d:ℝ) s) ≤
      (weightedCost baseCoeffs (17/4) d l u:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,weight] using hbase
  by_cases h5 : u ≤ 5
  · have h5R : (u:ℝ) ≤ 5 := by exact_mod_cast h5
    have he : (∫ s in (l:ℝ)..(u:ℝ), HMajor s*weight (d:ℝ) s) =
        ∫ s in (l:ℝ)..(u:ℝ), eval baseCoeffs (s-17/4)*weight (d:ℝ) s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hluR] at hs
      change HMajor s * weight (d:ℝ) s = _
      rw [HMajor_eq_cached,max_eq_left (by linarith only [hs.2,h5R]),outer_zero,add_zero]
    rw [he,majorCost,if_pos h5,add_zero]
    exact hbaseR
  · have h5R : (5:ℝ) ≤ u := by exact_mod_cast (le_of_lt (lt_of_not_ge h5))
    have hl5R : (l:ℝ) ≤ 5 := by exact_mod_cast hl5
    let O := fun s : ℝ => eval outerCoeffs (max 0 (s-5))*weight (d:ℝ) s
    have hOc : ContinuousOn O (Icc (l:ℝ) (u:ℝ)) :=
      (((continuous_eval outerCoeffs).comp
        (continuous_const.max (continuous_id.sub continuous_const))).continuousOn).mul
        (weight_continuous hlR huR)
    have hOi := hOc.intervalIntegrable_of_Icc (μ:=volume) hluR
    have hBi : IntervalIntegrable (fun s : ℝ => eval baseCoeffs (s-17/4)*weight (d:ℝ) s) volume (l:ℝ) (u:ℝ) :=
      (((continuous_eval baseCoeffs).comp (continuous_id.sub continuous_const)).continuousOn.mul
        (weight_continuous hlR huR)).intervalIntegrable_of_Icc hluR
    have hsplit : (∫ s in (l:ℝ)..(u:ℝ), HMajor s*weight (d:ℝ) s) =
        (∫ s in (l:ℝ)..(u:ℝ), eval baseCoeffs (s-17/4)*weight (d:ℝ) s) +
          ∫ s in (5:ℝ)..(u:ℝ), eval outerCoeffs (s-5)*weight (d:ℝ) s := by
      have h0 := (hOc.mono (Icc_subset_Icc_right h5R)).intervalIntegrable_of_Icc (μ:=volume) hl5R
      have h1 := (hOc.mono (Icc_subset_Icc_left hl5R)).intervalIntegrable_of_Icc (μ:=volume) h5R
      have hz : (∫ s in (l:ℝ)..(5:ℝ), O s) = 0 := by
        calc
          _ = ∫ s in (l:ℝ)..(5:ℝ), (0:ℝ) := by
            apply intervalIntegral.integral_congr
            intro s hs
            rw [uIcc_of_le hl5R] at hs
            simp only [O,max_eq_left (by linarith only [hs.2] : s-5 ≤ 0),outer_zero,zero_mul]
          _ = _ := by simp
      have he : (∫ s in (5:ℝ)..(u:ℝ), O s) =
          ∫ s in (5:ℝ)..(u:ℝ), eval outerCoeffs (s-5)*weight (d:ℝ) s := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le h5R] at hs
        simp only [O,max_eq_right (by linarith only [hs.1] : 0 ≤ s-5)]
      calc
        _ = ∫ s in (l:ℝ)..(u:ℝ), eval baseCoeffs (s-17/4)*weight (d:ℝ) s+O s := by
          apply intervalIntegral.integral_congr
          intro s _
          change HMajor s * weight (d:ℝ) s = _
          rw [HMajor_eq_cached]
          unfold O
          ring
        _ = _ := by
          rw [intervalIntegral.integral_add hBi hOi,← intervalIntegral.integral_add_adjacent_intervals h0 h1,hz,zero_add,he]
    have houter := weightedCost_sound outerCoeffs 5 d 5 u (by norm_num) (le_of_lt (lt_of_not_ge h5)) hu
    have houterR : (∫ s in (5:ℝ)..(u:ℝ), eval outerCoeffs (s-5)*weight (d:ℝ) s) ≤
        (weightedCost outerCoeffs 5 d 5 u:ℝ) := by
      simpa only [Rat.cast_ofNat,weight] using houter
    rw [hsplit,majorCost,if_neg h5,Rat.cast_add]
    exact add_le_add hbaseR houterR

end
end ImbalancedChen.Part5UpperTables.OriginalU34
