import ImbalancedChen.Part5OriginalU34H248OrdinaryBudget
import ImbalancedChen.Part5OriginalU34UpperEndpointCache

/-! Integrate the certified ordinary numerator directly. Synthetic
division reduces each polynomial over a linear denominator to a
polynomial primitive and one logarithm. No mesh endpoint is assumed. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
noncomputable section
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a)
open OriginalU2CoupledRecurrenceSourceOnly (H)
open P5OriginalU7IntegralCertificate (eval eval_add continuous_eval primitive integral_eval addCoeffs)
open P2ContinuousSieveRational (logLower logUpper log_bounds)

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def splitPoly (r : ℚ) : List ℚ → ℚ × List ℚ
  | [] => (0,[])
  | c::cs => let v := splitPoly r cs; (c+r*v.1,v.1::v.2)

theorem eval_splitPoly (r : ℚ) (cs : List ℚ) (x : ℝ) :
    eval cs x = (x-(r:ℝ))*eval (splitPoly r cs).2 x + ((splitPoly r cs).1:ℝ) := by
  induction cs with
  | nil => simp [eval,splitPoly]
  | cons c cs ih =>
    simp only [splitPoly,eval,Rat.cast_add,Rat.cast_mul]
    rw [ih]
    ring

def polyMass (cs : List ℚ) (l u : ℚ) : ℚ :=
  primitive u 0 cs - primitive l 0 cs

private theorem polyMass_integral (cs : List ℚ) (l u : ℚ) :
    (∫ x in (l:ℝ)..(u:ℝ), eval cs x) = (polyMass cs l u:ℝ) := by
  have hl := integral_eval l 0 cs
  have hu := integral_eval u 0 cs
  simp only [pow_zero,one_mul] at hl hu
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_eval cs).intervalIntegrable (μ:=volume) 0 (l:ℝ))
    ((continuous_eval cs).intervalIntegrable (μ:=volume) (l:ℝ) (u:ℝ))
  rw [hl,hu] at h
  simp only [polyMass,Rat.cast_sub]
  linarith only [h]

private theorem shifted_polyMass (cs : List ℚ) (c l u : ℚ) :
    (∫ s in (l:ℝ)..(u:ℝ), eval cs (s-(c:ℝ))) =
      (polyMass cs (l-c) (u-c):ℝ) := by
  rw [intervalIntegral.integral_comp_sub_right]
  simpa only [Rat.cast_sub] using polyMass_integral cs (l-c) (u-c)

def directedLogProduct (n : ℕ) (z R : ℚ) : ℚ :=
  z*(if 0 ≤ z then logUpper n (R+1) else logLower n (R+1))

private theorem directedLogProduct_sound (n : ℕ) (z R : ℚ) (hR : 1 ≤ R) :
    (z:ℝ)*Real.log (R:ℝ) ≤ (directedLogProduct n z R:ℝ) := by
  have h := log_bounds n (R+1) (by linarith)
  rw [Rat.cast_add,Rat.cast_one,add_sub_cancel_right] at h
  by_cases hz : 0 ≤ z
  · have hzR : 0 ≤ (z:ℝ) := by exact_mod_cast hz
    simpa only [directedLogProduct,if_pos hz,Rat.cast_mul] using
      mul_le_mul_of_nonneg_left h.2 hzR
  · have hzR : (z:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hz)
    simpa only [directedLogProduct,if_neg hz,Rat.cast_mul] using
      mul_le_mul_of_nonpos_left h.1 hzR

def plusCost (cs : List ℚ) (c l u : ℚ) : ℚ :=
  let v := splitPoly (-c) cs
  polyMass v.2 (l-c) (u-c) + directedLogProduct 40 v.1 (u/l)

def minusCost (cs : List ℚ) (c d l u : ℚ) : ℚ :=
  let v := splitPoly (d-c) cs
  0 - polyMass v.2 (l-c) (u-c) + directedLogProduct 40 v.1 ((d-l)/(d-u))

theorem plusCost_sound (cs : List ℚ) (c l u : ℚ) (hl : 0 < l) (hlu : l ≤ u) :
    (∫ s in (l:ℝ)..(u:ℝ), eval cs (s-(c:ℝ))/s) ≤ (plusCost cs c l u:ℝ) := by
  have hlR : 0 < (l:ℝ) := by exact_mod_cast hl
  have hluR : (l:ℝ) ≤ u := by exact_mod_cast hlu
  let v := splitPoly (-c) cs
  have hp : ∀ s ∈ Icc (l:ℝ) (u:ℝ), s ≠ 0 := fun s hs => (hlR.trans_le hs.1).ne'
  have hpoint (s : ℝ) (hs : s ∈ Icc (l:ℝ) (u:ℝ)) :
      eval cs (s-(c:ℝ))/s = eval v.2 (s-(c:ℝ))+(v.1:ℝ)*(1/s) := by
    have he := eval_splitPoly (-c) cs (s-(c:ℝ))
    change eval cs (s-(c:ℝ)) = (s-(c:ℝ)-((-c:ℚ):ℝ))*eval v.2 (s-(c:ℝ))+(v.1:ℝ) at he
    rw [he,Rat.cast_neg]
    field_simp [hp s hs]
    ring
  have hi : IntervalIntegrable (fun s : ℝ => 1/s) volume (l:ℝ) (u:ℝ) :=
    (continuousOn_const.div continuousOn_id hp).intervalIntegrable_of_Icc hluR
  have hpoly : IntervalIntegrable (fun s : ℝ => eval v.2 (s-(c:ℝ))) volume (l:ℝ) (u:ℝ) :=
    ((continuous_eval v.2).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have heq : (∫ s in (l:ℝ)..(u:ℝ), eval cs (s-(c:ℝ))/s) =
      (polyMass v.2 (l-c) (u-c):ℝ)+(v.1:ℝ)*Real.log ((u:ℝ)/(l:ℝ)) := by
    calc
      _ = ∫ s in (l:ℝ)..(u:ℝ), eval v.2 (s-(c:ℝ))+(v.1:ℝ)*(1/s) :=
        intervalIntegral.integral_congr (fun s hs => hpoint s ((uIcc_of_le hluR) ▸ hs))
      _ = _ := by
        rw [intervalIntegral.integral_add hpoly (hi.const_mul _), shifted_polyMass,
          intervalIntegral.integral_const_mul,integral_one_div_of_pos hlR (hlR.trans_le hluR)]
  rw [heq]
  have h := directedLogProduct_sound 40 v.1 (u/l) ((le_div_iff₀ hl).2 (by linarith))
  rw [Rat.cast_div] at h
  change _ ≤ ((polyMass v.2 (l-c) (u-c) + directedLogProduct 40 v.1 (u/l):ℚ):ℝ)
  rw [Rat.cast_add]
  linarith only [h]

theorem minusCost_sound (cs : List ℚ) (c d l u : ℚ) (hlu : l ≤ u) (hu : u < d) :
    (∫ s in (l:ℝ)..(u:ℝ), eval cs (s-(c:ℝ))/((d:ℝ)-s)) ≤
      (minusCost cs c d l u:ℝ) := by
  have hluR : (l:ℝ) ≤ u := by exact_mod_cast hlu
  have huR : (u:ℝ) < d := by exact_mod_cast hu
  let v := splitPoly (d-c) cs
  have hp : ∀ s ∈ Icc (l:ℝ) (u:ℝ), (d:ℝ)-s ≠ 0 := fun s hs => (sub_pos.mpr (hs.2.trans_lt huR)).ne'
  have hpoint (s : ℝ) (hs : s ∈ Icc (l:ℝ) (u:ℝ)) :
      eval cs (s-(c:ℝ))/((d:ℝ)-s) = -eval v.2 (s-(c:ℝ))+(v.1:ℝ)*(1/((d:ℝ)-s)) := by
    have he := eval_splitPoly (d-c) cs (s-(c:ℝ))
    change eval cs (s-(c:ℝ)) = (s-(c:ℝ)-((d-c:ℚ):ℝ))*eval v.2 (s-(c:ℝ))+(v.1:ℝ) at he
    rw [he,Rat.cast_sub]
    field_simp [hp s hs]
    ring
  have hi : IntervalIntegrable (fun s : ℝ => 1/((d:ℝ)-s)) volume (l:ℝ) (u:ℝ) :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id) hp).intervalIntegrable_of_Icc hluR
  have hpoly : IntervalIntegrable (fun s : ℝ => eval v.2 (s-(c:ℝ))) volume (l:ℝ) (u:ℝ) :=
    ((continuous_eval v.2).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hlog : (∫ s in (l:ℝ)..(u:ℝ), 1/((d:ℝ)-s)) =
      Real.log (((d:ℝ)-(l:ℝ))/((d:ℝ)-(u:ℝ))) := by
    have h := intervalIntegral.integral_comp_sub_left (fun s : ℝ => 1/s)
      (a:=(l:ℝ)) (b:=(u:ℝ)) (d:ℝ)
    rw [h,integral_one_div_of_pos (by linarith only [huR]) (by linarith only [huR,hluR])]
  have heq : (∫ s in (l:ℝ)..(u:ℝ), eval cs (s-(c:ℝ))/((d:ℝ)-s)) =
      -(polyMass v.2 (l-c) (u-c):ℝ)+(v.1:ℝ)*Real.log (((d:ℝ)-(l:ℝ))/((d:ℝ)-(u:ℝ))) := by
    calc
      _ = ∫ s in (l:ℝ)..(u:ℝ), -eval v.2 (s-(c:ℝ))+(v.1:ℝ)*(1/((d:ℝ)-s)) :=
        intervalIntegral.integral_congr (fun s hs => hpoint s ((uIcc_of_le hluR) ▸ hs))
      _ = _ := by
        have hn : IntervalIntegrable (fun s : ℝ => -eval v.2 (s-(c:ℝ))) volume (l:ℝ) (u:ℝ) := hpoly.neg
        rw [intervalIntegral.integral_add hn (hi.const_mul _), intervalIntegral.integral_neg,
          shifted_polyMass, intervalIntegral.integral_const_mul,hlog]
  rw [heq]
  have h := directedLogProduct_sound 40 v.1 ((d-l)/(d-u))
    ((le_div_iff₀ (sub_pos.mpr hu)).2 (by linarith))
  push_cast at h
  change _ ≤ ((0-polyMass v.2 (l-c) (u-c) +
    directedLogProduct 40 v.1 ((d-l)/(d-u)):ℚ):ℝ)
  push_cast
  linarith only [h]

def weightedCost (cs : List ℚ) (c d l u : ℚ) : ℚ :=
  plusCost cs c l u + minusCost cs c d l u

theorem weightedCost_sound (cs : List ℚ) (c d l u : ℚ)
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < d) :
    (∫ s in (l:ℝ)..(u:ℝ), eval cs (s-(c:ℝ))*(1/s+1/((d:ℝ)-s))) ≤
      (weightedCost cs c d l u:ℝ) := by
  have hlR : 0 < (l:ℝ) := by exact_mod_cast hl
  have hluR : (l:ℝ) ≤ u := by exact_mod_cast hlu
  have huR : (u:ℝ) < d := by exact_mod_cast hu
  have hcont : Continuous (fun s : ℝ => eval cs (s-(c:ℝ))) :=
    (continuous_eval cs).comp (continuous_id.sub continuous_const)
  have hP : IntervalIntegrable (fun s : ℝ => eval cs (s-(c:ℝ))/s) volume (l:ℝ) (u:ℝ) :=
    (hcont.continuousOn.div continuousOn_id (fun s hs => (hlR.trans_le hs.1).ne')).intervalIntegrable_of_Icc hluR
  have hM : IntervalIntegrable (fun s : ℝ => eval cs (s-(c:ℝ))/((d:ℝ)-s)) volume (l:ℝ) (u:ℝ) :=
    (hcont.continuousOn.div (continuousOn_const.sub continuousOn_id)
      (fun s hs => (sub_pos.mpr (hs.2.trans_lt huR)).ne')).intervalIntegrable_of_Icc hluR
  have he : (∫ s in (l:ℝ)..(u:ℝ), eval cs (s-(c:ℝ))*(1/s+1/((d:ℝ)-s))) =
      (∫ s in (l:ℝ)..(u:ℝ), eval cs (s-(c:ℝ))/s) +
      (∫ s in (l:ℝ)..(u:ℝ), eval cs (s-(c:ℝ))/((d:ℝ)-s)) := by
    rw [← intervalIntegral.integral_add hP hM]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [he,weightedCost,Rat.cast_add]
  exact add_le_add (plusCost_sound cs c l u hl hlu) (minusCost_sound cs c d l u hlu hu)

end
end ImbalancedChen.Part5UpperTables.OriginalU34
