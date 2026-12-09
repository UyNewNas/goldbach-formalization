import Batteries.Tactic.OpenPrivate
import ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Affine
import ImbalancedChen.P2OriginalCompactPrimitive2DLogMoments

/-!
Fixed Local256 core adapter for the original F031 block consumer.

Only the query-bearing oldPiece, oldCharge and coreCharge are new. The
actual probability, moments, Jensen estimate, old chord estimate, weight,
root split and logarithm interpreter are the accepted original definitions
and theorems. Local256Affine supplies the direct actual interval enclosure.

This module supplies no concrete numeric leaf charge or point-table data.
-/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Core

noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DFringe
open P2OriginalCompactPrimitive2DSoundness
open OriginalU2CoupledRecurrenceSourceOnly
open P2OriginalCompactPrimitive2DLocal256Affine (integral integral_sound)
open P2OriginalCompactPrimitive2DCore
  (lower upperPoint EX EY A1 weight newMean newAvg oldAvg
    core_new_mean core_old_raw_mean core_old_chord_mean)
open P2OriginalCompactPrimitive2DLogMoments
  (momentLo momentHi logGuard core_moments_sound)

open private continuous_newAvg continuous_oldAvg weight_bounds
    q80_floor_mix above_on_piece root_eq side_left side_right q80_add
  from ImbalancedChen.P2OriginalCompactPrimitive2DCore

/-- The original clamped chord branch, evaluated with direct Local256 queries. -/
def oldPiece (R : Rect) (p : Plane) (exh eyh l h : ℚ) : ℤ :=
  let v := (integral (A0 R p) (C0 p) l h).1
  if 2≤A0 R p*((l+h)/2)+C0 p ∧ A0 R p < A1 R p then
    ⌊(1-weight R p exh eyh)*(v:ℚ)+weight R p exh eyh*((integral (A1 R p) (C0 p) l h).1:ℚ)⌋
  else v


private theorem oldPiece_sound (R : Rect) (p : Plane) (wit : Witness)
    (hc : check R p wit=true)
    (hp : ∀i,0 < lower R i) (hw : ∀i,lower R i < upperPoint R i)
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
  by_cases hb : 2≤A0 R p*((l+h)/2)+C0 p ∧ A0 R p < A1 R p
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
    if l < k ∧ k < h then oldPiece R p exh eyh l k+oldPiece R p exh eyh k h
    else oldPiece R p exh eyh l h


private theorem oldCharge_sound (R : Rect) (p : Plane) (wit : Witness)
    (hc : check R p wit=true)
    (hp : ∀i,0 < lower R i) (hw : ∀i,lower R i < upperPoint R i)
    (exh eyh : ℚ) (hex : EX R≤(exh:ℝ)) (hey : EY R≤(eyh:ℝ))
    (hl : 0≤left R) (hlh : left R≤right R) :
    q80 (oldCharge R p exh eyh)≤∫ r in (left R:ℝ)..(right R:ℝ), oldAvg R p r := by
  let l := left R
  let h := right R
  let a := A0 R p
  let c := C0 p
  change q80 (if a=0 then oldPiece R p exh eyh l h else
    if l < (2-c)/a ∧ (2-c)/a < h then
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
    by_cases hs : l < k ∧ k < h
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
      change q80 (if l < k ∧ k < h then _ else _)≤_
      rw [if_pos hs,q80_add]
      exact add_le_add h₁ h₂
    · have hh : k≤l ∨ h≤k := by
        by_cases ht : l < k
        · exact Or.inr (le_of_not_gt (fun h' => hs ⟨ht,h'⟩))
        · exact Or.inl (le_of_not_gt ht)
      have hside := hh.elim (fun hkl => side_left hk hkl hlh)
        (fun hhk => side_right hk hhk hlh)
      rw [if_neg ha]
      change q80 (if l < k ∧ k < h then _ else _)≤_
      rw [if_neg hs]
      exact oldPiece_sound R p wit hc hp hw exh eyh l h hex hey hl hlh hside

def coreCharge (R : Rect) (p : Plane) (exl exh eyl eyh : ℚ) : ℤ :=
  max 0 ((integral (newMean exl eyl) (-1) (left R) (right R)).2-
    oldCharge R p exh eyh)

/-- The Local256 core Q80 charge bounds the original z-integrated x,y mean. The
remaining physical outer Fubini/log-mass and diagonal half are separate. -/
theorem core_proxy_mean_sound (R : Rect) (p : Plane) (wit : Witness)
    (hc : check R p wit=true)
    (hp : ∀i,0 < lower R i) (hw : ∀i,lower R i < upperPoint R i)
    (hcore : (R.x1:ℝ)+(R.y1:ℝ)+3*(R.z1:ℝ)≤thirdPrefixTheta)
    (exl exh eyl eyh : ℚ)
    (hxl : (exl:ℝ)≤EX R) (hxh : EX R≤(exh:ℝ))
    (hyl : (eyl:ℝ)≤EY R) (hyh : EY R≤(eyh:ℝ)) :
    (∫ r in (left R:ℝ)..(right R:ℝ), newAvg R r-oldAvg R p r)≤
      q80 (coreCharge R p exl exh eyl eyh) := by
  have hz0 : 0 < R.z0 := by exact_mod_cast (show (0:ℝ) < (R.z0:ℝ) from hp 2)
  have hz1 : R.z0 < R.z1 := by exact_mod_cast (show (R.z0:ℝ) < (R.z1:ℝ) from hw 2)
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

def actualCoreCharge (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) : ℤ :=
  coreCharge R p (momentLo R.x0 R.x1) (momentHi R.x0 R.x1)
    (momentLo R.y0 R.y1) (momentHi R.y0 R.y1)

theorem actualCoreCharge_nonneg (R : Rect)
    (p : P2OriginalCompactPrimitive2DCap.Plane) : 0≤actualCoreCharge R p := by
  unfold actualCoreCharge coreCharge
  exact le_max_left _ _

/-- The Local256 core consumer uses only the original rational data and its
original positive log guard. All four analytic moment hypotheses have
been discharged by the actual historic log backend. -/
theorem actual_core_proxy_mean_sound (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) (wit : Witness)
    (hc : check R p wit=true)
    (hp : ∀i,0 < lower R i) (hw : ∀i,lower R i < upperPoint R i)
    (hcore : (R.x1:ℝ)+(R.y1:ℝ)+3*(R.z1:ℝ)≤thirdPrefixTheta)
    (hx : logGuard R.x0 R.x1) (hy : logGuard R.y0 R.y1) :
    (∫ r in (left R:ℝ)..(right R:ℝ), newAvg R r-oldAvg R p r)≤
      q80 (actualCoreCharge R p) := by
  obtain ⟨hxl,hxh,hyl,hyh⟩ := core_moments_sound R hp hw hx hy
  exact core_proxy_mean_sound R p wit hc hp hw hcore _ _ _ _ hxl hxh hyl hyh

end
end ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Core

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Core.core_proxy_mean_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Core.actual_core_proxy_mean_sound
