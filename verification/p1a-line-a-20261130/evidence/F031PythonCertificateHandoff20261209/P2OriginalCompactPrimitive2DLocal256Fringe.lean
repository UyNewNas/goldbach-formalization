import Batteries.Tactic.OpenPrivate
import ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Paired
import ImbalancedChen.P2OriginalCompactPrimitive2DFringe

/-!
SOURCE ONLY / UNCOMPILED. Fixed Local256 fringe charge for original F031.

The original rectangle, plane, witness, reciprocal endpoints, proxy gap and
cap argument bounds are reused without alteration. The charge retains the
original minimum of raw and correlated paired bounds. Actual outer weights
and leaf-chain assembly are supplied separately by the selected block path.
-/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Fringe

noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2D
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DLocal256Affine (integral integral_sound)
open P2OriginalCompactPrimitive2DLocal256Paired
  (pairedUpper pairedUpper_sound pairedUpper_nonneg)
open P2OriginalCompactPrimitive2DFringe
  (proxyOld proxyNew proxyGap left right newMax proxy_arguments)

open private reciprocal_order continuous_proxyGap q80_mono from
  ImbalancedChen.P2OriginalCompactPrimitive2DFringe

def rawCharge (R : Rect) (p : Plane) : ℤ :=
  max 0 ((integral (newMax R) (-1) (left R) (right R)).2-
    (integral (A0 R p) (C0 p) (left R) (right R)).1)

def fringeCharge (R : Rect) (p : Plane) : ℤ :=
  min (rawCharge R p) (pairedUpper (left R) (right R) (A0 R p) (C0 p) (B0 R p) (D0 p))

theorem rawCharge_nonneg (R : Rect) (p : Plane) : 0 ≤ rawCharge R p :=
  le_max_left _ _

theorem fringeCharge_nonneg (R : Rect) (p : Plane) : 0 ≤ fringeCharge R p :=
  le_min (rawCharge_nonneg R p)
    (pairedUpper_nonneg (left R) (right R) (A0 R p) (C0 p) (B0 R p) (D0 p))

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

end
end ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Fringe

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Fringe.fringeCharge_nonneg
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Fringe.fringe_proxy_sound
