import ImbalancedChen.P2OriginalCompactPrimitive2DCore
import ImbalancedChen.P2HistoricLogPointInterpreter

/-! Original log_moments of certify_compact_2d.py. The historical
log(I(q)) engine supplies the actual Q80 bounds; no new log algorithm,
numerical constants, or analytic hypotheses are introduced. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DLogMoments
open Set MeasureTheory
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DCore
open P2OriginalCompactPrimitive2DFringe
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2D
open Certificates.P2HistoricQ80DefectLookup
open Certificates.P2HistoricLogPointInterpreter
open OriginalThirdBoxMomentsSourceOnly

def logWidth (l h : ℚ) : I80 := logI (h/l)

def momentLo (l h : ℚ) : ℚ :=
  (h-l)*(Q:ℚ)/((logWidth l h).hi:ℚ)

def momentHi (l h : ℚ) : ℚ :=
  (h-l)*(Q:ℚ)/((logWidth l h).lo:ℚ)

/-- Exactly the Python assert 0 < lo <= hi, on its actual output. -/
def logGuard (l h : ℚ) : Prop :=
  0<(logWidth l h).lo ∧ (logWidth l h).lo≤(logWidth l h).hi

private theorem qpos : (0:ℝ)<(Q:ℝ) := by norm_num [Q]

theorem logWidth_sound (l h : ℚ) (hl : 0<l) (hlh : l≤h) :
    q80 (logWidth l h).lo≤Real.log ((h:ℝ)/(l:ℝ)) ∧
      Real.log ((h:ℝ)/(l:ℝ))≤q80 (logWidth l h).hi := by
  have hq : 1≤h/l := (le_div_iff₀ hl).2 (by simpa using hlh)
  have hs := (Certificates.P2HistoricLogPointInterpreter.contains_iff _ _).1
    (logI_contains_of_one_le (h/l) hq)
  simpa only [logWidth,Rat.cast_div,Certificates.P2HistoricLogPointInterpreter.decode,q80,Q,
    Nat.cast_pow,Nat.cast_ofNat] using hs

theorem moment_sound (l h : ℚ) (hl : 0<l) (hlh : l<h)
    (hg : logGuard l h) :
    (momentLo l h:ℝ)≤((h:ℝ)-(l:ℝ))/Real.log ((h:ℝ)/(l:ℝ)) ∧
      ((h:ℝ)-(l:ℝ))/Real.log ((h:ℝ)/(l:ℝ))≤(momentHi l h:ℝ) := by
  have hs := logWidth_sound l h hl hlh.le
  have hpos : (0:ℝ)<q80 (logWidth l h).lo := by
    unfold q80
    exact div_pos (by exact_mod_cast hg.1) (by positivity)
  have hlog := hpos.trans_le hs.1
  have hhi := hlog.trans_le hs.2
  have hwidth : (0:ℝ)≤(h:ℝ)-(l:ℝ) := sub_nonneg.mpr (by exact_mod_cast hlh.le)
  have he₁ : (momentLo l h:ℝ)=((h:ℝ)-(l:ℝ))/q80 (logWidth l h).hi := by
    unfold momentLo q80
    push_cast
    norm_num [Q]
    rw [div_div_eq_mul_div]
  have he₂ : (momentHi l h:ℝ)=((h:ℝ)-(l:ℝ))/q80 (logWidth l h).lo := by
    unfold momentHi q80
    push_cast
    norm_num [Q]
    rw [div_div_eq_mul_div]
  rw [he₁,he₂]
  exact ⟨div_le_div_of_nonneg_left hwidth hlog hs.2,
    div_le_div_of_nonneg_left hwidth hpos hs.1⟩

/-- Original four directed x,y moments, directly tied to the existing
boxProbability's actual EX,EY. -/
theorem core_moments_sound (R : Rect)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (hx : logGuard R.x0 R.x1) (hy : logGuard R.y0 R.y1) :
    (momentLo R.x0 R.x1:ℝ)≤EX R ∧ EX R≤(momentHi R.x0 R.x1:ℝ) ∧
    (momentLo R.y0 R.y1:ℝ)≤EY R ∧ EY R≤(momentHi R.y0 R.y1:ℝ) := by
  have hx0 : 0<R.x0 := by exact_mod_cast (show (0:ℝ)<(R.x0:ℝ) from hp 0)
  have hxw : R.x0<R.x1 := by exact_mod_cast (show (R.x0:ℝ)<(R.x1:ℝ) from hw 0)
  have hy0 : 0<R.y0 := by exact_mod_cast (show (0:ℝ)<(R.y0:ℝ) from hp 1)
  have hyw : R.y0<R.y1 := by exact_mod_cast (show (R.y0:ℝ)<(R.y1:ℝ) from hw 1)
  have hx' := moment_sound R.x0 R.x1 hx0 hxw hx
  have hy' := moment_sound R.y0 R.y1 hy0 hyw hy
  exact ⟨hx'.1,hx'.2,hy'.1,hy'.2⟩

def actualCoreCharge (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) : ℤ :=
  coreCharge R p (momentLo R.x0 R.x1) (momentHi R.x0 R.x1)
    (momentLo R.y0 R.y1) (momentHi R.y0 R.y1)

/-- The core consumer now uses only the original rational data and its
original positive log guard. All four analytic moment hypotheses have
been discharged by the actual historic log backend. -/
theorem actual_core_proxy_mean_sound (R : Rect) (p : P2OriginalCompactPrimitive2DCap.Plane) (wit : Witness)
    (hc : check R p wit=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (hcore : (R.x1:ℝ)+(R.y1:ℝ)+3*(R.z1:ℝ)≤thirdPrefixTheta)
    (hx : logGuard R.x0 R.x1) (hy : logGuard R.y0 R.y1) :
    (∫ r in (left R:ℝ)..(right R:ℝ), newAvg R r-oldAvg R p r)≤
      q80 (actualCoreCharge R p) := by
  obtain ⟨hxl,hxh,hyl,hyh⟩ := core_moments_sound R hp hw hx hy
  exact core_proxy_mean_sound R p wit hc hp hw hcore _ _ _ _ hxl hxh hyl hyh

end ImbalancedChen.P2OriginalCompactPrimitive2DLogMoments

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLogMoments.logWidth_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLogMoments.moment_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLogMoments.actual_core_proxy_mean_sound
