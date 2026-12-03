import ImbalancedChen.Part3ActualCompactHeightMellin
import ImbalancedChen.Part3ActualUnitBandHeightWindow
import ImbalancedChen.Part3OriginalRegularPreKuznetsovPolar
import ImbalancedChen.Part3OriginalRegularExponentialCarrier
import Mathlib.Analysis.Distribution.TestFunction

/-! The exact actual compact frequency-one test and its positive chart. -/
noncomputable section
namespace ImbalancedChen.Part3.ActualLogHorocycleAdjoint20261112
open Set Filter MeasureTheory Complex
open scoped Topology Distributions ContDiff
open SmoothZeroHeightSeedProfiles20261026b

abbrev LogTest := 𝓓((⊤ : TopologicalSpace.Opens ℝ),ℂ)

private def back (f : LogTest) (y : ℝ) : ℂ :=
  if 0 < y then (Real.exp (Real.log y/2) : ℂ)*f (Real.log y) else 0

private theorem back_support (f : LogTest) :
    Function.support (back f) ⊆ Real.exp '' tsupport (f : ℝ → ℂ) := by
  intro y hy
  by_cases h : 0 < y
  · refine ⟨Real.log y,subset_tsupport _ ?_,Real.exp_log h⟩
    intro e
    exact hy (by simp [back,h,e])
  · exact False.elim (hy (by simp [back,h]))

def fromLog (f : LogTest) : SmoothHeightSeed := by
  let K := Real.exp '' tsupport (f : ℝ → ℂ)
  have hK : IsCompact K := f.hasCompactSupport.image Real.continuous_exp
  have pos : K ⊆ Ioi (0 : ℝ) := by rintro _ ⟨u,_,rfl⟩; exact Real.exp_pos _
  have ht : tsupport (back f) ⊆ K := closure_minimal (back_support f) hK.isClosed
  have D : ContDiff ℝ ∞ (back f) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases h : 0 < y
    · have L : ContDiffAt ℝ ∞ Real.log y := Real.contDiffAt_log.mpr h.ne'
      have E := L.div_const 2
      apply ((Complex.ofRealCLM.contDiff.contDiffAt.comp y
        (Real.contDiff_exp.contDiffAt.comp y E)).mul (f.contDiff.contDiffAt.comp y L)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with z hz
      exact if_pos hz
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      have hy : y ∉ K := fun e => h (pos e)
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
      by_contra hne
      exact hz (back_support f hne)
  exact ⟨⟨back f,D.continuous,HasCompactSupport.of_support_subset_isCompact hK (back_support f),ht.trans pos⟩,D⟩

@[simp] theorem fromLog_exp (f : LogTest) (u : ℝ) :
    (fromLog f).toFun (Real.exp u) = (Real.exp (u/2) : ℂ)*f u := by
  change back f _ = _
  simp [back,Real.exp_pos]

end ImbalancedChen.Part3.ActualLogHorocycleAdjoint20261112

namespace ImbalancedChen.Part3.OriginalRegularPreKuznetsovSeed20261113
open Set Filter MeasureTheory Complex
open scoped Topology Distributions ContDiff
open ActualUnitBandHeightSeeds20261112 (window modulation)
open ActualLogHorocycleAdjoint20261112 SmoothZeroHeightSeedProfiles20261026b
open ComplexOrderKBridgeSourceOnly
open ActualHalfOrderKWronskianSourceOnly (halfKNormalization realOrderK_half_eq_rpow)

private theorem exponential_carrier {q : ℝ} (hq : 0 < q) :
    complexOrderK (1/2:ℂ) q=(halfKNormalization*q^(-1/2:ℝ)*Real.exp (-q):ℝ) := by
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,complexOrderK_real,realOrderK_half_eq_rpow hq]

def halfCarrier (u : ℝ) : ℂ := (Real.exp u:ℂ)*complexOrderK (1/2:ℂ) (Real.exp u)

private theorem smooth_halfCarrier : ContDiff ℝ ∞ halfCarrier := by
  have E : halfCarrier=fun u : ℝ =>
      (Real.exp u:ℂ)*(halfKNormalization*Real.exp (u*(-1/2))*Real.exp (-Real.exp u):ℝ) := by
    funext u
    rw [halfCarrier,exponential_carrier (Real.exp_pos u),Real.exp_mul]
  rw [E]
  have R : ContDiff ℝ ∞ (fun u => halfKNormalization *
      Real.exp (u * (-1/2)) * Real.exp (-Real.exp u)) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).mul
    (Complex.ofRealCLM.contDiff.comp R)

def logSeed (C T : ℝ) (k : ℕ) : LogTest where
  toFun := fun u => (window k (u+Real.log C) : ℂ)*halfCarrier (u+Real.log C)*modulation T (u+Real.log C)
  contDiff' := by
    have S : ContDiff ℝ ∞ (fun u : ℝ => halfCarrier (u+Real.log C)) := smooth_halfCarrier.comp (by fun_prop)
    have W : ContDiff ℝ ∞ (fun u : ℝ => window k (u + Real.log C)) := by
      unfold window
      fun_prop
    have L : ContDiff ℝ ∞ (fun u : ℝ => u + Real.log C) := by fun_prop
    have Lc := Complex.ofRealCLM.contDiff.comp L
    have E : ContDiff ℝ ∞ (fun u : ℝ => modulation T (u + Real.log C)) := by
      unfold modulation
      exact Complex.contDiff_exp.comp (contDiff_const.mul Lc)
    exact ((Complex.ofRealCLM.contDiff.comp W).mul S).mul E
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc : IsCompact (Icc (-(k:ℝ)-1-Real.log C) ((k:ℝ)+1-Real.log C)))
    intro u hu
    by_contra H
    rcases not_and_or.mp H with l|r
    · have z := Real.smoothTransition.zero_of_nonpos (show (k:ℝ)+1+(u+Real.log C)≤0 by linarith)
      exact hu (by simp [window,z])
    · have z := Real.smoothTransition.zero_of_nonpos (show (k:ℝ)+1-(u+Real.log C)≤0 by linarith)
      exact hu (by simp [window,z])
  tsupport_subset' := subset_univ _

def seed (C T : ℝ) (k : ℕ) : SmoothHeightSeed := fromLog (logSeed C T k)

end ImbalancedChen.Part3.OriginalRegularPreKuznetsovSeed20261113

namespace ImbalancedChen.Part3.OriginalRegularPreKuznetsovPolar20261113
open Set Filter MeasureTheory Complex
open scoped Topology Distributions ContDiff
open ActualUnitBandHeightSeeds20261112 (window modulation)
open ActualLogHorocycleAdjoint20261112
open OriginalRegularPreKuznetsovSeed20261113 (seed logSeed halfCarrier)
open ComplexOrderKBridgeSourceOnly
open ActualHalfOrderKWronskianSourceOnly (realOrderK_half_eq_gaussian_closedForm)

private theorem exp_half (y : ℝ) (hy : 0<y) : Real.exp (Real.log y/2)=Real.sqrt y := by
  apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
  rw [sq,← Real.exp_add,show Real.log y/2+Real.log y/2=Real.log y by ring,Real.exp_log hy,Real.sq_sqrt hy.le]

private theorem sqrt_factor {y : ℝ} (hy : 0<y) :
    Real.sqrt y*(2*Real.pi*y)*Real.sqrt (Real.pi/(2*(2*Real.pi*y)))=Real.pi*y := by
  let q := 2*Real.pi*y
  have hq : 0<q := by dsimp only [q]; positivity
  let b := Real.pi/(2*q)
  have hb : 0<b := div_pos Real.pi_pos (by positivity)
  change Real.sqrt y*q*Real.sqrt b=Real.pi*y
  apply (sq_eq_sq₀ (by positivity) (mul_pos Real.pi_pos hy).le).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hy.le,Real.sq_sqrt hb.le]
  dsimp only [b,q]
  field_simp [hy.ne',Real.pi_ne_zero]

/-- On the positive chart this is the actual frequency-one compact
height seed. The sign of the modulation is fixed by the native probe. -/
theorem compact_profile (r : ℝ) (j : ℕ) {y : ℝ} (hy : 0<y) :
    (seed (2*Real.pi) r j).toFun y=
      (window j (Real.log (2*Real.pi*y)):ℂ)*physical 0 r y := by
  let C := 2*Real.pi
  have hC : 0<C := by dsimp only [C]; positivity
  have qpos := mul_pos hC hy
  have h := fromLog_exp (logSeed C r j) (Real.log y)
  rw [Real.exp_log hy,exp_half y hy] at h
  have lj : Real.log y+Real.log C=Real.log (C*y) := by rw [Real.log_mul hC.ne' hy.ne',add_comm]
  have flip : complexOrderK (1/2:ℂ) (C*y)=
      (Real.sqrt (Real.pi/(2*(C*y)))*Real.exp (-(C*y)):ℝ) := by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,complexOrderK_real,realOrderK_half_eq_gaussian_closedForm qpos]
  change (fromLog (logSeed C r j)).toFun y = (Real.sqrt y:ℂ) *
    ((window j (Real.log y + Real.log C):ℂ) * halfCarrier (Real.log y + Real.log C) *
      modulation r (Real.log y + Real.log C)) at h
  rw [lj,halfCarrier,Real.exp_log qpos,flip] at h
  change (fromLog (logSeed C r j)).toFun y=_
  rw [h]
  have sq := congrArg (fun x : ℝ => (x:ℂ)) (sqrt_factor hy)
  dsimp only [physical,C] at *
  have en : -(2*Real.pi)*y= -(2*Real.pi*y) := by ring
  simp only [Real.rpow_zero,mul_one,Complex.ofReal_mul,en] at sq ⊢
  linear_combination (norm := ring)
    (window j (Real.log (2*Real.pi*y)):ℂ)*(Real.exp (-(2*Real.pi*y)):ℂ)*
      modulation r (Real.log (2*Real.pi*y))*sq

end ImbalancedChen.Part3.OriginalRegularPreKuznetsovPolar20261113
end
