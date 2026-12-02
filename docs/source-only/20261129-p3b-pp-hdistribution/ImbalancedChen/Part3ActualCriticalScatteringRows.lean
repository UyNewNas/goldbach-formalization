import ImbalancedChen.Part3ActualCriticalScatteringReciprocity
import ImbalancedChen.Part3ActualCuspDenominatorClasses
import ImbalancedChen.Part3ActualNativeSpatialContinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Recover the coefficients of a physical reflected cusp-column expansion
from its two exact height powers. -/
noncomputable section
open Set Filter Topology Complex Matrix Matrix.SpecialLinearGroup UpperHalfPlane MeasureTheory
open scoped MatrixGroups UpperHalfPlane BigOperators ComplexConjugate

namespace ImbalancedChen.Part3.ActualReflectedCuspSpans20261110

open ActualCriticalCuspEvaluation20261110 ActualCharacterCuspExpansion20261110
open ActualYoungCriticalCusps20261110

def nativeColumn (N : ℕ) [NeZero N] (t : ℝ) (a : CuspRowClass N) : ℍ → ℂ :=
  cuspFamily N (nativeCuspEquiv N a) (criticalPoint t)

end ImbalancedChen.Part3.ActualReflectedCuspSpans20261110

namespace ImbalancedChen.Part3.ActualCriticalScatteringUnitarity20261110

open ActualReflectedCuspSpans20261110 ActualCriticalScatteringEntry20261110
open ActualCriticalScatteringReciprocity20261110
open ActualCriticalCuspEvaluation20261110 ActualCharacterCuspExpansion20261110
open ActualYoungCriticalCusps20261110 ActualContinuousSpatialProfiles20261110
open Gamma0GeneralCuspUnitPeriod20261025a
open PrincipalRealPositiveC20261202 (horizontalPoint)

local instance (N : ℕ) : DecidableEq (CuspRowClass N) := Classical.decEq _

def scatteringMatrix (N : ℕ) [NeZero N] (t : ℝ) : Matrix (CuspRowClass N) (CuspRowClass N) ℂ :=
  fun a b => continuedEntry N (NeZero.pos N) (classFrame a) (classFrame b) (criticalPoint t)

private theorem critical_regular (t : ℝ) :
    1/2 ≤ (criticalPoint t).re ∧ criticalPoint t ≠ 0 ∧ criticalPoint t ≠ 1 := by
  have h : (criticalPoint t).re = 1/2 := by norm_num [criticalPoint,Complex.mul_re]
  refine ⟨h.ge,?_,?_⟩ <;> intro e <;> norm_num [e] at h

private theorem reflected_point (t : ℝ) : criticalPoint (-t) = 1-criticalPoint t := by
  unfold criticalPoint
  push_cast
  ring

private theorem separate_powers {s a b c d : ℂ} (hs : s ≠ 0) (h1 : 1-s ≠ 0) (hd : 2*s-1 ≠ 0)
    (h : ∀ y : ℝ, 0 < y → a*(y : ℂ)^s+b*(y : ℂ)^(1-s) =
      c*(y : ℂ)^s+d*(y : ℂ)^(1-s)) : a = c ∧ b = d := by
  have hv : a+b = c+d := by simpa using h 1 zero_lt_one
  have hp (v : ℂ) (hv : v ≠ 0) : HasDerivAt (fun y : ℝ => (y : ℂ)^v) v 1 := by
    simpa only [Complex.ofReal_one, Complex.one_cpow, mul_one] using
      hasDerivAt_ofReal_cpow_const (x := 1) (by norm_num) hv
  have p := hp s hs
  have q := hp (1-s) h1
  have hL := (p.const_mul a).add (q.const_mul b)
  have hR := (p.const_mul c).add (q.const_mul d)
  have he : (fun y : ℝ => c*(y : ℂ)^s+d*(y : ℂ)^(1-s)) =ᶠ[𝓝 1]
      (fun y : ℝ => a*(y : ℂ)^s+b*(y : ℂ)^(1-s)) := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with y hy using (h y hy).symm
  have hv' : a*s+b*(1-s) = c*s+d*(1-s) := by
    exact (hL.congr_of_eventuallyEq he).unique hR
  have hk : (a-c)*(2*s-1) = 0 := by linear_combination hv' - (1-s)*hv
  have hac := sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_right hd)
  rw [hac] at hv
  exact ⟨hac,add_left_cancel hv⟩

theorem column_mean (N : ℕ) [NeZero N] (t : ℝ) (a b : CuspRowClass N)
    (y : ℝ) (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, nativeColumn N t a
      (normalizedScaling N (NeZero.pos N) (classFrame b) • horizontalPoint y hy x)) =
      (1 : Matrix (CuspRowClass N) (CuspRowClass N) ℂ) a b*(y : ℂ)^(criticalPoint t) +
        scatteringMatrix N t a b*(y : ℂ)^(1-criticalPoint t) := by
  classical
  have HG : nativeFrameOrbit N (classFrame b) = nativeFrameOrbit N (classFrame a) ↔ b = a :=
    (nativeCuspEquiv N).injective.eq_iff
  have hI : ActualParabolicScatteringRows20261110.incoming N (classFrame a) (classFrame b)
      (criticalPoint t) y = (1 : Matrix (CuspRowClass N) (CuspRowClass N) ℂ) a b*
        (y : ℂ)^(criticalPoint t) := by
    by_cases e : a = b <;> simp [ActualParabolicScatteringRows20261110.incoming,HG,Matrix.one_apply,e,eq_comm]
  have hn : nativeCuspEquiv N a = nativeFrameOrbit N (classFrame a) := rfl
  simpa only [nativeColumn, hn, scatteringMatrix,hI] using
    critical_native_constant_term N (NeZero.pos N) (classFrame a) (classFrame b) t y hy

theorem row_equations (N : ℕ) [NeZero N] (t : ℝ) (ht : t ≠ 0)
    (a : CuspRowClass N) (u : CuspRowClass N → ℂ)
    (h : ∀ z : ℍ, nativeColumn N t a z = ∑ k, u k*nativeColumn N (-t) k z)
    (b : CuspRowClass N) :
    (1 : Matrix (CuspRowClass N) (CuspRowClass N) ℂ) a b =
        ∑ k, u k*scatteringMatrix N (-t) k b ∧ scatteringMatrix N t a b = u b := by
  let s := criticalPoint t
  obtain ⟨_,hs,h1⟩ := critical_regular t
  have hd : 2*s-1 ≠ 0 := by
    intro e
    have H := congrArg Complex.im e
    simp [s,criticalPoint,Complex.mul_im,Complex.mul_re] at H
    exact ht (by linarith)
  apply separate_powers hs (sub_ne_zero.mpr (Ne.symm h1)) hd
  intro y hy
  let Z := fun x : ℝ => normalizedScaling N (NeZero.pos N) (classFrame b) • horizontalPoint y hy x
  have hZ : Continuous Z := by
    change Continuous (fun x : ℝ => SpecialLinearGroup.mapGL ℝ
      (normalizedScaling N (NeZero.pos N) (classFrame b)) • horizontalPoint y hy x)
    apply (continuous_const_smul _).comp
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (⟨x,y⟩ : ℂ))
    have hxy : (fun x : ℝ => (⟨x,y⟩ : ℂ)) =
        fun x : ℝ => (x : ℂ) + (y : ℂ)*Complex.I := by
      funext x
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [hxy]
    exact Complex.continuous_ofReal.add_const _
  have hc (k : CuspRowClass N) : Continuous (nativeColumn N (-t) k) := by
    unfold nativeColumn cuspFamily
    exact native_spatial _ _
  have hlin : (∫ x in (0 : ℝ)..1, nativeColumn N t a (Z x)) =
      ∑ k, u k*(∫ x in (0 : ℝ)..1, nativeColumn N (-t) k (Z x)) := by
    simp_rw [h]
    have hi (k : CuspRowClass N) : IntervalIntegrable
        (fun x : ℝ => u k * nativeColumn N (-t) k (Z x)) volume 0 1 :=
      (((hc k).comp hZ).const_mul (u k)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum (fun k _ => hi k)]
    simp only [intervalIntegral.integral_const_mul]
  change (∫ x in (0 : ℝ)..1, nativeColumn N t a
      (normalizedScaling N (NeZero.pos N) (classFrame b) • horizontalPoint y hy x)) =
    ∑ k, u k*(∫ x in (0 : ℝ)..1, nativeColumn N (-t) k
      (normalizedScaling N (NeZero.pos N) (classFrame b) • horizontalPoint y hy x)) at hlin
  rw [column_mean] at hlin
  simp_rw [column_mean N (-t) _ b y hy,reflected_point,show 1-(1-criticalPoint t) = criticalPoint t by ring] at hlin
  rw [hlin,Finset.sum_mul]
  conv_rhs => rw [add_comm]
  simp_rw [mul_add,← mul_assoc,Finset.sum_add_distrib]
  congr 1
  simp [Matrix.one_apply,ite_mul,mul_ite]

theorem reflected_adjoint (N : ℕ) [NeZero N] (t : ℝ) :
    scatteringMatrix N (-t) = (scatteringMatrix N t).conjTranspose := by
  ext a b
  exact critical_entry_adjoint N (NeZero.pos N) (classFrame a) (classFrame b) t

end ImbalancedChen.Part3.ActualCriticalScatteringUnitarity20261110
end
