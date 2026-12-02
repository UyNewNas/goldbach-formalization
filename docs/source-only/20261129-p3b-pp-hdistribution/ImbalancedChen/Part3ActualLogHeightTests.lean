import ImbalancedChen.Part3ActualCompactHeightMellinMoments
import ImbalancedChen.Part3ActualFrameZeroSeedMellinResidue
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Batteries.Tactic.OpenPrivate

/-! Compact logarithmic tests for the physical zero-mode pairing. -/
namespace ImbalancedChen.Part3.ActualLogHorocycleAdjoint20261112

noncomputable section
open Set Filter MeasureTheory Complex Matrix
open scoped MatrixGroups UpperHalfPlane Topology Distributions ContDiff
open ActualHorocycleSynthesisBound20261112 AngularFourierUnitary20261026b
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open SmoothZeroHeightSeedProfiles20261026b AllNormalizedCuspAnnihilator20261026b
open NormalizedCuspCompactPoincare20261026b NormalizedCuspCompactFourierFubini20261026b
open CompactHeightMellinInversion20261027 Gamma0ComplexL1PoincareUnfolding20261025a
open CanonicalTensorHyperbolicLaplacianForm20261024z CompactCuspQuotientGeometricPairing20261025a
open private chartPair chartPair_coord chartPair_support chartPair_horizontal
  from ImbalancedChen.Part3ActualFrameL2Fourier
open private exp_substitution from ImbalancedChen.Part3ActualCompactHeightMellinMoments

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
    · have hLog : ContDiffAt ℝ ∞ Real.log y := Real.contDiffAt_log.mpr h.ne'
      apply ((Complex.ofRealCLM.contDiff.contDiffAt.comp y
        (Real.contDiff_exp.contDiffAt.comp y (hLog.div_const 2))).mul
        (f.contDiff.contDiffAt.comp y hLog)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with z hz
      exact if_pos hz
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      have hy : y ∉ K := fun e => h (pos e)
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
      by_contra he
      exact hz (back_support f he)
  exact ⟨⟨back f,D.continuous,HasCompactSupport.of_support_subset_isCompact hK (back_support f),ht.trans pos⟩,D⟩

@[simp] theorem fromLog_exp (f : LogTest) (u : ℝ) :
    (fromLog f).toFun (Real.exp u) = (Real.exp (u/2) : ℂ)*f u := by
  change back f _ = _
  simp [back,Real.exp_pos]

def testEmbedding : LogTest →ₗ[ℂ] RealL2 where
  toFun f := (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem test_ae (f : LogTest) : testEmbedding f =ᵐ[volume] (f : ℝ → ℂ) :=
  (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).coeFn_toLp

theorem test_dense : DenseRange testEmbedding := by
  apply (Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := (volume : Measure ℝ)) (p := 2) (by norm_num)).mono
  rintro v ⟨f,e,hc,hd⟩
  let φ : LogTest := ⟨f,hd,hc,subset_univ _⟩
  exact ⟨φ,Lp.ext ((test_ae φ).trans e.symm)⟩

theorem logVector_fromLog (f : LogTest) : logVector (fromLog f) = testEmbedding f := by
  apply Lp.ext
  filter_upwards [((logSchwartz (fromLog f) (1/2)).memLp 2).coeFn_toLp,test_ae f] with u hu hv
  rw [show logVector (fromLog f) u = _ from hu,hv,logSchwartz_apply,tiltedLogProfile,fromLog_exp]
  rw [Complex.ofReal_exp,← mul_assoc,← Complex.exp_add]
  push_cast
  ring_nf
  simp

def logMean (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (V : Gamma0OrbitSpace N → ℂ) (u : ℝ) : ℂ :=
  (Real.exp (-(u/2)) : ℂ)*frameFourier N (NeZero.pos N) g V 0 (Real.exp u)

private theorem transformed_test (f : LogTest) (F : ℝ → ℂ) (u : ℝ) :
    Real.exp u • (((Real.exp u)⁻¹^2 : ℝ) •
      (star ((fromLog f).toFun (Real.exp u))*F (Real.exp u))) =
      star (f u)*((Real.exp (-(u/2)) : ℂ)*F (Real.exp u)) := by
  have X : Real.exp u*((Real.exp u)⁻¹)^2*Real.exp (u/2) = Real.exp (-(u/2)) := by
    rw [show Real.exp u*((Real.exp u)⁻¹)^2 = (Real.exp u)⁻¹ by field_simp,
      ← Real.exp_neg,← Real.exp_add]
    congr 1
    ring
  have Y := congrArg Complex.ofReal X
  push_cast only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv] at Y
  simp only [Complex.real_smul,fromLog_exp,Complex.star_def,map_mul,Complex.conj_ofReal,
    Complex.ofReal_pow,Complex.ofReal_inv]
  rw [← Y]
  ring

theorem tested_logMean (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (V : QuotientL2 N) (f : LogTest) :
    Integrable (fun u => star (f u)*logMean N g V u) ∧
    inner ℂ (frameZeroSeedL2 N (NeZero.pos N) g (fromLog f).toHeightSeed) V =
      ∫ u,star (f u)*logMean N g V u := by
  let ψ := fromLog f
  let F := frameFourier N (NeZero.pos N) g V 0
  let G := fun y : ℝ => ((y⁻¹)^2 : ℝ) • (star (ψ.toFun y)*F y)
  have H : IntegrableOn G (Ioi (0 : ℝ)) := by
    let P := chartPair N (NeZero.pos N) g 0 ψ.toFun V
    let A := fun p => chartWeight p • P p
    have hStrip := (framePoincare_pairing_eq_strip N (NeZero.pos N) g 0 ψ.toFun
      ψ.continuous ψ.compact ψ.positive V (Lp.memLp V)).1
    have hP : Integrable P chartMeasure := chart_integrable_of_canonical_integrable _
      (hStrip.congr (ae_of_all _ fun z => (chartPair_coord N (NeZero.pos N) g 0 ψ.toFun V z).symm))
    have hA : IntegrableOn A upperChart (volume : Measure (ℝ × ℝ)) :=
      (integrable_withDensity_iff_integrable_smul chartWeight_measurable).mp hP
    have hProd : Integrable A ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]
      exact (integrableOn_iff_integrable_of_support_subset
        (chartPair_support N (NeZero.pos N) g 0 ψ.toFun V)).mp hA
    rw [← integrable_indicator_iff measurableSet_Ioi]
    exact hProd.integral_prod_right.congr (ae_of_all _
      (chartPair_horizontal N (NeZero.pos N) g 0 ψ.toFun V))
  have J : Integrable (fun u => Real.exp u • G (Real.exp u)) := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (f := Real.exp) (f' := Real.exp)
      MeasurableSet.univ (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn G
    simpa only [image_univ,Real.range_exp,integrableOn_univ,abs_of_pos (Real.exp_pos _)] using
      h.mp (by simpa only [image_univ,Real.range_exp] using H)
  have E : (fun u => Real.exp u • G (Real.exp u)) = fun u => star (f u)*logMean N g V u :=
    funext (transformed_test f F)
  refine ⟨E ▸ J,?_⟩
  calc
    inner ℂ (frameZeroSeedL2 N (NeZero.pos N) g ψ.toHeightSeed) V =
        ∫ q, star (complexPoincare N (physicalFrameSeed N (NeZero.pos N) g 0 ψ.toFun) q) *
          V q ∂carrierPushforward N := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [frameZeroSeedL2_ae N (NeZero.pos N) g ψ.toHeightSeed] with q hq
      simp only [RCLike.inner_apply', ← Complex.star_def, hq]
    _ = ∫ y in Ioi (0 : ℝ), G y :=
      framePoincare_pairing_eq_fourier N (NeZero.pos N) g 0 ψ.toFun
        ψ.continuous ψ.compact ψ.positive V (Lp.memLp V)
    _ = _ := by rw [exp_substitution, E]

end
end ImbalancedChen.Part3.ActualLogHorocycleAdjoint20261112
