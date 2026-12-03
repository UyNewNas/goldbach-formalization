import ImbalancedChen.Part3LogHorocycleLaplaceBoundary
import ImbalancedChen.Part3ActualCompactPacketParameter
import ImbalancedChen.Part3ActualIncompleteEisensteinGram
import ImbalancedChen.Part3ActualLogHeightCutoff
import ImbalancedChen.Part3ActualMarkedLogAdjoint
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Group.Tannery

/-! Initial unfolding of the continued native column tested against
an actual compact quotient packet. Both limits use the very same
physical zero-mode series with its signed-row factor one half. -/
namespace ImbalancedChen.Part3.ActualInitialHorocycleLaplace20261112

noncomputable section
open Set Filter Topology MeasureTheory Complex UpperHalfPlane Matrix
open scoped UpperHalfPlane MatrixGroups Distributions ComplexConjugate ENNReal
open ActualCompactPacketParameter20261112 ActualMarkedHorocycleSupport20261112
open ActualLogHorocycleAdjoint20261112 LogHorocycleLaplaceBoundary20261112
open SmoothZeroHeightSeedProfiles20261026b AllNormalizedCuspAnnihilator20261026b
open ActualIncompleteEisensteinTransform20261110 OriginalFrameZeroSeedMellin20261027
open ActualYoungCriticalCusps20261110 ActualCharacterCuspExpansion20261110
open ActualRegularEisensteinQuotient20261110
open NativeAllCuspEisenstein20261026b NativeCuspCompactMellinSynthesis20261027
open RadialWeightedCutoffDensity20261025a
open Gamma0EffectiveActionKernel20261024z Gamma0ComplexL1PoincareUnfolding20261025a
open Gamma0EffectiveFiniteUnfolding20261025a
open GammaInfinityTranslationStrip20261025a ActualInfinityKloostermanSeed20261025a
open private rowHeight exp_rowHeight_eq_seed from ImbalancedChen.Part3NativeCuspCompactMellinSynthesis
open private chart Active stripPair stripPair_bijective stripPair_height from ImbalancedChen.Part3OriginalFrameZeroSeedMellin
open private frameZeroSeed_memLp_two from ImbalancedChen.Part3ActualFrameZeroSeedMellinResidue
open Gamma0QuotientCellPushforward20261025a Gamma0CarrierAESection20261025a
open Gamma0CarrierMeasurableInverse20261025a Gamma0QuotientConullTransport20261025a
open NormalizedCuspCompactFourierFubini20261026b NormalizedCuspCompactPoincare20261026b

private def logTest (s : ℂ) (n : ℕ) : LogTest :=
  ⟨fun u => (cutoff n u : ℂ)*kernel s u,
   (Complex.ofRealCLM.contDiff.comp (cutoff_smooth n)).mul (by
     unfold kernel
     have C : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
     exact (contDiff_const.mul C).cexp),
   ((cutoff_compact n).comp_left (show ((0 : ℝ) : ℂ)=0 by simp)).mul_right,subset_univ _⟩

private def P (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (s : ℂ) (n : ℕ) :=
  zeroPoincare N g (fromLog (logTest s n)).toHeightSeed

private theorem row_formula (s : ℂ) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    (fromLog (logTest s n)).toFun y =
      (cutoff n (Real.log y) : ℂ)*Complex.exp (s*(Real.log y : ℂ)) := by
  let u := Real.log y
  have X := fromLog_exp (logTest s n) u
  rw [Real.exp_log hy] at X
  rw [X]
  change (Real.exp (u/2) : ℂ)*((cutoff n u : ℂ)*kernel s u) = _
  rw [mul_left_comm,Complex.ofReal_exp,kernel,← Complex.exp_add]
  push_cast
  congr 2
  ring

private theorem initial_regular {s : ℂ} (hs : 1 < s.re) : s ≠ 0 ∧ s ≠ 1 := by
  constructor <;> intro e <;> norm_num [e] at hs

private theorem rows (N : ℕ) [NeZero N] (g : SL(2,ℤ)) {s : ℂ} (hs : 1 < s.re)
    (z : reducedCarrier N) :
    Tendsto (fun n => P N g s n (reducedProjection N z)) atTop
      (𝓝 (column (nativeFrameOrbit N g) s (reducedProjection N z))) ∧
    ∀ n, ‖P N g s n (reducedProjection N z)‖ ≤
      ‖column (nativeFrameOrbit N g) (s.re : ℂ) (reducedProjection N z)‖ := by
  classical
  let hN : 0 < N := NeZero.pos N
  let y (v : AllowedPair N g) := rowHeight N hN g z v
  let R (v : AllowedPair N g) (u : ℂ) := cexp (u * (Real.log (y v) : ℂ))
  let W (n : ℕ) (v : AllowedPair N g) := (cutoff n (Real.log (y v)) : ℂ) * R v s
  have eqP (n : ℕ) : P N g s n (reducedProjection N z) = (1/2 : ℂ)*∑' v,W n v := by
    let φ := fromLog (logTest s n)
    let E := Equiv.ofBijective (stripPair N hN g z) (stripPair_bijective N hN g z)
    let U (v : AllowedPair N g) := φ.toFun (y v)
    let f (q : effectiveGamma0 N) := φ.toFun (chart N hN g (effectiveRepresentative N q) z).im
    have hE (q : Active N hN g z × Bool) : U (E q) = f q.1.1 :=
      congrArg φ.toFun (stripPair_height N hN g z q)
    have h := (native_signed_row_mellin N hN g φ s.re hs z).1
    have hsum : Summable (fun q : Active N hN g z × Bool => f q.1.1) :=
      (E.summable_iff.mpr h).congr hE
    have hfold : (∑' v, U v) = 2 * (∑' q : Active N hN g z, f q.1) := by
      rw [← E.tsum_eq U]
      simp_rw [hE]
      rw [hsum.tsum_prod, ← tsum_mul_left]
      apply tsum_congr
      intro q
      simp [tsum_fintype, two_mul]
    calc
      _ = ∑' q : Active N hN g z, f q.1 := by
        rw [P, zeroPoincare, complexPoincare_projection, complexSeedTrace]
        let S : Set (effectiveGamma0 N) := {q | chart N hN g (effectiveRepresentative N q) z ∈ strip}
        change (∑' q : effectiveGamma0 N, translatedSeed N (physicalFrameSeed N (NeZero.pos N) g 0 φ.toFun) q z) =
          ∑' q : S, f q.1
        rw [tsum_subtype]
        apply tsum_congr
        intro q
        change strip.indicator (fourierRadialSeed 0 φ.toFun)
          (chart N hN g (effectiveRepresentative N q) z) = S.indicator f q
        by_cases hq : q ∈ S
        · have hm : chart N hN g (effectiveRepresentative N q) z ∈ strip := hq
          rw [indicator_of_mem hq, indicator_of_mem hm]
          simp [fourierRadialSeed, f]
        · have hm : chart N hN g (effectiveRepresentative N q) z ∉ strip := hq
          rw [indicator_of_notMem hq, indicator_of_notMem hm]
      _ = (1/2 : ℂ)*∑' v,U v := by rw [hfold]; ring
      _ = _ := congrArg (fun a : ℂ => (1/2:ℂ) * a) (tsum_congr fun v =>
        row_formula s n (show 0 < y v from UpperHalfPlane.im_pos _))
  let B (v : AllowedPair N g) := Real.exp (s.re * Real.log (y v))
  have hnorm (v : AllowedPair N g) (u : ℂ) (hu : u.re = s.re) : ‖R v u‖ = B v := by
    simp [B, R, Complex.norm_exp, Complex.mul_re, hu]
  have HB : Summable B := by
    refine ((nativeRow_norm_summable N g s hs z).mul_left ‖widthFactor N g s‖).congr fun v => ?_
    rw [← norm_mul, ← exp_rowHeight_eq_seed N hN g z v s]
    exact hnorm v s rfl
  have bound (n : ℕ) (v : AllowedPair N g) : ‖W n v‖ ≤ B v := by
    change ‖(cutoff n (Real.log (y v)) : ℂ) * R v s‖ ≤ B v
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoff_range n _).1, hnorm v s rfl]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (cutoff_range n _).2
  have T := tendsto_tsum_of_dominated_convergence HB (f := W) (g := fun v => R v s)
    (fun v => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_cutoff_eq_one (Real.log (y v))] with n hn
      simp only [W,hn,Complex.ofReal_one,one_mul])) (Eventually.of_forall bound)
  have eqColumn (u : ℂ) (hu : 1 < u.re) : column (nativeFrameOrbit N g) u (reducedProjection N z) =
      (1/2 : ℂ)*∑' v, R v u :=
    (column_up _ (initial_regular hu) z).trans ((cuspFamily_initial N g u hu z).trans
      (cuspEisenstein_eq_normalizedRow_sum N hN g u z))
  have hRe (v : AllowedPair N g) : R v (s.re : ℂ) = (B v : ℂ) := by
    simp [R, B, Complex.ofReal_exp, Complex.ofReal_mul]
  refine ⟨by simpa only [eqP, eqColumn s hs] using T.const_mul (1/2 : ℂ), ?_⟩
  intro n
  rw [eqP, eqColumn (s.re : ℂ) (by simpa using hs)]
  simp_rw [hRe]
  rw [← Complex.ofReal_tsum, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun v => (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (tsum_of_norm_bounded HB.hasSum (bound n)) (norm_nonneg _)

private theorem height_test (N : ℕ) [NeZero N] (g : SL(2,ℤ)) {V : Gamma0OrbitSpace N → ℂ}
    (hV : MemLp V 2 (carrierPushforward N)) (s : ℂ) (n : ℕ) :
    (∫ q,star (V q)*P N g s n q ∂carrierPushforward N) =
      ∫ u, (cutoff n u : ℂ)*(kernel s u*star (logMean N g V u)) := by
  let f := logTest s n
  let ψ := fromLog f
  let v := hV.toLp V
  let W := frameZeroSeedL2 N (NeZero.pos N) g ψ.toHeightSeed
  have H := congrArg conj (tested_logMean N g v f).2
  rw [← integral_conj,inner_conj_symm] at H
  calc
    _ = inner ℂ v W := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hV.coeFn_toLp,original_frameZeroSeedL2_ae_representative N (NeZero.pos N) g ψ] with q hv hw
      simp only [W,v,RCLike.inner_apply',← Complex.star_def,hv,hw,P,zeroPoincare,ψ,f]
    _ = _ := by
      rw [show inner ℂ v W = _ from H]
      apply integral_congr_ae
      filter_upwards [logMean_congr N g (Lp.memLp v) hV hV.coeFn_toLp] with u hu
      change logMean N g v u = logMean N g V u at hu
      have heval : f u = (cutoff n u : ℂ) * kernel s u := rfl
      simp only [map_mul,← Complex.star_def,star_star,heval,hu,mul_assoc]

theorem initial_laplace (N : ℕ) [NeZero N] (g : SL(2,ℤ)) {V : Gamma0OrbitSpace N → ℂ}
    (hV : MemLp V 2 (carrierPushforward N)) (hc : supportedInQuotientCompact N V)
    (hzero : (ℂ ∙ Gamma0ActualConstantMode20261025a.constantL2 N).starProjection (hV.toLp V)=0)
    {s : ℂ} (hs : 1 < s.re) :
    spatial (nativeFrameOrbit N g) V s = laplace (logMean N g V) s := by
  let : IsFiniteMeasure (carrierPushforward N) := ⟨carrierPushforward_finite N⟩
  let a := nativeFrameOrbit N g
  have I := hV.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hH := (memLp_congr_ae (mean_zero_adjoint N g hV hzero)).mp
    (Lp.memLp ((ActualLogHorocycleAdjoint20261112.synthesis N g).adjoint (hV.toLp V)))
  obtain ⟨A,hA⟩ := compact_logMean_cutoff N g hc
  have J := laplace_integrable hH hA (show 1/2 < s.re by linarith)
  have cutmeas (n : ℕ) : AEStronglyMeasurable (fun u => (cutoff n u : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (cutoff_smooth n).continuous).aestronglyMeasurable
  have T := tendsto_integral_of_dominated_convergence
    (F := fun n u => (cutoff n u : ℂ)*(kernel s u*star (logMean N g V u)))
    (f := fun u => kernel s u*star (logMean N g V u))
    (fun u => ‖kernel s u*star (logMean N g V u)‖)
    (fun n => (cutmeas n).mul J.1) J.norm (fun n => ae_of_all _ (fun u => by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (cutoff_range n u).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_range n u).2))
    (ae_of_all _ (fun u => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_cutoff_eq_one u] with n hn
      simp only [hn,Complex.ofReal_one,one_mul])))
  have rowAE : ∀ᵐ q ∂carrierPushforward N, Tendsto (fun n => P N g s n q) atTop (𝓝 (column a s q)) ∧
      ∀ n, ‖P N g s n q‖ ≤ ‖column a (s.re : ℂ) q‖ := by
    filter_upwards [reducedProjection_range_ae N] with q hq
    obtain ⟨z,rfl⟩ := hq
    exact rows N g hs z
  obtain ⟨K,hK,HV⟩ := hc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    (native_regular_profile a (s.re : ℂ) (initial_regular (by simpa using hs)).1
      (initial_regular (by simpa using hs)).2).1.continuousOn
  have UB (q : Gamma0OrbitSpace N) : ‖V q‖*‖column a (s.re : ℂ) q‖ ≤ max C 0*‖V q‖ := by
    by_cases e : V q=0
    · simp [e]
    · obtain ⟨z,hz,rfl⟩ := HV e
      rw [column_up a (initial_regular (by simpa using hs)),mul_comm (max C 0)]
      exact mul_le_mul_of_nonneg_left ((hC z hz).trans (le_max_left _ _)) (norm_nonneg _)
  have W := tendsto_integral_of_dominated_convergence (μ := carrierPushforward N)
    (F := fun n q => star (V q)*P N g s n q)
    (f := fun q => star (V q)*column a s q)
    (fun q => max C 0*‖V q‖)
    (fun n => hV.1.star.mul (frameZeroSeed_memLp_two N (NeZero.pos N) g (fromLog (logTest s n)).toHeightSeed).1)
    (I.norm.const_mul (max C 0)) (fun n => rowAE.mono (fun q hq => by
      rw [norm_mul,norm_star]
      exact (mul_le_mul_of_nonneg_left (hq.2 n) (norm_nonneg _)).trans (UB q)))
    (rowAE.mono (fun q hq => hq.1.const_mul (star (V q))))
  exact tendsto_nhds_unique W (T.congr (fun n => (height_test N g hV s n).symm))

end
end ImbalancedChen.Part3.ActualInitialHorocycleLaplace20261112
