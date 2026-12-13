import V4MaassLogTest
import ImbalancedChen.Part3NormalizedCuspRawStripEnergy
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! F041.M.strip: the arbitrary quotient L² vector, not a smooth
eigenfunction, has square-integrable logarithmic zero mode on every
tail with finite lower endpoint. -/
namespace ImbalancedChen.Part3.ActualLogHorocycleAdjoint20261112
noncomputable section
open Set Filter MeasureTheory Complex Matrix
open scoped MatrixGroups UpperHalfPlane Topology
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open NormalizedCuspHighTailMeasure20261026b NormalizedCuspCompactQuotientLp20261026b
open MaassWeightedCoordinateL220261024zz ActualMaassFourierODE20261026a
open CanonicalHighStripRawEnergy20261026b CanonicalTensorHyperbolicLaplacianForm20261024z
open NormalizedCuspCompactFourierFubini20261026b
open ActualCompactBruhatKernel20261025a (horizontalPoint)
attribute [local instance] Measure.Subtype.measureSpace

set_option maxHeartbeats 1600000 in
theorem v4_actual_logMean_memLp_tail
    (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (V : QuotientL2 N) (R : ℝ) :
    MemLp (logMean N g V) 2 ((volume : Measure ℝ).restrict (Ioi R)) := by
  let Y := Real.exp R
  have hY : 0 < Y := Real.exp_pos _
  let T := normalizedCuspQuotientMap N (NeZero.pos N) g
  let lift : ℝ × ℝ → ℍ := fun p =>
    ⟨⟨p.1, max Y p.2⟩, hY.trans_le (le_max_left _ _)⟩
  have hlift : Continuous lift := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun p : ℝ × ℝ => (⟨p.1, max Y p.2⟩ : ℂ))
    simp_rw [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_const.max continuous_snd)).mul
        continuous_const)
  let F : ℝ × ℝ → ℂ := fun p => V (T (lift p))
  have hF : StronglyMeasurable F :=
    (Lp.stronglyMeasurable V).comp_measurable
      ((normalizedCuspQuotientMap_measurable N (NeZero.pos N) g).comp hlift.measurable)
  have hraw := normalized_cusp_quotient_raw_strip_energy N (NeZero.pos N) g
    V (Lp.memLp V) hY
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let η : Measure ℝ := volume.restrict (Ioi Y)
  have hraw' : Integrable (fun p : ℝ × ℝ =>
      p.2⁻¹^2 * ‖chartPullback (V ∘ T) p‖^2) (μ.prod η) := by
    rw [show μ.prod η = Measure.map cellInclusion
      ((volume : Measure PeriodCell).prod η) from (cellInclusion_map Y).symm]
    exact cellInclusion_measurableEmbedding.integrable_map_iff.mpr hraw
  have hpoint (x y : ℝ) (hy : Y < y) :
      chartPullback (V ∘ T) (x,y) = F (x,y) := by
    have hp : (x,y) ∈ upperChart := hY.trans hy
    simp only [chartPullback, dif_pos hp, Function.comp_apply, F, lift,
      max_eq_right hy.le]
  have henergy : Integrable (fun p : ℝ × ℝ =>
      p.2⁻¹^2 * ‖F p‖^2) (μ.prod η) := by
    apply hraw'.congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioi : ∀ᵐ y ∂η, y ∈ Ioi Y)] with p hp
    rw [hpoint p.1 p.2 hp]
  let c : ℝ → ℂ := fun y => ∫ x, F (x,y) ∂μ
  have hc : StronglyMeasurable c := hF.integral_prod_left'
  have hrow (y : ℝ) (hy : Y < y) :
      c y = frameFourier N (NeZero.pos N) g V 0 y := by
    rw [frameFourier_positive_height _ _ _ _ _ (hY.trans hy)]
    change (∫ x in Icc (0 : ℝ) 1, F (x,y)) = _
    rw [← restrict_Ico_eq_restrict_Icc]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    simp [F, lift, T, max_eq_right hy.le, normalizedCuspQuotientMap,
      frameAction, horizontalPoint]
  have hbound : ∀ᵐ y ∂η, y⁻¹^2 * ‖c y‖^2 ≤
      ∫ x, y⁻¹^2 * ‖F (x,y)‖^2 ∂μ := by
    filter_upwards [henergy.prod_left_ae, ae_restrict_mem measurableSet_Ioi] with y hi hy
    have hy0 : 0 < y := hY.trans hy
    have hs : Integrable (fun x => ‖F (x,y)‖^2) μ := by
      have H := hi.const_mul (y^2)
      apply H.congr
      apply ae_of_all
      intro x
      field_simp [hy0.ne']
    let f : ℝ → ℂ := fun x => F (x,y)
    have hxy : Measurable (fun x : ℝ => (x,y)) := by fun_prop
    have hf : StronglyMeasurable f := hF.comp_measurable hxy
    have hlp : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hs :
        MemLp f 2 μ).mono_measure (Measure.restrict_mono_set _ Ioc_subset_Icc_self)
    let h01 : (0 : ℝ) < 1 := zero_lt_one
    have hparse := _root_.hasSum_sq_fourierCoeffOn h01 hlp
    have hb : ‖_root_.fourierCoeffOn h01 f 0‖^2 ≤
        ((1 : ℝ) - 0)⁻¹ • ∫ x in (0 : ℝ)..1, ‖f x‖^2 := by
      rw [← hparse.tsum_eq]
      exact hparse.summable.le_tsum (0 : ℤ)
        (fun n _ => sq_nonneg ‖_root_.fourierCoeffOn h01 f n‖)
    have hcoeff : _root_.fourierCoeffOn h01 f 0 = c y := by
      rw [_root_.fourierCoeffOn_eq_integral]
      simp only [sub_zero, div_one, one_smul, neg_zero, fourier_zero]
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    have hnorm : ‖c y‖^2 ≤ ∫ x, ‖F (x,y)‖^2 ∂μ := by
      rw [hcoeff, sub_zero, inv_one, one_smul,
        intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hb
      exact hb
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
  have hcenergy : Integrable (fun y => y⁻¹^2 * ‖c y‖^2) η := by
    apply henergy.integral_prod_right.mono_nonneg
      ((measurable_id.inv.pow_const 2).stronglyMeasurable.mul
        (hc.norm.pow 2)).aestronglyMeasurable
    · exact ae_of_all _ (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · exact hbound
  have hphys : IntegrableOn (fun y => y⁻¹^2 *
      ‖frameFourier N (NeZero.pos N) g V 0 y‖^2) (Ioi Y) := by
    apply hcenergy.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [hrow y hy]
  have himage : Real.exp '' Ioi R = Ioi Y := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact Real.exp_lt_exp.mpr hu
    · intro hy
      have hp : 0 < y := hY.trans hy
      refine ⟨Real.log y, ?_, Real.exp_log hp⟩
      apply Real.exp_lt_exp.mp
      rw [Real.exp_log hp]
      exact hy
  have hj := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f := Real.exp) (f' := Real.exp) measurableSet_Ioi
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
    Real.exp_injective.injOn
    (fun y => y⁻¹^2 * ‖frameFourier N (NeZero.pos N) g V 0 y‖^2)).mp
      (by rw [himage]; exact hphys)
  apply (memLp_two_iff_integrable_sq_norm
    (v4_actual_logMean_locallyIntegrable N g V).aestronglyMeasurable.restrict).mpr
  apply hj.congr
  apply ae_of_all
  intro u
  have he : Real.exp (-(u/2))^2 = (Real.exp u)⁻¹ := by
    rw [pow_two, ← Real.exp_add, show -(u/2) + -(u/2) = -u by ring, Real.exp_neg]
  change |Real.exp u| • ((Real.exp u)⁻¹^2 *
    ‖frameFourier N (NeZero.pos N) g V 0 (Real.exp u)‖^2) =
    ‖logMean N g V u‖^2
  rw [logMean, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow, he, abs_of_pos (Real.exp_pos u), smul_eq_mul]
  field_simp [Real.exp_ne_zero u]

#print axioms v4_actual_logMean_memLp_tail
end
end ImbalancedChen.Part3.ActualLogHorocycleAdjoint20261112
