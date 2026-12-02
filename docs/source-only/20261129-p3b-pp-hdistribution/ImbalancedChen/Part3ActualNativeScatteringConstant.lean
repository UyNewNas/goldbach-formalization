import ImbalancedChen.Part3ActualParabolicResidueExpansion
import ImbalancedChen.Part3NativeAllCuspEisensteinSpatialConvergence
import ImbalancedChen.Part3ActualNativeScatteringZeroPower
import ImbalancedChen.Part3ActualYoungCuspFamilyInitial
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The original two-cusp constant term on every physical height-y
unit horocycle on the initial half-plane. -/
namespace ImbalancedChen.Part3.ActualNativeScatteringConstant20261110

noncomputable section
open Complex Set MeasureTheory Filter Topology Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups UpperHalfPlane BigOperators
open PowerSeedFourierLaplaceFubini NativeCuspComplexPowerFourier20261027
open NativeCuspComplexPeriodization20261027 Gamma0GeneralCuspWidth20261025a
open Gamma0GeneralCuspUnitPeriod20261025a NativeAllCuspEisenstein20261026b
open NativeAllCuspEisensteinSpatialConvergence20261026b NativeCuspScatteringRowArithmetic20261027
open NativeCuspScatteringDirichlet20261027 ActualParabolicScatteringRows20261110
open ActualYoungCriticalCusps20261110 ActualCharacterCuspExpansion20261110
open PrincipalRealPositiveC20261202 (horizontalPoint)

private theorem weight_card (N : ℕ) (g h : SL(2,ℤ)) (c : ℕ) (s : ℂ) :
    denominatorWeight N g h c s * ((residueBlock N g h c).card : ℂ) =
      scatteringDirichletTerm N g h s c := by
  exact (scatteringDirichletTerm_eq_weighted_card N g h s c).symm

private theorem row_continuous (N : ℕ) (g h : SL(2,ℤ)) (c : ℕ) (s : ℂ) (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) : Continuous (outgoingRow N g h c s y) := by
  exact (continuous_finsetSum _ (fun d _ => (periodizedComplexPowerSeed_continuous hy s hs).comp
    (continuous_id.add_const (residueShift N h c d)))).const_mul _

theorem positive_row_mean (N : ℕ) (g h : SL(2,ℤ)) (c : ℕ+) (s : ℂ) (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, outgoingRow N g h c s y x) =
      scatteringDirichletTerm N g h s c * actualPowerFourier y 0 s := by
  have hr (d : ℕ) : (∫ x in (0 : ℝ)..1, periodizedComplexPowerSeed y s
      (x+residueShift N h c d)) = actualPowerFourier y 0 s := by
    simpa [fourierPhase] using shifted_periodizedComplexPowerSeed_fourier hy s hs 0
      (residueShift N h c d)
  simp only [outgoingRow,intervalIntegral.integral_const_mul]
  have hi (d : ℕ) : IntervalIntegrable
      (fun x : ℝ => periodizedComplexPowerSeed y s (x + residueShift N h c d))
      volume 0 1 :=
    ((periodizedComplexPowerSeed_continuous hy s hs).comp
      (continuous_id.add_const (residueShift N h c d))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum (fun d _ => hi d)]
  simp only [hr,Finset.sum_const,nsmul_eq_mul,← mul_assoc,weight_card]

private def segment : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
private instance : IsFiniteMeasure segment := ⟨by simp [segment]⟩

/-- Absolute interchange on the literal height-y unit horocycle. All
residue shifts lie in [0,1), so one compact periodized-kernel bound
multiplies the previously proved absolutely summable Dirichlet terms. -/
theorem horocycle_row_norms_summable (N : ℕ) (hN : 0 < N) (g h : SL(2,ℤ)) (s : ℂ)
    (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) :
    Summable (fun c : ℕ+ => ∫ x in Ioc (0 : ℝ) 1, ‖outgoingRow N g h c s y x‖) := by
  classical
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 2)).exists_bound_of_continuousOn
    (periodizedComplexPowerSeed_continuous hy s hs).continuousOn
  have hD := ((scatteringDirichletTerm_norm_summable N g h s hs).comp_injective
    PNat.coe_injective).mul_right C
  apply hD.of_nonneg_of_le (fun c => integral_nonneg (fun _ => norm_nonneg _))
  intro c
  have H (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      ‖outgoingRow N g h c s y x‖ ≤ ‖scatteringDirichletTerm N g h s c‖ * C := by
    have hw : 0 < (c : ℝ)*(cuspWidth N h : ℝ) := by
      exact_mod_cast Nat.mul_pos c.2 (cuspWidth_pos N hN h)
    have hshift (d : ℕ) (hd : d ∈ residueBlock N g h c) :
        x + residueShift N h c d ∈ Icc (0 : ℝ) 2 := by
      have hlt : (d : ℝ) < (c : ℝ)*(cuspWidth N h : ℝ) := by
        exact_mod_cast ((mem_residueBlock N g h c d).mp hd).1
      have hlu := (div_lt_one hw).mpr hlt
      have hnon : 0 ≤ (d : ℝ)/((c : ℝ)*(cuspWidth N h : ℝ)) := by positivity
      unfold residueShift
      exact ⟨add_nonneg hx.1.le hnon,by linarith [hx.2]⟩
    have hb := (Finset.sum_le_sum (fun d (hd : d ∈ residueBlock N g h c) =>
      hC _ (hshift d hd)))
    calc
      _ ≤ ‖denominatorWeight N g h c s‖ *
          ∑ d ∈ residueBlock N g h c, ‖periodizedComplexPowerSeed y s (x+residueShift N h c d)‖ := by
        rw [outgoingRow,norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ ‖denominatorWeight N g h c s‖ * ∑ _d ∈ residueBlock N g h c, C :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = _ := by rw [← weight_card,norm_mul,Complex.norm_natCast,Finset.sum_const,nsmul_eq_mul]; ring
  have hmass : segment.real univ = 1 := by simp [segment,measureReal_def]
  have hh : Integrable (outgoingRow N g h c s y) segment :=
    ((row_continuous N g h c s hs y hy).intervalIntegrable 0 1).1
  have Hb : ∀ᵐ x ∂segment, ‖outgoingRow N g h c s y x‖ ≤ ‖scatteringDirichletTerm N g h s c‖*C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact H x hx
  change (∫ x, ‖outgoingRow N g h c s y x‖ ∂segment) ≤
    ‖scatteringDirichletTerm N g h s c‖*C
  simpa only [integral_const,hmass,one_smul] using
    integral_mono_ae hh.norm (integrable_const (‖scatteringDirichletTerm N g h s c‖*C)) Hb

def scatteringEntry (N : ℕ) (g h : SL(2,ℤ)) (s : ℂ) : ℂ :=
  gammaFactor s * scatteringDirichletSeries N g h s

/-- The actual normalized two-cusp parabolic constant term. The diagonal
is the true cusp orbit delta. The outgoing coefficient uses exactly the
width-dependent Dirichlet series of the native row predicate. -/
theorem parabolic_constant_term (N : ℕ) [NeZero N] (hN : 0 < N) (g h : SL(2,ℤ))
    (s : ℂ) (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, cuspEisenstein N g s (normalizedScaling N hN h • horizontalPoint y hy x)) =
      incoming N g h s y + scatteringEntry N g h s * (y : ℂ)^(1-s) := by
  let E (x : ℝ) := cuspEisenstein N g s (normalizedScaling N hN h • horizontalPoint y hy x)
  have hec : Continuous E := by
    apply (cuspEisenstein_spatial_continuous N hN g s hs).comp
    change Continuous (fun x : ℝ =>
      Matrix.SpecialLinearGroup.mapGL ℝ (normalizedScaling N hN h) • horizontalPoint y hy x)
    apply (continuous_const_smul _).comp
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (⟨x,y⟩ : ℂ))
    have hxy : (fun x : ℝ => (⟨x,y⟩ : ℂ)) =
        fun x : ℝ => (x : ℂ) + (y : ℂ)*Complex.I := by
      funext x
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [hxy]
    exact Complex.continuous_ofReal.add_const _
  have hF (c : ℕ+) : Integrable (outgoingRow N g h c s y) segment :=
    ((row_continuous N g h c s hs y hy).intervalIntegrable 0 1).1
  have ht := integral_tsum_of_summable_integral_norm hF
    (horocycle_row_norms_summable N hN g h s hs y hy)
  have he (x : ℝ) : E x - incoming N g h s y = ∑' c : ℕ+, outgoingRow N g h c s y x := by
    dsimp only [E]
    rw [parabolic_residue_expansion N hN g h s hs y hy x]
    ring
  have hsum : (∫ x in (0 : ℝ)..1, E x - incoming N g h s y) =
      scatteringDirichletSeries N g h s * actualPowerFourier y 0 s := by
    calc
      _ = ∫ x, ∑' c : ℕ+, outgoingRow N g h c s y x ∂segment := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact integral_congr_ae (Filter.Eventually.of_forall he)
      _ = ∑' c : ℕ+, ∫ x, outgoingRow N g h c s y x ∂segment := ht.symm
      _ = (∑' c : ℕ+, scatteringDirichletTerm N g h s c) * actualPowerFourier y 0 s := by
        rw [← tsum_mul_right]
        apply tsum_congr
        intro c
        simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),segment] using
          positive_row_mean N g h c s hs y hy
      _ = _ := by
        rw [tsum_pnat_eq_tsum_of_eq_zero (f := scatteringDirichletTerm N g h s)
          (by simp [scatteringDirichletTerm]),← scatteringDirichletSeries_eq_tsum]
  rw [intervalIntegral.integral_sub (hec.intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,one_smul,actualPowerFourier_zero y hy s hs] at hsum
  change (∫ x in (0 : ℝ)..1, E x) = _
  unfold scatteringEntry
  linear_combination hsum

/-- The same formula for the genuine meromorphic family subsequently used
at the critical line, on its initial half-plane of absolute convergence. -/
theorem cuspFamily_initial_constant_term (N : ℕ) [NeZero N] (hN : 0 < N) (g h : SL(2,ℤ))
    (s : ℂ) (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, cuspFamily N (nativeFrameOrbit N g) s
      (normalizedScaling N hN h • horizontalPoint y hy x)) =
      incoming N g h s y + scatteringEntry N g h s * (y : ℂ)^(1-s) := by
  simp only [cuspFamily_initial N g s hs]
  exact parabolic_constant_term N hN g h s hs y hy


end
end ImbalancedChen.Part3.ActualNativeScatteringConstant20261110
