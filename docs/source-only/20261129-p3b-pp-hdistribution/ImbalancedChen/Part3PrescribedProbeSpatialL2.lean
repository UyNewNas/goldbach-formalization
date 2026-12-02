import ImbalancedChen.Part3PrescribedProbeSpatialOverlap
import ImbalancedChen.Part3ActualCuspOneFrickeVector

namespace ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202

noncomputable section

open Set Filter MeasureTheory
open scoped UpperHalfPlane ENNReal
open ActualContinuousPoincarePairing20261110
open ActualInfinityKloostermanSeed20261025a
open ActualCuspOneGeometricPairing20261112
open CompactCuspParabolicL220261025a
open CompactCuspQuotientGeometricPairing20261025a
open Gamma0ActualParabolicUnfolding20261025a
open Gamma0ComplexL1PoincareUnfolding20261025a
open Gamma0QuotientCellPushforward20261025a
open Gamma0CarrierMeasurableInverse20261025a (reducedProjection)
open Gamma0QuotientConullTransport20261025a
open InfinityZeroActualQuotientGeometricAssembly20261026b
open InfinityZeroArithmetic20261025a
open OriginalContinuousPoincarePackets20261110 (scaledSeed scaled_test)
open PrescribedLogTensorWindows20261112
open private compact_cusp_trace_reindex from ImbalancedChen.Part3CompactCuspParabolicL2

/-- A fixed constant for the actual measured quotient and the original
physical seed index. -/
def prescribedProbeL2Constant (N : ℕ) [NeZero N] (m : ℤ) : ℝ :=
  ((carrierPushforward N univ) ^ ((2 : ℝ≥0∞).toReal⁻¹)).toReal *
    (11 ^ 4 * (probeHeightConstant m) ^ 12 * (Real.sqrt |(m : ℝ)|)⁻¹)

theorem prescribedProbeL2Constant_nonneg (N : ℕ) [NeZero N] (m : ℤ) :
    0 ≤ prescribedProbeL2Constant N m := by
  unfold prescribedProbeL2Constant
  positivity

/-- The original spatial representative at either of the two actual fixed
frames has the same uniform pointwise bound on the canonical quotient. -/
private theorem original_prescribed_probe_ae_bound (N : ℕ) [NeZero N] {m : ℤ}
    (hm : m ≠ 0) (one right : Bool) (i k : ℤ) :
    ∀ᵐ q ∂carrierPushforward N,
      ‖originalPoincare N one m
        (scaledSeed m (if right then rightPattern i k else pattern i k)) q‖ ≤
      (11 ^ 4 * (probeHeightConstant m) ^ 12 * (Real.sqrt |(m : ℝ)|)⁻¹) *
        Real.exp (12 * |(i : ℝ)|) := by
  let p := if right then rightPattern i k else pattern i k
  let ψ := scaledSeed m p
  have hp : Continuous p ∧ HasCompactSupport p ∧ tsupport p ⊆ Ioi (0 : ℝ) := by
    cases right
    · exact pattern_test i k
    · exact right_test i k
  obtain ⟨hψ, hc, hpos⟩ := scaled_test m hm p hp.1 hp.2.1 hp.2.2
  have htrace (z : ℍ) :
      ‖parabolicTraceComplex N (fourierRadialSeed m ψ) z‖ ≤
        (11 ^ 4 * (probeHeightConstant m) ^ 12 * (Real.sqrt |(m : ℝ)|)⁻¹) *
          Real.exp (12 * |(i : ℝ)|) := by
    rw [← compact_cusp_trace_reindex N m ψ hc hpos]
    exact prescribed_strip_trace_bound N hm right i k z
  cases one
  · filter_upwards [reducedProjection_range_ae N] with q hq
    obtain ⟨z, rfl⟩ := hq
    change ‖parabolicComplexPoincare N (fourierRadialSeed m ψ) (reducedProjection N z)‖ ≤ _
    rw [parabolicComplexPoincare_projection]
    exact htrace z
  · filter_upwards [one_zero_vector_ae N m ψ hc hpos, reducedProjection_range_ae N]
      with q ho hq
    obtain ⟨z, rfl⟩ := hq
    change ‖originalPoincare N true m ψ (reducedProjection N z)‖ ≤ _
    rw [ho, norm_mul, _root_.fourier_apply, Circle.norm_coe, one_mul,
      zeroCuspPoincare_projection, zeroChartTrace, actualCompactPoincare_eq_parabolicTrace]
    exact htrace (zeroSL N (NeZero.pos N) • z)

/-- Coarse exponential spatial L² budget for the exact original scaled
probe at infinity and cusp one. The equality premise identifies the
already constructed spatial L² representative. -/
theorem original_prescribed_probe_L2_bound (N : ℕ) [NeZero N] {m : ℤ}
    (hm : m ≠ 0) (one right : Bool) (i k : ℤ)
    (F : Lp ℂ 2 (carrierPushforward N))
    (hF : (F : Gamma0OrbitSpace N → ℂ) =ᵐ[carrierPushforward N]
      originalPoincare N one m (scaledSeed m (if right then rightPattern i k else pattern i k))) :
    ‖F‖ ≤ prescribedProbeL2Constant N m * Real.exp (12 * |(i : ℝ)|) := by
  let C := (11 ^ 4 * (probeHeightConstant m) ^ 12 * (Real.sqrt |(m : ℝ)|)⁻¹) *
      Real.exp (12 * |(i : ℝ)|)
  have hC : 0 ≤ C := by unfold C; positivity
  have hh : ∀ᵐ q ∂carrierPushforward N, ‖F q‖ ≤ C := by
    filter_upwards [hF, original_prescribed_probe_ae_bound N hm one right i k] with q he hb
    rwa [he]
  have he := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hh
  have hf : (carrierPushforward N univ) ^ ((2 : ℝ≥0∞).toReal⁻¹) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (carrierPushforward_finite N).ne
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at ht
  rw [Lp.norm_def, prescribedProbeL2Constant, mul_assoc]
  exact ht

/-- The same two original probes define actual elements of the canonical
spatial (L^2) without supplying a representative or a norm estimate. -/
theorem original_prescribed_probe_memLp (N : ℕ) [NeZero N] {m : ℤ}
    (hm : m ≠ 0) (one right : Bool) (i k : ℤ) :
    MemLp (originalPoincare N one m
      (scaledSeed m (if right then rightPattern i k else pattern i k))) 2
      (carrierPushforward N) := by
  let p := if right then rightPattern i k else pattern i k
  let ψ := scaledSeed m p
  have hp : Continuous p ∧ HasCompactSupport p ∧ tsupport p ⊆ Ioi (0 : ℝ) := by
    cases right
    · exact pattern_test i k
    · exact right_test i k
  obtain ⟨hψ, hc, hpos⟩ := scaled_test m hm p hp.1 hp.2.1 hp.2.2
  cases one
  · exact compactCuspPoincare_memLp_two N m ψ hψ hc hpos
  · exact (memLp_congr_ae (one_zero_vector_ae N m ψ hc hpos)).mpr
      ((InfinityZeroActualQuotientL220261026b.zeroCuspPoincare_memLp_two N (NeZero.pos N)
        m ψ hψ hc hpos).const_mul (_root_.fourier m ((-(1 / (N : ℝ)) : ℝ) : UnitAddCircle)))

end

end ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202
