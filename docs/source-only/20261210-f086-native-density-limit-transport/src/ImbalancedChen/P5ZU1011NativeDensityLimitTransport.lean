import ImbalancedChen.P5ZU1011NativeDensityErrorPayment
import ImbalancedChen.P5ZU1011NativeDensityHarmonicTransport

/-! F086 S1: original normalized native density minus its actual
fixed-cell harmonic mass tends to zero. Both finite transport and
uniform error payment use the literal same full-totient weights.
The direct sum is the unfolded ordinary-selected mass; there is no
claim of an integral limit for arbitrary moving masks. -/
namespace ImbalancedChen.P5Z.U1011NativeDensityLimitTransport
noncomputable section
open Set Classical Filter Topology
open scoped BigOperators
open U11Integral U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenJointNearCapCompiler
open U1011OriginalSixteenJointNearCapModulusConvolution
open U1011SameRhoNativePrimeBoxDensity U1011SameRhoDensityErrorZero
open U1011NativeDensityHarmonicTransport

def normalizedPhysicalDensity (n N : ℕ) (eta : ℚ) (E : ℕ × ℕ → Prop) : ℝ :=
  physicalDensitySum (modulusSupport n N eta E) (sigma n N eta E) *
    Real.log (N : ℝ) / singularSeries N

def ordinaryNativeMass (n N : ℕ) (eta : ℚ) (E : ℕ × ℕ → Prop) : ℝ :=
  ∑ t ∈ ordinaryTuples n N E,
    ownerLimit n eta (coordinates N t) / (Nat.totient (fullPrefix t) : ℝ)

theorem abs_normalizedPhysicalDensity_sub_ordinaryNativeMass_le {n N : ℕ} {eta : ℚ}
    (hN : 1 < N) (heta : 0 < eta) (E : ℕ × ℕ → Prop) :
    |normalizedPhysicalDensity n N eta E - ordinaryNativeMass n N eta E| ≤
      densityError n N eta E := by
  have heq : normalizedPhysicalDensity n N eta E - ordinaryNativeMass n N eta E =
      ∑ t ∈ ordinaryTuples n N E,
        (ownerDensity n N eta (coordinates N t) * Real.log (N : ℝ) / singularSeries N -
          ownerLimit n eta (coordinates N t)) / (Nat.totient (fullPrefix t) : ℝ) := by
    rw [normalizedPhysicalDensity, normalizedPhysicalDensity_eq_owner_sum hN heta E,
      ordinaryNativeMass, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [sub_div]
  rw [heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold densityError
  apply Finset.sum_le_sum
  intro t ht
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (Nat.totient (fullPrefix t) : ℝ) from Nat.cast_nonneg _)]

theorem tendsto_normalizedPhysicalDensity_sub_ordinaryNativeMass (n : ℕ) (eta : ℚ)
    (heta : 0 < eta) (E : ℕ → ℕ × ℕ → Prop) :
    Tendsto (fun N : ℕ => normalizedPhysicalDensity n N eta (E N) - ordinaryNativeMass n N eta (E N))
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  filter_upwards [eventually_all_outer_masks_densityError_lt n eta heta epsilon hepsilon,
    (eventually_gt_atTop (1 : ℕ)).filter_mono inf_le_left] with N hpaid hN
  simpa only [Real.dist_eq, sub_zero] using
    (abs_normalizedPhysicalDensity_sub_ordinaryNativeMass_le hN heta (E N)).trans_lt (hpaid (E N))

end
end ImbalancedChen.P5Z.U1011NativeDensityLimitTransport
