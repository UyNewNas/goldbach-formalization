import ImbalancedChen.Part3ActualFrameL2Fourier
import ImbalancedChen.Part3ActualContinuousNativeQuotient
import Batteries.Tactic.OpenPrivate

/-! Signed compact Poincaré pairing in the actual normalized frame. -/

namespace ImbalancedChen.Part3.NormalizedCuspCompactQuotientLp20261026b

noncomputable section
open Set Filter Topology MeasureTheory Complex Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators
open Gamma0QuotientCellPushforward20261025a Gamma0GeneralCuspUnitPeriod20261025a
open Gamma0CarrierAESection20261025a Gamma0CarrierMeasurableInverse20261025a
open Gamma0QuotientConullTransport20261025a Gamma0EffectiveFiniteUnfolding20261025a
open Gamma0ComplexL1PoincareUnfolding20261025a NormalizedCuspCompactPoincare20261026b
open NormalizedCuspCompactFourierFubini20261026b CompactCuspParabolicL220261025a
open private bounded_measurable_compact_seed_memLp_two from ImbalancedChen.Part3CompactCuspParabolicL2

theorem framePoincare_memLp_two
    (N : ℕ) [NeZero N] (hN : 0 < N) (g : SL(2, ℤ)) (m : ℤ)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hp : tsupport ψ ⊆ Ioi (0 : ℝ)) :
    MemLp (complexPoincare N (physicalFrameSeed N hN g m ψ)) 2 (carrierPushforward N) := by
  let S := normalizedScaling N hN g
  let f := physicalFrameSeed N hN g m ψ
  let K := (fun z : ℍ => S • z) '' cuspSupportK ψ
  have hK : IsCompact K :=
    (cuspSupportK_isCompact ψ hc hp).image (continuous_const_smul S)
  have hSupp : Function.support f ⊆ K := by
    intro z hz
    exact ⟨S⁻¹ • z, cuspStripSeed_support_subset m ψ hz, smul_inv_smul S z⟩
  have hS : MeasurePreserving (fun z : ℍ => S⁻¹ • z) volume volume := by
    change MeasurePreserving (fun z : ℍ => Matrix.SpecialLinearGroup.mapGL ℝ S⁻¹ • z) volume volume
    exact measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ S⁻¹) volume
  have hf : Integrable f :=
    hS.integrable_comp_of_integrable
      (cuspStripSeed_integrable m ψ hψ hc hp)
  obtain ⟨B, hB, hBound⟩ := cuspStripSeed_bound m ψ hψ hc
  exact bounded_measurable_compact_seed_memLp_two N f hf hK hSupp B hB (fun z => hBound (S⁻¹ • z))

end
end ImbalancedChen.Part3.NormalizedCuspCompactQuotientLp20261026b

namespace ImbalancedChen.Part3.ActualContinuousPoincarePairing20261110

noncomputable section
open Set Filter Topology MeasureTheory Complex Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators
open Gamma0QuotientCellPushforward20261025a Gamma0GeneralCuspUnitPeriod20261025a
open Gamma0CarrierAESection20261025a Gamma0CarrierMeasurableInverse20261025a
open Gamma0QuotientConullTransport20261025a Gamma0EffectiveFiniteUnfolding20261025a
open Gamma0ComplexL1PoincareUnfolding20261025a NormalizedCuspCompactPoincare20261026b
open NormalizedCuspCompactFourierFubini20261026b CompactCuspParabolicL220261025a
open ActualContinuousSpatialProfiles20261110 ActualCuspDenominatorClasses20261110
open NormalizedCuspCompactQuotientLp20261026b
open private physical_seed_mem frame_pair_trace from ImbalancedChen.Part3ActualFrameL2Unfolding

/-- The original compact strip unfolds against the actual continuous quotient profile
at any signed integer mode. Truncation agrees there on the full support of each seed. -/
theorem framed_pair {N : ℕ} [NeZero N] (h : SL(2,ℤ)) (a : Parameters N) (t : ℝ)
    (m : ℤ) (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hpos : tsupport ψ ⊆ Ioi (0 : ℝ)) :
    let f := physicalFrameSeed N (NeZero.pos N) h m ψ
    let U := quotientProfile a t
    Integrable (fun q => star (complexPoincare N f q) * U q) (carrierPushforward N) ∧
    (∫ q, star (complexPoincare N f q) * U q ∂carrierPushforward N) =
      ∫ y in Ioi (0 : ℝ), ((y⁻¹)^2 : ℝ) •
        (star (ψ y) * frameFourier N (NeZero.pos N) h U m y) := by
  classical
  let K := (fun z : ℍ => normalizedScaling N (NeZero.pos N) h • z) '' cuspSupportK ψ
  let f := physicalFrameSeed N (NeZero.pos N) h m ψ
  let U := quotientProfile a t
  have hU : Continuous (fun z : ℍ => U (orbitProjection N z)) := native_spatial a t
  have hK : IsCompact K := (cuspSupportK_isCompact _ hc hpos).image
    (continuous_const_smul _)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hU.continuousOn
  let C := max B 0
  let V := {u : Gamma0OrbitSpace N | ‖U u‖ ≤ C}.indicator U
  have hu : Measurable U := measurable_from_quotient.mpr hU.measurable
  have hv : Measurable V := hu.indicator (measurableSet_le hu.norm measurable_const)
  let : IsFiniteMeasure (carrierPushforward N) := ⟨carrierPushforward_finite N⟩
  have vL : MemLp V 2 (carrierPushforward N) := MemLp.of_bound hv.aestronglyMeasurable C (by
    apply ae_of_all
    intro u
    change ‖({w : Gamma0OrbitSpace N | ‖U w‖ ≤ C}.indicator U) u‖ ≤ C
    by_cases H : u ∈ {w : Gamma0OrbitSpace N | ‖U w‖ ≤ C}
    · rw [indicator_of_mem H]
      exact H
    · rw [indicator_of_notMem H, norm_zero]
      exact le_max_right B 0)
  have onK {w : ℍ} (hw : w ∈ K) : V (orbitProjection N w) = U (orbitProjection N w) := by
    change ({u : Gamma0OrbitSpace N | ‖U u‖ ≤ C}.indicator U) (orbitProjection N w) =
      U (orbitProjection N w)
    exact indicator_of_mem (s := {u : Gamma0OrbitSpace N | ‖U u‖ ≤ C})
      ((hB w hw).trans (le_max_left B 0)) U
  have A : (fun w : ℍ => star (f w)*U (orbitProjection N w)) = fun w => star (f w)*V (orbitProjection N w) := by
    funext w
    by_cases hw : f w = 0
    · simp [hw]
    · rw [onK (physical_seed_mem N _ h m _ hw)]
  have Q : (fun u => star (complexPoincare N f u)*U u) =ᵐ[carrierPushforward N]
      fun u => star (complexPoincare N f u)*V u := by
    change ∀ᵐ u ∂carrierPushforward N,
      star (complexPoincare N f u)*U u = star (complexPoincare N f u)*V u
    rw [← reducedProjection_map_measure N,(reducedProjection_measurableEmbedding N).ae_map_iff]
    apply ae_of_all
    intro w
    rw [complexPoincare_projection]
    exact ((frame_pair_trace N f U w).symm.trans (congrArg (fun G => complexSeedTrace N G w) A)).trans
      (frame_pair_trace N f V w)
  have P := framePoincare_memLp_two N (NeZero.pos N) h m ψ hψ hc hpos
  refine ⟨(MemLp.integrable_mul (p := 2) (q := 2) P.star vL).congr Q.symm,?_⟩
  rw [integral_congr_ae Q,framePoincare_pairing_eq_fourier N _ h m _
    hψ hc hpos V vL]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change ((y⁻¹)^2 : ℝ) • (star (ψ y)*frameFourier N (NeZero.pos N) h V m y) =
    ((y⁻¹)^2 : ℝ) • (star (ψ y)*frameFourier N (NeZero.pos N) h U m y)
  by_cases e : ψ y = 0
  · simp [e]
  · have E : frameFourier N (NeZero.pos N) h V m y = frameFourier N (NeZero.pos N) h U m y := by
      rw [frameFourier_positive_height _ _ _ _ _ hy,frameFourier_positive_height _ _ _ _ _ hy]
      apply setIntegral_congr_fun measurableSet_Ico
      intro x hx
      let z : ℍ := ⟨⟨x,y⟩,hy⟩
      have hz : z ∈ cuspSupportK ψ := by
        change x ∈ Icc 0 1 ∧ y ∈ tsupport ψ
        exact ⟨⟨hx.1,hx.2.le⟩,subset_tsupport _ e⟩
      have hw : normalizedScaling N (NeZero.pos N) h • z ∈ K := ⟨z,hz,rfl⟩
      change _ * V (orbitProjection N (normalizedScaling N (NeZero.pos N) h • z)) =
        _ * U (orbitProjection N (normalizedScaling N (NeZero.pos N) h • z))
      rw [onK hw]
    rw [E]


end
end ImbalancedChen.Part3.ActualContinuousPoincarePairing20261110
