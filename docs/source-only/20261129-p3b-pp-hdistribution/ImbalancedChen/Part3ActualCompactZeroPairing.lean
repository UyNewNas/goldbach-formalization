import ImbalancedChen.Part3ActualFrameZeroSeedMellinResidue
import ImbalancedChen.Part3ActualFrameL2Unfolding
import Batteries.Tactic.OpenPrivate

/-! Pair the same compact physical zero-mode generator with a continuous
quotient profile on the original normalized strip. The bounded truncation
agrees on the full support of each unfolded term. -/
namespace ImbalancedChen.Part3.ActualIncompleteEisensteinTransform20261110

noncomputable section
open Set Filter Topology MeasureTheory Complex Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators
open Gamma0QuotientCellPushforward20261025a Gamma0GeneralCuspUnitPeriod20261025a
open Gamma0CarrierAESection20261025a Gamma0CarrierMeasurableInverse20261025a
open Gamma0QuotientConullTransport20261025a Gamma0EffectiveFiniteUnfolding20261025a
open Gamma0ComplexL1PoincareUnfolding20261025a NormalizedCuspCompactPoincare20261026b
open NormalizedCuspCompactFourierFubini20261026b CompactCuspParabolicL220261025a
open ActualInfinityCuspAnnihilator20261026b
open private physical_seed_mem frame_pair_trace from ImbalancedChen.Part3ActualFrameL2Unfolding
open private frameZeroSeed_memLp_two from ImbalancedChen.Part3ActualFrameZeroSeedMellinResidue

theorem compact_pair {N : ℕ} [NeZero N] (h : SL(2,ℤ)) (ψ : HeightSeed)
    (U : Gamma0OrbitSpace N → ℂ) (hU : Continuous (fun z : ℍ => U (orbitProjection N z))) :
    Integrable (fun u => star (zeroPoincare N h ψ u)*U u) (carrierPushforward N) ∧
    (∫ u,star (zeroPoincare N h ψ u)*U u ∂carrierPushforward N) =
      ∫ y in Ioi (0 : ℝ), ((y⁻¹)^2 : ℝ) • (star (ψ.toFun y)*frameFourier N (NeZero.pos N) h U 0 y) := by
  classical
  let K := (fun z : ℍ => normalizedScaling N (NeZero.pos N) h • z) '' cuspSupportK ψ.toFun
  let f := physicalFrameSeed N (NeZero.pos N) h 0 ψ.toFun
  have hK : IsCompact K := (cuspSupportK_isCompact _ ψ.compact ψ.positive).image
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
    · rw [onK (physical_seed_mem N _ h 0 _ hw)]
  have Q : (fun u => star (zeroPoincare N h ψ u)*U u) =ᵐ[carrierPushforward N]
      fun u => star (zeroPoincare N h ψ u)*V u := by
    change ∀ᵐ u ∂carrierPushforward N,
      star (zeroPoincare N h ψ u)*U u = star (zeroPoincare N h ψ u)*V u
    rw [← reducedProjection_map_measure N,(reducedProjection_measurableEmbedding N).ae_map_iff]
    apply ae_of_all
    intro w
    change star (complexPoincare N f (reducedProjection N w))*U (reducedProjection N w) =
      star (complexPoincare N f (reducedProjection N w))*V (reducedProjection N w)
    rw [complexPoincare_projection]
    exact ((frame_pair_trace N f U w).symm.trans (congrArg (fun G => complexSeedTrace N G w) A)).trans
      (frame_pair_trace N f V w)
  have P := frameZeroSeed_memLp_two N (NeZero.pos N) h ψ
  refine ⟨(MemLp.integrable_mul (p := 2) (q := 2) P.star vL).congr Q.symm,?_⟩
  rw [integral_congr_ae Q,zeroPoincare,framePoincare_pairing_eq_fourier N _ h 0 _
    ψ.continuous ψ.compact ψ.positive V vL]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change ((y⁻¹)^2 : ℝ) • (star (ψ.toFun y)*frameFourier N (NeZero.pos N) h V 0 y) =
    ((y⁻¹)^2 : ℝ) • (star (ψ.toFun y)*frameFourier N (NeZero.pos N) h U 0 y)
  by_cases e : ψ.toFun y = 0
  · simp [e]
  · have E : frameFourier N (NeZero.pos N) h V 0 y = frameFourier N (NeZero.pos N) h U 0 y := by
      rw [frameFourier_positive_height _ _ _ _ _ hy,frameFourier_positive_height _ _ _ _ _ hy]
      apply setIntegral_congr_fun measurableSet_Ico
      intro x hx
      let z : ℍ := ⟨⟨x,y⟩,hy⟩
      have hz : z ∈ cuspSupportK ψ.toFun := by
        change x ∈ Icc 0 1 ∧ y ∈ tsupport ψ.toFun
        exact ⟨⟨hx.1,hx.2.le⟩,subset_tsupport _ e⟩
      have hw : normalizedScaling N (NeZero.pos N) h • z ∈ K := ⟨z,hz,rfl⟩
      change _ * V (orbitProjection N (normalizedScaling N (NeZero.pos N) h • z)) =
        _ * U (orbitProjection N (normalizedScaling N (NeZero.pos N) h • z))
      rw [onK hw]
    rw [E]

end
end ImbalancedChen.Part3.ActualIncompleteEisensteinTransform20261110
