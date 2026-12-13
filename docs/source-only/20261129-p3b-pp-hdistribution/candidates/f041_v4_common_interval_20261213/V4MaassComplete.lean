import V4MaassDescend
import V4MaassZeroModeEquivalence

/-! F041.M.complete: transport the classical finite approximants on the
actual reduced fundamental domain back to the quotient. The external
input is completeness of the selected classical basis for invariant
square-integrable functions with all physical constant terms zero a.e.;
it is NOT a hypothesis of completeness in the project annihilator K_z.
The precise external input still requires the source-family binding. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set MeasureTheory Complex
open scoped MatrixGroups UpperHalfPlane Topology BigOperators
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open Gamma0CarrierAESection20261025a Gamma0CarrierMeasurableInverse20261025a
open Gamma0QuotientConullTransport20261025a
open AllNormalizedCuspAnnihilator20261026b
open Gamma0GeneralCuspUnitPeriod20261025a
open NormalizedCuspCompactFourierFubini20261026b
open ActualCompactBruhatKernel20261025a (horizontalPoint)

set_option maxHeartbeats 1600000 in
theorem v4MaassComplete_of_classical_ae_cusp_approx
    {ι : Type*} (N : ℕ) [NeZero N]
    (φ : ι → ℍ → ℂ)
    (hφ : ∀ r (γ : CongruenceSubgroup.Gamma0 N) (w : ℍ),
      φ r (γ • w) = φ r w)
    (hL2 : ∀ r, MemLp (fun w : reducedCarrier N => φ r w) 2
      (reducedCarrierMeasure N))
    (hApprox : ∀ (f : ℍ → ℂ),
      Measurable f →
      (∀ (γ : CongruenceSubgroup.Gamma0 N) (w : ℍ), f (γ • w) = f w) →
      ∀ (hf : MemLp (fun w : reducedCarrier N => f w) 2 (reducedCarrierMeasure N)),
      (∀ g : SL(2,ℤ), ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
        (if hy : 0 < y then
          ∫ x in Ico (0 : ℝ) 1,
            f (normalizedScaling N (NeZero.pos N) g • horizontalPoint y hy x)
         else 0) = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ (s : Finset ι) (a : ι → ℂ),
        ‖hf.toLp (fun w : reducedCarrier N => f w) -
          ∑ j ∈ s, a j • (hL2 j).toLp (fun w : reducedCarrier N => φ j w)‖ < ε) :
    allFrameCuspSubspace N (NeZero.pos N) ≤
      (Submodule.span ℂ (Set.range (fun r =>
        (v4MaassDescend_memLp N (φ r) (hφ r) (hL2 r)).toLp
          (v4MaassDescend N (φ r) (hφ r))))).topologicalClosure := by
  classical
  let T := quotientL2ToReducedCarrier N
  let U : ι → QuotientL2 N := fun r =>
    (v4MaassDescend_memLp N (φ r) (hφ r) (hL2 r)).toLp
      (v4MaassDescend N (φ r) (hφ r))
  intro v hv
  let f : ℍ → ℂ := fun w => v (orbitProjection N w)
  have hfM : Measurable f := (Lp.stronglyMeasurable v).measurable.comp
    (orbitProjection_measurable N)
  have hfInv (γ : CongruenceSubgroup.Gamma0 N) (w : ℍ) : f (γ • w) = f w := by
    simp [f]
  have hf : MemLp (fun w : reducedCarrier N => f w) 2 (reducedCarrierMeasure N) :=
    (Lp.memLp v).comp_measurePreserving (reducedProjection_measurePreserving N)
  have hfv : T v = hf.toLp (fun w : reducedCarrier N => f w) := by
    apply Lp.ext
    have hcomp := Lp.coeFn_compMeasurePreserving v (reducedProjection_measurePreserving N)
    filter_upwards [hcomp, hf.coeFn_toLp] with w hw hfw
    change (Lp.compMeasurePreserving (reducedProjection N)
      (reducedProjection_measurePreserving N) v) w = _
    rw [hw, hfw]
    rfl
  have hz := (v4_allFrameCuspSubspace_iff_zero_fourier_ae N v).mp hv
  have hfzero (g : SL(2,ℤ)) :
      ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
        (if hy : 0 < y then
          ∫ x in Ico (0 : ℝ) 1,
            f (normalizedScaling N (NeZero.pos N) g • horizontalPoint y hy x)
         else 0) = 0 := by
    filter_upwards [hz g, ae_restrict_mem measurableSet_Ioi] with y hy0 hy
    have hp : 0 < y := hy
    rw [frameFourier_positive_height _ _ _ _ _ hp] at hy0
    rw [dif_pos hp]
    simpa only [f, neg_zero, fourier_zero, one_mul] using hy0
  change v ∈ (Submodule.span ℂ (Set.range U)).topologicalClosure
  change v ∈ (↑(Submodule.span ℂ (Set.range U)).topologicalClosure : Set (QuotientL2 N))
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s,a,ha⟩ := hApprox f hfM hfInv hf hfzero ε hε
  let w : QuotientL2 N := ∑ j ∈ s, a j • U j
  have hw : w ∈ Submodule.span ℂ (Set.range U) := by
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  refine ⟨w, hw, ?_⟩
  rw [dist_eq_norm, ← T.norm_map (v - w), map_sub, hfv]
  have hTw : T w = ∑ j ∈ s, a j • (hL2 j).toLp
      (fun x : reducedCarrier N => φ j x) := by
    simp only [w, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show T (U j) = (hL2 j).toLp (fun x : reducedCarrier N => φ j x) from
      v4MaassDescend_toCarrier N (φ j) (hφ j) (hL2 j)]
  rw [hTw]
  exact ha

#print axioms v4MaassComplete_of_classical_ae_cusp_approx
end
end ImbalancedChen.Part3.M001
