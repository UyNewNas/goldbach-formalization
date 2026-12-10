# G3 S1 actual-kernel integrability bridge and positive-cut exhaustion — 2026-12-10

Status: ISOLATED_ACTUAL_CONSUMER_REPLAY_PASS for two original theorems, conditional premises retained. No full actual kernel integrability acceptance yet. No F/S1 root closure. Complete transitive object/source provenance and independent kernel verification remain open.

Base 5182cf95f25593b8d5dc99d71b673b981f8fc2ec; original source blob 2010d63a0e7b271cf58523de390887df62f7b549. Exact theorem bodies integrableOn_actualKernel_of_local and tendsto_positive_cut_integral_of_integrable retained. Reconstructed exact replay from the submitted source extraction (6134 characters). Actual file /workspace/g3-s1-actual-integrability-bridge-20261210.FU8hyx/ActualIntegralBridge.lean SHA256 04a5cf27eeb2c1f944452ea641f87164abde8a62890b93aaa6ff443a19e7dca2. Task b35cc1c1e5694693b27ffdaba46a5e72 exit 0, elapsed 19.462 s, 2 CPUs, 6144 MiB, timeout 150 s. Reused verified CoarseMajorant.olean and actual domination source; new ActualDomination.olean SHA256 89c090e7f7553a400b2647986c6f9d9b1b92aae6dbaa08dfc22200bbc2134fd2 at same scratch root, imported by bridge. Five printed axiom reports (three prior, two new), only propext, Classical.choice, Quot.sound. No G19/C changes or new mathematical assumptions. Binary GitHub release upload unavailable via current connector.

## Exact replay reconstruction
```lean
import ActualDomination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace ImbalancedChen.P1ActualVariableFifthUntruncatedDomination
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical BigOperators
open HistoricalThirdCoarse VariableEnvelope P2OriginalFourthCapProducerInterface P1OriginalCoarseFifthContinuation P1CorrectedFifthDensityDictionary P1ActualVariableFifthProfiles P1OriginalFifthIntegral
theorem integrableOn_actualKernel_of_local
    (e : ℚ) (he : 0 ≤ e) (chi : ℝ) (m : ℕ) (omega : ℝ)
    (homega : 0 < omega) (homegaRho : omega < (19 / 96 : ℝ))
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ selectedFifthCells e chi m omega J5)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (rows5 : Finset (P1OriginalVariableFifthContinuation.FifthRow m))
    (hlocal : ∀ a : ℝ, 0 < a → IntegrableOn
      (actualKernel e chi m omega j rows4 licensed4 rows5)
      (truncatedCell e chi m omega a j)) :
    IntegrableOn (actualKernel e chi m omega j rows4 licensed4 rows5)
      (P1OriginalFifthUntruncatedIntegral.fullCell e chi m omega j) := by
  let F := actualKernel e chi m omega j rows4 licensed4 rows5
  let G := coarseMajorant e m j
  let K := P1OriginalFifthUntruncatedIntegral.fullCell e chi m omega j
  have hG : IntegrableOn G K := integrableOn_coarseMajorant e he chi m omega homega homegaRho J5 j hj
  have hK : MeasurableSet K := P1OriginalFifthUntruncatedIntegral.fullCell_measurable e chi m omega j
  have hT (n : ℕ) : truncatedCell e chi m omega (P1OriginalFifthUntruncatedIntegral.cutoff n) j ⊆ K :=
    P1OriginalFifthUntruncatedIntegral.truncatedCell_subset_fullCell e chi m omega
      (P1OriginalFifthUntruncatedIntegral.cutoff_pos n) j
  have hfi : ∀ n : ℕ, IntegrableOn F
      (truncatedCell e chi m omega (P1OriginalFifthUntruncatedIntegral.cutoff n) j)
      (volume.restrict K) := by
    intro n
    change Integrable _ ((volume.restrict _).restrict _)
    rw [Measure.restrict_restrict_of_subset (hT n)]
    exact hlocal _ (P1OriginalFifthUntruncatedIntegral.cutoff_pos n)
  have hnn : ∀ᵐ t ∂volume.restrict K, 0 ≤ F t := by
    filter_upwards [ae_restrict_mem hK] with t ht
    exact (actualKernel_domination e he chi m omega J5 j hj rows4 licensed4 rows5 t ht).1
  have hGnn : ∀ᵐ t ∂volume.restrict K, 0 ≤ G t := by
    filter_upwards [ae_restrict_mem hK] with t ht
    have hd := actualKernel_domination e he chi m omega J5 j hj rows4 licensed4 rows5 t ht
    exact hd.1.trans hd.2
  apply (P1OriginalFifthUntruncatedIntegral.truncatedCell_aecover e chi m omega j).integrable_of_integral_bounded_of_nonneg_ae (∫ t in K, G t) hfi hnn
  apply Eventually.of_forall
  intro n
  rw [Measure.restrict_restrict_of_subset (hT n)]
  calc
    (∫ t in truncatedCell e chi m omega (P1OriginalFifthUntruncatedIntegral.cutoff n) j, F t) ≤
        ∫ t in truncatedCell e chi m omega (P1OriginalFifthUntruncatedIntegral.cutoff n) j, G t :=
      setIntegral_mono_on (hlocal _ (P1OriginalFifthUntruncatedIntegral.cutoff_pos n))
        (hG.mono_set (hT n)) (truncatedCell_measurable e chi m omega _ j)
        (fun t ht => (actualKernel_domination e he chi m omega J5 j hj
          rows4 licensed4 rows5 t (hT n ht)).2)
    _ ≤ ∫ t in K, G t := setIntegral_mono_set hG hGnn (Eventually.of_forall (fun t ht => hT n ht))

/-- General positive-cut exhaustion for an integrable function on this
exact original domain. Its concrete use below supplies integrability from
actual row atoms and the constructed coarse majorant. -/
theorem tendsto_positive_cut_integral_of_integrable
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega : ℝ) (j : Label5 m)
    (f : Point5 → ℝ)
    (hf : IntegrableOn f (P1OriginalFifthUntruncatedIntegral.fullCell e chi m omega j)) :
    Tendsto (fun a : ℝ => ∫ t in truncatedCell e chi m omega a j, f t)
      (𝓝[Ioi 0] (0 : ℝ))
      (𝓝 (∫ t in P1OriginalFifthUntruncatedIntegral.fullCell e chi m omega j, f t)) := by
  let K := P1OriginalFifthUntruncatedIntegral.fullCell e chi m omega j
  have hK : MeasurableSet K := P1OriginalFifthUntruncatedIntegral.fullCell_measurable e chi m omega j
  have hmeas : ∀ᶠ a : ℝ in 𝓝[Ioi 0] (0 : ℝ), AEStronglyMeasurable
      ((truncatedCell e chi m omega a j).indicator f) (volume.restrict K) :=
    Eventually.of_forall fun a => hf.aestronglyMeasurable.indicator (truncatedCell_measurable e chi m omega a j)
  have hbound : ∀ᶠ a : ℝ in 𝓝[Ioi 0] (0 : ℝ), ∀ᵐ t ∂volume.restrict K,
      ‖(truncatedCell e chi m omega a j).indicator f t‖ ≤ ‖f t‖ := by
    apply Eventually.of_forall
    intro a
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ truncatedCell e chi m omega a j
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      simp
  have hpoint : ∀ᵐ t ∂volume.restrict K,
      Tendsto (fun a : ℝ => (truncatedCell e chi m omega a j).indicator f t)
        (𝓝[Ioi 0] (0 : ℝ)) (𝓝 (f t)) := by
    filter_upwards [ae_restrict_mem hK] with t ht
    have hcoords : ∀ᶠ a : ℝ in 𝓝[Ioi 0] (0 : ℝ), ∀ i : Fin 5, a < t i :=
      eventually_all.2 (fun i => (gt_mem_nhds (ht.1 i)).filter_mono nhdsWithin_le_nhds)
    apply tendsto_const_nhds.congr'
    filter_upwards [hcoords] with a ha
    have hmem : t ∈ truncatedCell e chi m omega a j :=
      ⟨mem_logPrimeBox.mpr (fun i => ⟨(ha i).le, (mem_logPrimeBox.mp ht.2.1 i).2⟩), ht.2.2⟩
    rw [indicator_of_mem hmem]
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖f t‖) hmeas hbound hf.norm hpoint
  apply hlim.congr'
  have hpos : ∀ᶠ a : ℝ in 𝓝[Ioi 0] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  filter_upwards [hpos] with a ha
  change (∫ t in K, (truncatedCell e chi m omega a j).indicator f t) = _
  rw [setIntegral_indicator (truncatedCell_measurable e chi m omega a j),
    inter_eq_right.mpr (P1OriginalFifthUntruncatedIntegral.truncatedCell_subset_fullCell e chi m omega ha j)]

end
end ImbalancedChen.P1ActualVariableFifthUntruncatedDomination
#print axioms ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.integrableOn_actualKernel_of_local
#print axioms ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.tendsto_positive_cut_integral_of_integrable
```

## Actual output
```text
REPLAY=/workspace/g3-s1-actual-integrability-bridge-20261210.FU8hyx/ActualIntegralBridge.lean
04a5cf27eeb2c1f944452ea641f87164abde8a62890b93aaa6ff443a19e7dca2  /workspace/g3-s1-actual-integrability-bridge-20261210.FU8hyx/ActualIntegralBridge.lean
'ImbalancedChen.P1ActualVariableFifthProfiles.actualNext5_mem_interval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.actualNext5_le_initial_on_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.actualKernel_domination' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
89c090e7f7553a400b2647986c6f9d9b1b92aae6dbaa08dfc22200bbc2134fd2  /workspace/g3-s1-actual-integrability-bridge-20261210.FU8hyx/ActualDomination.olean
DOMINATION_OBJECT_PASS
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.integrableOn_actualKernel_of_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFifthUntruncatedDomination.tendsto_positive_cut_integral_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
BRIDGE_PASS

```

## Minimum remaining premise
The original hlocal premise is still open in this replay; hf in the general cutoff theorem is also retained. Next exact suppliers P1ActualVariableFourthFifthCellTestLimit.integrableOn_actualOld4_weight (blob ad3350c523c7de19c9218053d72867cec0c610d0, lines 346–379), P1ActualVariableFifthPositiveCellLimit.integrableOn_actualNew5_weight and integrableOn_actualVariable5_kernel (blob 86dcbf853c80fd412ce17312d01cd6fe82a2d37a, lines 238–273, 313–330). Need actual finite atom partition, fixed profile continuity and exact atom equalities, not arithmetic prime-test convergence just for local integrability. Historical ActualLocalIntegrability.lean SHA256 57c9ce446c3c6aea4915c3b578b7ea672d771a9f6c0e8c7e4a5b220ec66de455 (184177 bytes), ActualCutoffExhaustion.lean SHA256 837cd2916acbce105d99ee0a12b8fd8e150e558f015ccaace228738b31885c35 (186983 bytes) identified by read-only task 56796497fd3d401eb25407ed2aad3824; not accepted evidence by themselves. Prefer extract original necessary declarations and compare with current GitHub, import actual domination object rather than repeat long historical replay. Then consume hlocal in original integrableOn_actualKernel_fullCell. No new certified finite coverage. No scope expansion.
