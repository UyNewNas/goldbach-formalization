import ImbalancedChen.P1OriginalFourthAdmittedResidualApproximation
import ImbalancedChen.ActualPrimeBoxMass
import ImbalancedChen.MovingWeightTransport

/-!
Arithmetic replacement in the actual weighted fourth source on one fixed
positive trim of the first 1500 original archive rows. The carrier retains
the original zero-lower prime box and target deletion; its mass is bounded
using the containing positive box [3/200, 19/96)^4.

The covering cap and rough cutoff may vary with N. The historical mesh is
chosen before N and then fixed. No prime-test integral limit or sign for
the omitted source is asserted here.

-/
namespace ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh

noncomputable section
open Set Filter HistoricalThirdCoarse
open scoped Classical BigOperators Topology
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthArchiveSuzuki (archiveSuzukiKernel)
open P1OriginalVariableFourthContinuation (producerLevel4)
open P1OriginalCoarseFourthResidual (literalTupleResidualDifference)
open P1OriginalFifthGrid400RefinedFullBoxCover (refinedMesh)

/-- The same target-linked prime carrier, restricted only by the fixed trim. -/
def first1500TrimPrimeTuples (δ : ℝ) (N : ℕ) : Finset (Fin 4 → ℕ) :=
  (actualPrimeBoxTuples N (fun _ : Fin 4 => (0 : ℝ))
    (fun _ => (19 / 96 : ℝ))).filter
      (fun p => actualPrimeTupleLog N p ∈ supportTrim δ (originalFourthWireRows.take 1500))

def first1500TrimResidualSum (δ e chi : ℝ) (m : ℕ) (omega : ℝ) (N cap : ℕ) : ℝ :=
  ∑ p ∈ first1500TrimPrimeTuples δ N,
    (∏ i, 1 / ((p i : ℝ) - 1)) *
      literalTupleResidualDifference (rawLevel e chi m omega (N : ℝ))
        (producerLevel4 e chi m omega (N : ℝ) originalRows4 originalAdmission4) N cap p

def first1500TrimSuzukiSum (δ e chi : ℝ) (m N : ℕ) : ℝ :=
  ∑ p ∈ first1500TrimPrimeTuples δ N,
    (∏ i, 1 / ((p i : ℝ) - 1)) *
      (archiveSuzukiKernel e (exponent e chi m (prefix3 (actualPrimeTupleLog N p)))
        (actualPrimeTupleLog N p) * ∏ i : Fin 4, actualPrimeTupleLog N p i)

private theorem first1500Trim_coordinates_lower (δ : ℝ) (hδ : 0 < δ)
    (t : Point) (ht : t ∈ supportTrim δ (originalFourthWireRows.take 1500)) :
    ∀ i, (3 / 200 : ℝ) ≤ t i := by
  obtain ⟨raw, hraw, htrim⟩ := (mem_supportTrim _ _ _).mp ht
  have ha := P1OriginalFourthManifestDirectGeometry.firstManifest_prefix_admitted.2 raw hraw
  have hg := originalAdmission4_geometry _ ha
  have hb := trimmedBox_subset _ hδ.le htrim
  have ho := raw.toProducerRow.ordered hg t hb
  have hc3 : (3 / 200 : ℝ) ≤ t 3 := by
    apply le_trans _ (hb.1 3)
    have hcast : ((3 / 200 : ℚ) : ℝ) ≤ (raw.toProducerRow.lower 3 : ℝ) :=
      (Rat.cast_le (K := ℝ)).mpr hg.2.2.2.2.1
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hcast
  have hc2 := hc3.trans ho.2.2
  have hc1 := hc2.trans ho.1.2.1
  have hc0 := hc1.trans ho.1.2.2.1
  intro i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3

private theorem first1500TrimPrimeTuples_subset_positive (δ : ℝ) (hδ : 0 < δ)
    (N : ℕ) (hN : 1 < N) :
    first1500TrimPrimeTuples δ N ⊆
      actualPrimeBoxTuples N (fun _ : Fin 4 => (3 / 200 : ℝ))
        (fun _ => (19 / 96 : ℝ)) := by
  intro p hp
  obtain ⟨hp, ht⟩ := Finset.mem_filter.mp hp
  obtain ⟨hprime, hbox⟩ := (mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hp
  apply (mem_actualPrimeBoxTuples_log_iff hN _ _ p).mpr
  refine ⟨hprime, mem_logPrimeBox.mpr (fun i => ?_)⟩
  exact ⟨first1500Trim_coordinates_lower δ hδ _ ht i, (mem_logPrimeBox.mp hbox i).2⟩

/-- On the same cofinal historical meshes, the actual trimmed source has
vanishing weighted arithmetic replacement error. Its carrier is eventually
exactly the original admitted fourth frontier restricted by the same trim.
The cap and rough cutoff vary with N, under their actual eventual bounds. -/
theorem exists_first1500_actual_trimmed_residual_sum_error (δ : ℝ) (hδ : 0 < δ)
    (e : ℝ) (he : 0 < e) (he0 : e < commonE0 δ)
    (chi : ℝ) (hchi : 0 < chi) (hchie : chi ≤ e / 20) (mMin qMin : ℕ) :
    ∃ q₀ : ℕ, qMin ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      mMin ≤ refinedMesh q ∧ ∀ (cap : ℕ → ℕ) (omega : ℕ → ℝ),
      (∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
        (N : ℝ)^(19 / 96 : ℝ) ≤ (cap N : ℝ)) →
      (∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
        omega N ≤ 3 / 200) →
      (∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
        (firstExitAdmittedTuples 4 (policy e chi (refinedMesh q) (omega N) (N : ℝ))
          (roughPrimeUniverse N (cap N) 0 ((N : ℝ)^(19 / 96 : ℝ)))).filter
            (fun p => actualPrimeTupleLog N p ∈
              supportTrim δ (originalFourthWireRows.take 1500)) =
          first1500TrimPrimeTuples δ N) ∧
      Tendsto (fun N : ℕ =>
        first1500TrimResidualSum δ e chi (refinedMesh q) (omega N) N (cap N) -
          first1500TrimSuzukiSum δ e chi (refinedMesh q) N)
        (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}) (𝓝 0) := by
  obtain ⟨q₀, hqMin, hq⟩ := exists_first1500_actual_residual_approximation
    δ hδ e he he0 chi hchi hchie mMin qMin
  refine ⟨q₀, hqMin, ?_⟩
  intro q hqq
  have hq' := hq q hqq
  refine ⟨hq'.1, ?_⟩
  intro cap omega hcap hω
  let l : Filter ℕ := atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}
  let T := first1500TrimPrimeTuples δ
  let w (_N : ℕ) (p : Fin 4 → ℕ) := ∏ i, 1 / ((p i : ℝ) - 1)
  let f (N : ℕ) (p : Fin 4 → ℕ) :=
    literalTupleResidualDifference (rawLevel e chi (refinedMesh q) (omega N) (N : ℝ))
      (producerLevel4 e chi (refinedMesh q) (omega N) (N : ℝ)
        originalRows4 originalAdmission4) N (cap N) p
  let g (N : ℕ) (p : Fin 4 → ℕ) :=
    archiveSuzukiKernel e (exponent e chi (refinedMesh q) (prefix3 (actualPrimeTupleLog N p)))
      (actualPrimeTupleLog N p) * ∏ i : Fin 4, actualPrimeTupleLog N p i
  have hEven : ∀ᶠ N in l, 0 < N ∧ Even N :=
    Eventually.filter_mono inf_le_right (by simp)
  have hlarge : ∀ᶠ N in l, 1 < N :=
    (eventually_gt_atTop 1).filter_mono inf_le_left
  have hfg : ∀ η > 0, ∀ᶠ N in l, ∀ p ∈ T N, |f N p - g N p| < η := by
    intro η hη
    obtain ⟨N₀, _, h⟩ := hq'.2 η hη
    have hNat : ∀ᶠ N in l, N₀ ≤ N :=
      (eventually_ge_atTop N₀).filter_mono inf_le_left
    filter_upwards [hNat, hEven, hcap, hω] with N hN hE hc hωN p hp
    obtain ⟨hp, ht⟩ := Finset.mem_filter.mp hp
    exact (h N hN hE.2 (cap N) hc (omega N) hωN p hp ht).2
  have hmasslimit := (tendsto_actualPrimeBoxMass
    (fun _ : Fin 4 => (3 / 200 : ℝ)) (fun _ => (19 / 96 : ℝ))
    (fun _ => by norm_num) (fun _ => by norm_num)).mono_left
      (show l ≤ atTop from inf_le_left)
  obtain ⟨M, hM, hmassBox⟩ := exists_eventually_bounded_mass_of_tendsto hmasslimit
  have hw : ∀ᶠ N in l, ∀ p ∈ T N, 0 ≤ w N p :=
    Eventually.of_forall (fun _ _ hp => actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1)
  have hmass : ∀ᶠ N in l, (∑ p ∈ T N, w N p) ≤ M := by
    filter_upwards [hlarge, hmassBox] with N hN hB
    calc
      _ ≤ actualPrimeBoxMass N (fun _ : Fin 4 => (3 / 200 : ℝ))
          (fun _ => (19 / 96 : ℝ)) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (first1500TrimPrimeTuples_subset_positive δ hδ N hN)
          (fun _ hp _ => actualPrimeBoxWeight_nonneg hp)
      _ ≤ M := hB
  refine ⟨?_, ?_⟩
  · obtain ⟨N₀, _, h⟩ := hq'.2 1 zero_lt_one
    have hNat : ∀ᶠ N in l, N₀ ≤ N :=
      (eventually_ge_atTop N₀).filter_mono inf_le_left
    filter_upwards [hNat, hEven, hcap, hω] with N hN hE hc hωN
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨hAdmitted, ht⟩ := Finset.mem_filter.mp hp
      have hA := (mem_actualPrimeAdmittedTuples_iff_of_cutoff_le_cap 4
        (policy e chi (refinedMesh q) (omega N) (N : ℝ)) N (cap N) 0
        ((N : ℝ)^(19 / 96 : ℝ)) hc p).mp hAdmitted
      apply Finset.mem_filter.mpr
      refine ⟨mem_actualPrimeBoxTuples_iff.mpr (fun i => ?_), ht⟩
      refine ⟨(hA.2.1 i).1, (hA.2.1 i).2.1, ?_, (hA.2.1 i).2.2.2⟩
      simpa only [Real.rpow_zero] using
        (show (1 : ℝ) ≤ p i by exact_mod_cast (hA.2.1 i).1.one_lt.le)
    · intro hp
      obtain ⟨hp, ht⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(h N hN hE.2 (cap N) hc (omega N) hωN p hp ht).1, ht⟩
  · exact tendsto_nonneg_weighted_sum_sub_zero_of_uniform T w f g M hM hw hmass hfg

end
end ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh
