import ImbalancedChen.P1OriginalVariableFourthFullActivePositiveLimit
import ImbalancedChen.P1OriginalFourthArchiveWireSource
import ImbalancedChen.P1OriginalCoarseFourthResidualDictionary

/-! V4 F026.rev1: declaration-level extraction from pinned historical sources.
Only the original nonnumeric definitions and proofs of the full fourth
frontier and integral limit are retained. No numerical gain is claimed.
The declaration bodies below are copied unchanged; import/open lists and
module packaging alone are altered. -/

namespace ImbalancedChen.P1OriginalFourthArchiveSeed
noncomputable section
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalVariableFourthContinuation (producerProfile4)
open OriginalU2CoupledRecurrenceSourceOnly (upper)
/-- The actual physical archive difference at any inherited seed. -/
def archiveSeedDensity (e seed : ℝ) (t : Point) : ℝ :=
  4 * (upper ((seed - total t) / t 3) -
    upper ((producerProfile4 e originalRows4 originalAdmission4 seed t - total t) / t 3)) /
      (t 0 * t 1 * t 2 * (t 3)^2)

end
end ImbalancedChen.P1OriginalFourthArchiveSeed

namespace ImbalancedChen.P1OriginalFourthArchiveSuzuki
noncomputable section
open scoped Classical BigOperators
open MathlibNt.SieveTheory
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthArchiveSeed (archiveSeedDensity)
open P1OriginalVariableFourthContinuation (producerProfile4)
open OriginalU2CoupledRecurrenceSourceOnly (upper A A_pos)
private def rawProfile (seed : ℝ) (t : Point) : ℝ :=
  (2 * Real.exp (-Real.eulerMascheroniConstant) / t 3) *
    suzukiContinuousUpperFactor ((seed - total t) / t 3)

def archiveSuzukiKernel (e seed : ℝ) (t : Point) : ℝ :=
  (rawProfile seed t -
    rawProfile (producerProfile4 e originalRows4 originalAdmission4 seed t) t) *
      ∏ i : Fin 4, 1 / t i

private theorem rawProfile_eq (seed : ℝ) (t : Point) (h3 : 0 < t 3) :
    rawProfile seed t = 4 * upper ((seed - total t) / t 3) / t 3 := by
  have hA : (2 * Real.exp (-Real.eulerMascheroniConstant)) * A = 4 := by
    calc
      _ = 4 * (Real.exp (-Real.eulerMascheroniConstant) *
            Real.exp Real.eulerMascheroniConstant) := by unfold A; ring
      _ = _ := by rw [← Real.exp_add]; simp
  unfold rawProfile upper
  rw [← hA]
  field_simp [A_pos.ne', h3.ne']

theorem archiveSuzukiKernel_eq_archiveSeedDensity (e seed : ℝ) (t : Point)
    (ht : ∀ i, 0 < t i) :
    archiveSuzukiKernel e seed t = archiveSeedDensity e seed t := by
  unfold archiveSuzukiKernel archiveSeedDensity
  rw [rawProfile_eq _ _ (ht 3), rawProfile_eq _ _ (ht 3)]
  have h1 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := rfl
  have h2 : (Fin.succ (Fin.succ (0 : Fin 2)) : Fin 4) = 2 := rfl
  have h3 : (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) : Fin 4) = 3 := rfl
  simp only [Fin.prod_univ_succ, h1, h2, h3]
  field_simp [(ht 0).ne', (ht 1).ne', (ht 2).ne', (ht 3).ne']
  ring

end
end ImbalancedChen.P1OriginalFourthArchiveSuzuki

namespace ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical BigOperators
open HistoricalThirdCoarse
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalVariableFourthContinuation
open P1OriginalCoarseFourthResidual
open P1OriginalVariableFourthFullSourceActivation (Label branchSeed meshBranch sourceBranch
  exists_meshBranch mem_admitted_on_meshBranch_iff literalResidual_eq_branch_profile)
open P1OriginalVariableFourthActiveOnly
open P1OriginalVariableFourthFullActivePositiveLimit
open P1OriginalVariableFourthBoundedSourceLimit
open P1FourthFullCellIntegral (extendedProfile)
open P1FourthNearOneKernel (residual maxOneNormalized closedUpper_eq_actual)
open OriginalU2CoupledRecurrenceSourceOnly (upper upper_antitone_gt_one A A_pos)
open MathlibNt.SieveTheory

theorem original_eligible_coordinates_lower (r : ProducerRow) (t : Point)
    (hr : producerEligible originalAdmission4 r t) :
    ∀ i, (3 / 200 : ℝ) ≤ t i := by
  have hg := originalAdmission4_geometry _ hr.1
  have ho := r.ordered hg t hr.2
  have hc3 : (3 / 200 : ℝ) ≤ t 3 := by
    apply le_trans _ (hr.2.1 3)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hg.2.2.2.2.1
  have hc2 := hc3.trans ho.2.2
  have hc1 := hc2.trans ho.1.2.1
  have hc0 := hc1.trans ho.1.2.2.1
  intro i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3

/-- Outside the positive cube no licensed row can raise the inherited cap.
This is exact at finite N, not an asymptotic sign assumption. -/
theorem original_profile_eq_seed_below_cutoff (e seed : ℝ) (t : Point)
    (ht : ¬ ∀ i, (3 / 200 : ℝ) ≤ t i) :
    producerProfile4 e originalRows4 originalAdmission4 seed t = seed := by
  apply producerProfile4_eq_seed_of_dominated
  intro r _hr he
  exact False.elim (ht (original_eligible_coordinates_lower r t he))

theorem original_literalResidual_zero_below_cutoff (e chi : ℝ) (m : ℕ)
    (omega : ℝ) (N cap : ℕ) (p : Fin 4 → ℕ)
    (ht : ¬ ∀ i, (3 / 200 : ℝ) ≤ actualPrimeTupleLog N p i) :
    literalTupleResidualDifference (rawLevel e chi m omega (N : ℝ))
      (producerLevel4 e chi m omega (N : ℝ) originalRows4 originalAdmission4) N cap p = 0 := by
  have hf : producerLevel4 e chi m omega (N : ℝ) originalRows4 originalAdmission4
      (tupleHistory p) = frozenLevel e chi m omega (N : ℝ) (tupleHistory p) := by
    apply level4_outside
    intro r _hr h
    rw [tupleHistory_log] at h
    exact ht (original_eligible_coordinates_lower r _ h)
  unfold literalTupleResidualDifference
  rw [hf]
  simp [frozenLevel]

def originalFourthAdmittedCarrier (e chi : ℝ) (m : ℕ) (omega : ℝ) (N cap : ℕ) :
    Finset (Fin 4 → ℕ) :=
  firstExitAdmittedTuples 4 (policy e chi m omega (N : ℝ))
    (roughPrimeUniverse N cap 0 ((N : ℝ) ^ (19 / 96 : ℝ)))

def originalFourthPositiveCarrier (e chi : ℝ) (m : ℕ) (omega : ℝ) (N cap : ℕ) :
    Finset (Fin 4 → ℕ) :=
  (originalFourthAdmittedCarrier e chi m omega N cap).filter
    (fun p => ∀ i, (3 / 200 : ℝ) ≤ actualPrimeTupleLog N p i)

def originalFourthWeightedResidual (e chi : ℝ) (m : ℕ) (omega : ℝ) (N cap : ℕ)
    (p : Fin 4 → ℕ) : ℝ :=
  (∏ i, 1 / ((p i : ℝ) - 1)) *
    literalTupleResidualDifference (rawLevel e chi m omega (N : ℝ))
      (producerLevel4 e chi m omega (N : ℝ) originalRows4 originalAdmission4) N cap p

/-- The full original normalized raw subtree saving, before any deletion. -/
def originalFourthFullNormalizedSaving (e chi : ℝ) (m : ℕ) (omega : ℝ) (N cap : ℕ) : ℝ :=
  actualHistoricalFourthSaving (initialPolicy e m (N : ℝ))
    (rawLevel e chi m omega (N : ℝ))
    (producerLevel4 e chi m omega (N : ℝ) originalRows4 originalAdmission4)
    N cap ((N : ℝ) ^ (19 / 96 : ℝ)) * Real.log (N : ℝ) / singularSeries N

theorem originalFourthFullNormalizedSaving_eq_positiveCarrier
    (e chi : ℝ) (m : ℕ) (omega : ℝ) (N cap : ℕ) :
    originalFourthFullNormalizedSaving e chi m omega N cap =
      ∑ p ∈ originalFourthPositiveCarrier e chi m omega N cap,
        originalFourthWeightedResidual e chi m omega N cap p := by
  unfold originalFourthFullNormalizedSaving
  rw [actualHistoricalFourthSaving_eq_literalTupleSum]
  change (∑ p ∈ originalFourthAdmittedCarrier e chi m omega N cap,
    originalFourthWeightedResidual e chi m omega N cap p) = _
  symm
  unfold originalFourthPositiveCarrier
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hn
  have hnot : ¬ ∀ i, (3 / 200 : ℝ) ≤ actualPrimeTupleLog N p i :=
    fun h => hn (Finset.mem_filter.mpr ⟨hp,h⟩)
  unfold originalFourthWeightedResidual
  rw [original_literalResidual_zero_below_cutoff e chi m omega N cap p hnot, mul_zero]

private theorem originalFourthAdmittedCarrier_subset_box
    (e chi : ℝ) (m : ℕ) (omega : ℝ) (N cap : ℕ)
    (hc : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ)) :
    originalFourthAdmittedCarrier e chi m omega N cap ⊆
      actualPrimeBoxTuples N (fun _ : Fin 4 => (0 : ℝ)) (fun _ => (19 / 96 : ℝ)) := by
  intro p hp
  have hA := (mem_actualPrimeAdmittedTuples_iff_of_cutoff_le_cap 4
    (policy e chi m omega (N : ℝ)) N cap 0 ((N : ℝ) ^ (19 / 96 : ℝ)) hc p).mp hp
  apply mem_actualPrimeBoxTuples_iff.mpr
  intro i
  refine ⟨(hA.2.1 i).1, (hA.2.1 i).2.1, ?_, (hA.2.1 i).2.2.2⟩
  simpa only [Real.rpow_zero] using
    (show (1 : ℝ) ≤ p i by exact_mod_cast (hA.2.1 i).1.one_lt.le)

theorem originalFourthPositiveCarrier_eq_filter_box
    (e chi : ℝ) (m : ℕ) (omega : ℝ) (N cap : ℕ) (hN : 1 < N)
    (hc : (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ)) :
    originalFourthPositiveCarrier e chi m omega N cap =
      (actualPrimeBoxTuples N (fun _ : Fin 4 => (3 / 200 : ℝ)) (fun _ => (19 / 96 : ℝ))).filter
        (fun p => p ∈ originalFourthAdmittedCarrier e chi m omega N cap) := by
  ext p
  simp only [originalFourthPositiveCarrier, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hl⟩
    have hb := originalFourthAdmittedCarrier_subset_box e chi m omega N cap hc hp
    obtain ⟨hprime, hbox⟩ := (mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hb
    exact ⟨(mem_actualPrimeBoxTuples_log_iff hN _ _ p).mpr
      ⟨hprime,mem_logPrimeBox.mpr (fun i => ⟨hl i,(mem_logPrimeBox.mp hbox i).2⟩)⟩,hp⟩
  · rintro ⟨hb,hp⟩
    exact ⟨hp,fun i => (mem_logPrimeBox.mp ((mem_actualPrimeBoxTuples_log_iff hN _ _ p).mp hb).2 i).1⟩

/-- Complete rank-four arithmetic mean, including the entire original row
bank and every admitted tuple; no zero-cutoff remainder is omitted. -/
theorem tendsto_originalFourthFullNormalizedSaving
    (e chi : ℝ) (m : ℕ) (omega : ℝ) (cap : ℕ → ℕ)
    (hc : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) :
    Tendsto (fun N => originalFourthFullNormalizedSaving e chi m omega N (cap N))
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
      (𝓝 (∑ label ∈ activeAdoptedLabels e chi m,
        refinedBranchIntegral e chi m omega (3 / 200) originalRows4 originalAdmission4 label)) := by
  apply (tendsto_full_positive_original_correction e chi m omega (3 / 200)
    (by norm_num) (by norm_num) originalRows4 originalAdmission4 cap hc).congr'
  filter_upwards [(eventually_gt_atTop (1 : ℕ)).filter_mono
    (show atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N} ≤ atTop from inf_le_left),hc] with N hN hcap
  rw [originalFourthFullNormalizedSaving_eq_positiveCarrier,
    originalFourthPositiveCarrier_eq_filter_box e chi m omega N (cap N) hN hcap,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p ∈ originalFourthAdmittedCarrier e chi m omega N (cap N)
  · have hp' : p ∈ firstExitAdmittedTuples 4 (policy e chi m omega (N : ℝ))
          (roughPrimeUniverse N (cap N) 0 ((N : ℝ) ^ (19 / 96 : ℝ))) := hp
    simp only [if_pos hp, if_pos hp', originalFourthWeightedResidual]
  · have hp' : p ∉ firstExitAdmittedTuples 4 (policy e chi m omega (N : ℝ))
          (roughPrimeUniverse N (cap N) 0 ((N : ℝ) ^ (19 / 96 : ℝ))) := hp
    simp only [if_neg hp, if_neg hp', mul_zero]

private theorem legalExtended_eq_suzuki (seed : ℝ) (t : Point)
    (h : 1 < (seed - total t) / t 3) :
    extendedProfile seed t = (2 * Real.exp (-Real.eulerMascheroniConstant) / t 3) *
      suzukiContinuousUpperFactor ((seed - total t) / t 3) := by
  have hs : 1 < P1FourthNearOneKernel.residual seed t := h
  rw [extendedProfile, maxOneNormalized, max_eq_right hs.le, closedUpper_eq_actual hs]
  change (2 * Real.exp (-Real.eulerMascheroniConstant)) *
      (suzukiContinuousUpperFactor ((seed - total t) / t 3) / t 3) = _
  ring

/-- Full untrimmed F026 integral on the actual inherited/raised cap regions.
The normalized upper is upper = F/(2 exp gamma), not the unnormalized F. -/
def originalFourthFullIntegral (e chi : ℝ) (m : ℕ) (omega : ℝ) : ℝ :=
  ∑ label ∈ activeAdoptedLabels e chi m,
    ∫ t in logPrimeBox (fun _ : Fin 4 => (0 : ℝ)) (fun _ => (19 / 96 : ℝ)) ∩
      sourceBranch e chi m omega label,
      P1OriginalFourthArchiveSeed.archiveSeedDensity e (branchSeed e chi m label) t

/-- Recombine the complete eligibility atoms into the actual F026 kernel
on the untrimmed source. All excluded small-coordinate values are
identically zero even at the totalized zero-coordinate endpoints. -/
theorem original_refinedBranchIntegral_eq_full (e chi : ℝ) (m : ℕ) (omega : ℝ)
    (label : Label m) :
    refinedBranchIntegral e chi m omega (3 / 200) originalRows4 originalAdmission4 label =
      ∫ t in logPrimeBox (fun _ : Fin 4 => (0 : ℝ)) (fun _ => (19 / 96 : ℝ)) ∩
        sourceBranch e chi m omega label,
        P1OriginalFourthArchiveSeed.archiveSeedDensity e (branchSeed e chi m label) t := by
  classical
  let B := logPrimeBox (fun _ : Fin 4 => (3 / 200 : ℝ)) (fun _ => (19 / 96 : ℝ))
  let Z := logPrimeBox (fun _ : Fin 4 => (0 : ℝ)) (fun _ => (19 / 96 : ℝ))
  let R := sourceBranch e chi m omega label
  let C := B ∩ R
  let D := Z ∩ R
  let seed := branchSeed e chi m label
  let K := P1OriginalFourthArchiveSeed.archiveSeedDensity e seed
  let P := P1OriginalVariableFourthEligibilityPartition.Pattern originalRows4
  let W (s : P) := P1OriginalVariableFourthEligibilityPartition.wallAtom originalRows4 s
  let F (s : P) := P1OriginalVariableFourthCellTestLimit.fixedCellTest e originalRows4
    (P1OriginalVariableFourthEligibilityPartition.eligibleRows originalRows4 originalAdmission4 s) seed
  have hC : MeasurableSet C := (measurableSet_logPrimeBox _ _).inter
    (P1OriginalVariableFourthFullSourceActivation.measurableSet_sourceBranch e chi m omega label)
  have hD : MeasurableSet D := (measurableSet_logPrimeBox _ _).inter
    (P1OriginalVariableFourthFullSourceActivation.measurableSet_sourceBranch e chi m omega label)
  have hW (s : P) : MeasurableSet (W s) :=
    P1OriginalVariableFourthEligibilityPartition.measurableSet_wallAtom originalRows4 s
  have hCD : C ⊆ D := by
    intro t ht
    exact ⟨mem_logPrimeBox.mpr (fun i => ⟨(by norm_num : (0 : ℝ) ≤ 3 / 200).trans
      (mem_logPrimeBox.mp ht.1 i).1,(mem_logPrimeBox.mp ht.1 i).2⟩),ht.2⟩
  have hmatch (s : P) (t : Point) (ht : t ∈ C) (hw : t ∈ W s) :
      F s t * (∏ i : Fin 4, 1 / t i) = K t := by
    have hp (i : Fin 4) : 0 < t i :=
      (by norm_num : (0 : ℝ) < 3 / 200).trans_le (mem_logPrimeBox.mp ht.1 i).1
    have hs := sourceBranch_plus_legal e chi m omega label ht.2
    have hlo : 1 < (seed - total t) / t 3 := by
      apply (one_lt_div (hp 3)).mpr
      change (∑ i, t i) + t (Fin.last 3) < seed at hs
      rw [show (Fin.last 3 : Fin 4) = 3 by decide] at hs
      change t 3 < seed - ∑ i, t i
      linarith
    have hraise := producerProfile4_seed_le e originalRows4 originalAdmission4 seed t
    have hhi : 1 < (producerProfile4 e originalRows4 originalAdmission4 seed t - total t) / t 3 :=
      hlo.trans_le (div_le_div_of_nonneg_right (sub_le_sub_right hraise _) (hp 3).le)
    have hfixed := P1OriginalVariableFourthEligibilityPartition.producerProfile_eq_fixed_on_atom
      e seed originalRows4 originalAdmission4 s hw
    change (extendedProfile seed t -
      extendedProfile (P1OriginalVariableFourthCellTestLimit.fixedCellExponent e originalRows4
        (P1OriginalVariableFourthEligibilityPartition.eligibleRows originalRows4 originalAdmission4 s) seed t) t) *
      (∏ i : Fin 4, 1 / t i) = K t
    rw [← hfixed,legalExtended_eq_suzuki _ _ hlo,legalExtended_eq_suzuki _ _ hhi]
    rw [show K t = P1OriginalFourthArchiveSuzuki.archiveSuzukiKernel e seed t from
      (P1OriginalFourthArchiveSuzuki.archiveSuzukiKernel_eq_archiveSeedDensity e seed t hp).symm]
    rfl
  have hpart (t : Point) (ht : t ∈ C) :
      (∑ s : P, (W s).indicator (fun t => F s t * ∏ i : Fin 4, 1 / t i) t) = K t := by
    let s : P := P1OriginalVariableFourthEligibilityPartition.actualPattern originalRows4 t
    have hs : t ∈ W s :=
      P1OriginalVariableFourthEligibilityPartition.mem_actual_wallAtom originalRows4 t
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s),indicator_of_mem hs,hmatch s t ht hs]
    intro u _ hne
    apply indicator_of_notMem
    intro hu
    exact hne (P1OriginalVariableFourthEligibilityPartition.wallAtom_unique hu hs)
  have hInt (s : P) : IntegrableOn ((W s).indicator
      (fun t => F s t * ∏ i : Fin 4, 1 / t i)) C := by
    apply (IntegrableOn.indicator _ (hW s))
    apply IntegrableOn.mono_set _ (inter_subset_left : C ⊆ B)
    exact integrableOn_logPrimeBox_test_cube (by norm_num : (0 : ℝ) < 3 / 200)
      (F s) (P1OriginalVariableFourthCellTestLimit.continuousOn_fixedCellTest e originalRows4
        (P1OriginalVariableFourthEligibilityPartition.eligibleRows originalRows4 originalAdmission4 s)
        seed (3 / 200) (19 / 96) (by norm_num))
  have hzero (t : Point) (htD : t ∈ D) (htC : t ∉ C) : K t = 0 := by
    have hn : ¬ ∀ i, (3 / 200 : ℝ) ≤ t i := by
      intro hh
      exact htC ⟨mem_logPrimeBox.mpr (fun i => ⟨hh i,(mem_logPrimeBox.mp htD.1 i).2⟩),htD.2⟩
    have hs := original_profile_eq_seed_below_cutoff e seed t hn
    simp [K,P1OriginalFourthArchiveSeed.archiveSeedDensity,hs]
  change (∑ s : P, ∫ t in B ∩ (R ∩ W s), F s t * ∏ i : Fin 4, 1 / t i) =
    ∫ t in D, K t
  calc
    _ = ∑ s : P, ∫ t in C, (W s).indicator (fun t => F s t * ∏ i : Fin 4, 1 / t i) t := by
      apply Finset.sum_congr rfl
      intro s _
      rw [integral_indicator (hW s),Measure.restrict_restrict (hW s)]
      rw [show W s ∩ C = B ∩ (R ∩ W s) by
        ext t
        simp only [C, Set.mem_inter_iff]
        tauto]
    _ = ∫ t in C, ∑ s : P, (W s).indicator (fun t => F s t * ∏ i : Fin 4, 1 / t i) t := by
      symm
      exact integral_finsetSum _ (fun s _ => hInt s)
    _ = ∫ t in C, K t := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hC] with t ht
      exact hpart t ht
    _ = _ := by
      rw [← integral_indicator hC,← integral_indicator hD]
      apply integral_congr_ae
      apply ae_of_all
      intro t
      by_cases hc : t ∈ C
      · simp only [indicator_of_mem hc,indicator_of_mem (hCD hc)]
      · by_cases hd : t ∈ D
        · simp only [indicator_of_notMem hc,indicator_of_mem hd,hzero t hd hc]
        · simp only [indicator_of_notMem hc,indicator_of_notMem hd]

/-- F026 rank four for the actual original full policy and original bank,
in the exact factor-four, double-last-coordinate integral normalization. -/
theorem tendsto_originalFourthFullNormalizedSaving_F026
    (e chi : ℝ) (m : ℕ) (omega : ℝ) (cap : ℕ → ℕ)
    (hc : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) :
    Tendsto (fun N => originalFourthFullNormalizedSaving e chi m omega N (cap N))
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
      (𝓝 (originalFourthFullIntegral e chi m omega)) := by
  have h := tendsto_originalFourthFullNormalizedSaving e chi m omega cap hc
  unfold originalFourthFullIntegral
  have hsum : (∑ label ∈ activeAdoptedLabels e chi m,
      refinedBranchIntegral e chi m omega (3 / 200) originalRows4 originalAdmission4 label) =
      ∑ label ∈ activeAdoptedLabels e chi m,
        ∫ t in logPrimeBox (fun _ : Fin 4 => (0 : ℝ)) (fun _ => (19 / 96 : ℝ)) ∩
          sourceBranch e chi m omega label,
          P1OriginalFourthArchiveSeed.archiveSeedDensity e (branchSeed e chi m label) t :=
    Finset.sum_congr rfl (fun label _ => original_refinedBranchIntegral_eq_full e chi m omega label)
  rwa [hsum] at h

end
end ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh
