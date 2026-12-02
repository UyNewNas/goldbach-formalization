import ImbalancedChen.P1OriginalFourthAdmittedSuzukiLimit
import ImbalancedChen.P1OriginalVariableFourthFullActivePositiveLimit

/-!
F026, rank four: the full original arithmetic source. Every licensed
original row is supported above 3/200 in all four coordinates. The
complete small-coordinate contribution vanishes exactly; on the remaining
admitted carrier the closed PLUS quotient estimate pays the possible
negative finite residual. No monotonicity of finite Rosser sums is assumed.
-/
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
open P1OriginalFifthGrid400RefinedFullBoxCover (refinedMesh)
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

private theorem extendedProfile_antitone_strict (seed raised : ℝ) (t : Point)
    (hpos : 0 < t (Fin.last 3)) (hlegal : (∑ i, t i) + t (Fin.last 3) < seed)
    (horder : seed ≤ raised) :
    extendedProfile raised t ≤ extendedProfile seed t := by
  have hs : 1 < P1FourthNearOneKernel.residual seed t := (one_lt_div hpos).mpr (by linarith)
  have hr : P1FourthNearOneKernel.residual seed t ≤ P1FourthNearOneKernel.residual raised t :=
    div_le_div_of_nonneg_right (sub_le_sub_right horder _) hpos.le
  have hu := upper_antitone_gt_one hs (hs.trans_le hr) hr
  change suzukiContinuousUpperFactor (P1FourthNearOneKernel.residual raised t) / A ≤
    suzukiContinuousUpperFactor (P1FourthNearOneKernel.residual seed t) / A at hu
  have hu' := (div_le_div_iff_of_pos_right A_pos).mp hu
  unfold extendedProfile maxOneNormalized
  rw [max_eq_right hs.le, max_eq_right (hs.trans_le hr).le,
    closedUpper_eq_actual hs,closedUpper_eq_actual (hs.trans_le hr)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu' hpos.le) (by positivity)

private theorem original_branchSeed_le_one (e chi : ℝ) (he : 0 ≤ e) (m : ℕ)
    (label : Label m) : branchSeed e chi m label ≤ 1 := by
  unfold branchSeed
  split_ifs with h
  · have hj := (mem_cells e chi m _).mp h.2
    have hg := gamma_le_cap e _ he hj.1 hj.2.1
    change (gamma e (box m _) : ℝ) - 2 * e ≤ 1
    have hc : VariableEnvelope.cap ≤ (1 : ℝ) := by norm_num [VariableEnvelope.cap]
    linarith
  · unfold initial
    norm_num [VariableEnvelope.extendedDistributionCap]
    linarith

/-- Every admitted tuple above the actual row support cutoff has normalized
finite residual at least -eta eventually, uniformly over the entire original
bank, arbitrary rough cutoff and the admissible enumeration cap. -/
theorem exists_original_fourth_residual_lower_threshold (e chi : ℝ) (he : 0 ≤ e)
    (m : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ cap : ℕ, (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap : ℝ) →
      ∀ omega : ℝ, ∀ p ∈ originalFourthPositiveCarrier e chi m omega N cap,
        -η ≤ literalTupleResidualDifference (rawLevel e chi m omega (N : ℝ))
          (producerLevel4 e chi m omega (N : ℝ) originalRows4 originalAdmission4) N cap p := by
  obtain ⟨N₀,hN₀,hbound⟩ := exists_tuplePlus_bounded_levels_threshold
    (3 / 200) (19 / 96) 0 1 (by norm_num) (η/2) (by linarith)
  refine ⟨N₀,hN₀,?_⟩
  intro N hN hEven cap hc omega p hp
  have hN1 : 1 < N := by omega
  have hpp := (Finset.mem_filter.mp hp).1
  have hp0 := originalFourthAdmittedCarrier_subset_box e chi m omega N cap hc hpp
  have hpB := (Finset.mem_filter.mp
    (originalFourthPositiveCarrier_eq_filter_box e chi m omega N cap hN1 hc ▸ hp)).1
  let t := actualPrimeTupleLog N p
  have hbox := (mem_actualPrimeBoxTuples_log_iff hN1 _ _ p).mp hpB
  have hpos (i : Fin 4) : 0 < t i :=
    (by norm_num : (0 : ℝ) < 3 / 200).trans_le (mem_logPrimeBox.mp hbox.2 i).1
  obtain ⟨label,hlabel⟩ := exists_meshBranch m omega
    ((mem_actualPrimeBoxTuples_log_iff hN1 _ _ p).mp hp0).2
  have hsource := (mem_admitted_on_meshBranch_iff e chi m omega (3 / 200) N cap
    hN1 hc p hpB label hlabel).mp hpp
  let seed := branchSeed e chi m label
  let raised := producerProfile4 e originalRows4 originalAdmission4 seed t
  have hlegal : (∑ i, t i) + t (Fin.last 3) < seed :=
    sourceBranch_plus_legal e chi m omega label hsource
  have hseedge : 0 ≤ seed := by
    have hsum : 0 ≤ ∑ i, t i := Finset.sum_nonneg (fun i _ => (hpos i).le)
    linarith [hpos (Fin.last 3)]
  have hseedle := original_branchSeed_le_one e chi he m label
  have hraise := producerProfile_mem_interval e seed originalRows4 originalAdmission4 t
  have hraisele : raised ≤ 1 := hraise.2.trans (max_le hseedle (by
    have hc' : VariableEnvelope.cap ≤ (1 : ℝ) := by norm_num [VariableEnvelope.cap]
    linarith))
  have ho := hbound N hN hEven cap hc p hpB seed ⟨hseedge,hseedle⟩ hlegal.le
  have hn := hbound N hN hEven cap hc p hpB raised ⟨hseedge.trans hraise.1,hraisele⟩
    (hlegal.le.trans hraise.1)
  have hnon := extendedProfile_antitone_strict seed raised t (hpos _) hlegal hraise.1
  rw [literalResidual_eq_branch_profile e chi m omega label N cap hN1 p
    (fun i => (hbox.1 i).1.pos) hlabel originalRows4 originalAdmission4]
  change -η ≤ fourthTuplePlusResidualP1 N cap seed p - fourthTuplePlusResidualP1 N cap raised p
  have hoo := (abs_lt.mp ho).1
  have hnn := (abs_lt.mp hn).2
  change -(η/2) < fourthTuplePlusResidualP1 N cap seed p - extendedProfile seed t at hoo
  change fourthTuplePlusResidualP1 N cap raised p - extendedProfile raised t < η/2 at hnn
  linarith

/-- The omitted signed complement of the same actual full carrier is
bounded below by an arbitrarily small negative error. Only the uniform
closed PLUS quotient estimate is used; finite Rosser monotonicity is not. -/
theorem eventually_originalFourthFull_ge_trim_sub (δ e chi : ℝ) (hδ : 0 < δ)
    (he : 0 ≤ e) (m : ℕ) (η : ℝ) (hη : 0 < η) (cap : ℕ → ℕ) (omega : ℕ → ℝ)
    (hc : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ))
    (hcarrier : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (originalFourthAdmittedCarrier e chi m (omega N) N (cap N)).filter
        (fun p => actualPrimeTupleLog N p ∈ supportTrim δ (originalFourthWireRows.take 1500)) =
        first1500TrimPrimeTuples δ N) :
    ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      first1500TrimResidualSum δ e chi m (omega N) N (cap N) - η ≤
        originalFourthFullNormalizedSaving e chi m (omega N) N (cap N) := by
  let l : Filter ℕ := atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}
  let B (N : ℕ) := actualPrimeBoxTuples N (fun _ : Fin 4 => (3 / 200 : ℝ)) (fun _ => (19 / 96 : ℝ))
  let w (p : Fin 4 → ℕ) : ℝ := ∏ i, 1 / ((p i : ℝ) - 1)
  have hmasslimit := (tendsto_actualPrimeBoxMass
    (fun _ : Fin 4 => (3 / 200 : ℝ)) (fun _ => (19 / 96 : ℝ))
    (fun _ => by norm_num) (fun _ => by norm_num)).mono_left
      (show l ≤ atTop from inf_le_left)
  obtain ⟨M,hM,hmass⟩ := exists_eventually_bounded_mass_of_tendsto hmasslimit
  have hM1 : 0 < M + 1 := by linarith
  obtain ⟨N₀,hN₀,hbound⟩ := exists_original_fourth_residual_lower_threshold e chi he m
    (η/(M+1)) (div_pos hη hM1)
  have hlarge : ∀ᶠ N in l, N₀ ≤ N := (eventually_ge_atTop N₀).filter_mono inf_le_left
  have hEven : ∀ᶠ N in l, 0 < N ∧ Even N :=
    Eventually.filter_mono inf_le_right (by simp)
  filter_upwards [hlarge,hEven,hc,hcarrier,hmass] with N hN hE hcap hT hMbox
  have hN1 : 1 < N := by omega
  let P := originalFourthPositiveCarrier e chi m (omega N) N (cap N)
  let T := first1500TrimPrimeTuples δ N
  let f := originalFourthWeightedResidual e chi m (omega N) N (cap N)
  have hPB : P ⊆ B N := by
    rw [show P = originalFourthPositiveCarrier e chi m (omega N) N (cap N) from rfl,
      originalFourthPositiveCarrier_eq_filter_box e chi m (omega N) N (cap N) hN1 hcap]
    exact Finset.filter_subset _ _
  have hTP : T ⊆ P := by
    intro p hp
    have hp' : p ∈ (originalFourthAdmittedCarrier e chi m (omega N) N (cap N)).filter
        (fun p => actualPrimeTupleLog N p ∈ supportTrim δ (originalFourthWireRows.take 1500)) := by
      rw [hT]
      exact hp
    obtain ⟨had,ht⟩ := Finset.mem_filter.mp hp'
    obtain ⟨raw,hr,htrim⟩ := (mem_supportTrim _ _ _).mp ht
    have ha := P1OriginalFourthManifestDirectGeometry.firstManifest_prefix_admitted.2 raw hr
    exact Finset.mem_filter.mpr ⟨had,original_eligible_coordinates_lower raw.toProducerRow _
      ⟨ha,trimmedBox_subset _ hδ.le htrim⟩⟩
  have hPTB : P \ T ⊆ B N := (Finset.sdiff_subset : P \ T ⊆ P).trans hPB
  have hweight : ∑ p ∈ P \ T, w p ≤ M + 1 := by
    calc
      _ ≤ actualPrimeBoxMass N (fun _ : Fin 4 => (3 / 200 : ℝ)) (fun _ => (19 / 96 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hPTB (fun _ hp _ => actualPrimeBoxWeight_nonneg hp)
      _ ≤ M + 1 := hMbox.trans (by linarith)
  have hcomp : -η ≤ ∑ p ∈ P \ T, f p := by
    calc
      -η = -(η/(M+1)) * (M+1) := by field_simp [ne_of_gt hM1]
      _ ≤ -(η/(M+1)) * (∑ p ∈ P \ T, w p) :=
        mul_le_mul_of_nonpos_left hweight (neg_nonpos.mpr (div_nonneg hη.le hM1.le))
      _ = ∑ p ∈ P \ T, w p * (-(η/(M+1))) := by rw [Finset.mul_sum]; congr 1; funext p; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        exact mul_le_mul_of_nonneg_left
          (hbound N hN hE.2 (cap N) hcap (omega N) p (Finset.mem_sdiff.mp hp).1)
          (actualPrimeBoxWeight_nonneg (hPTB hp))
  have hsplit : (∑ p ∈ P \ T, f p) + ∑ p ∈ T, f p = ∑ p ∈ P, f p :=
    Finset.sum_sdiff hTP
  rw [originalFourthFullNormalizedSaving_eq_positiveCarrier]
  change (∑ p ∈ T, f p) - η ≤ ∑ p ∈ P, f p
  linarith

/-- The original Q80 floor now holds on the complete actual raw fourth
subtree saving, not just the first 1500 physical trim. -/
theorem exists_originalFourthFullNormalizedSaving_gain (η : ℝ) (hη : 0 < η) :
    ∃ e₀ : ℝ, 0 < e₀ ∧
      ∀ e : ℝ, 0 < e → e < e₀ → ∀ chi : ℝ, 0 < chi → chi ≤ e / 20 →
      ∀ mMin qMin : ℕ, ∃ q₀ : ℕ, qMin ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
        let m := refinedMesh q
        mMin ≤ m ∧ ∀ (cap : ℕ → ℕ) (omega : ℕ → ℝ),
          (∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
            (N : ℝ) ^ (19 / 96 : ℝ) ≤ (cap N : ℝ)) →
          (∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
            omega N ≤ 3 / 200) →
          ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
            (3342323542555344579 : ℝ) / 2^80 - η <
              originalFourthFullNormalizedSaving e chi m (omega N) N (cap N) := by
  obtain ⟨δ,e₁,hδ,he₁,hgain⟩ := exists_first1500_actual_trimmed_residual_gain (η/2) (by linarith)
  refine ⟨min e₁ (commonE0 δ),lt_min he₁ (commonE0_pos hδ),?_⟩
  intro e he hes chi hchi hchie mMin qMin
  obtain ⟨q₁,hqMin,hq₁⟩ := hgain e he (lt_min_iff.mp hes).1 chi hchi hchie mMin qMin
  obtain ⟨q₂,_,hq₂⟩ := exists_first1500_actual_trimmed_residual_sum_error δ hδ e he
    (lt_min_iff.mp hes).2 chi hchi hchie mMin qMin
  refine ⟨max q₁ q₂,hqMin.trans (le_max_left _ _),?_⟩
  intro q hq
  have hg := hq₁ q ((le_max_left _ _).trans hq)
  have hcarr := hq₂ q ((le_max_right _ _).trans hq)
  refine ⟨hg.1,?_⟩
  intro cap omega hc hω
  have ht := (hcarr.2 cap omega hc hω).1
  have hcomp := eventually_originalFourthFull_ge_trim_sub δ e chi hδ he.le
    (refinedMesh q) (η/2) (by linarith) cap omega hc ht
  filter_upwards [hg.2 cap omega hc hω,hcomp] with N hgainN hcompN
  linarith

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
