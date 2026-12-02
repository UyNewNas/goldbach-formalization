import ImbalancedChen.P1OriginalFourthAdmittedHistoricalArithmetic
import ImbalancedChen.P1OriginalFourthAdmittedHistoricalResidual
import ImbalancedChen.P1OriginalFourthAdmittedArchiveTrim
import ImbalancedChen.P1OriginalFourthArchiveSuzuki
import ImbalancedChen.P1OriginalCoarseFourthResidualDictionary
import ImbalancedChen.ActualRosserResidualDensity

/-!
The literal old-minus-new fourth PLUS residual on the original admitted
prime tuples converges uniformly to the same historical Suzuki test used
by the archived integral. The actual producer maximum is allowed to move
with the tuple. Both residual ratios stay in the proved compact interval
[1 + cubeMargin / 2, 5], so only the existing open legal compact estimate
is needed. The prime-density Jacobian is removed exactly once.
-/
namespace ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh

noncomputable section
open Set HistoricalThirdCoarse
open scoped Classical BigOperators
open MathlibNt.SieveTheory
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthArchiveSuzuki (archiveSuzukiKernel)
open P1OriginalVariableFourthContinuation (producerLevel4 producerProfile4
  frozenLevel_eq_rpow_seed)
open P1OriginalCoarseFourthResidual (tupleHistory literalTupleResidualDifference)
open HistoricalThirdCoarse.P1OriginalFourth (history4)
open P1OriginalFifthGrid400RefinedFullBoxCover (refinedMesh)

private theorem exists_archived_tuple_plus_uniform (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ cap : ℕ, (N : ℝ)^(19 / 96 : ℝ) ≤ cap →
      ∀ p ∈ actualPrimeBoxTuples N (fun _ : Fin 4 => (0 : ℝ)) (fun _ => (19 / 96 : ℝ)),
      (3 / 200 : ℝ) ≤ actualPrimeTupleLog N p 3 → ∀ lambda : ℝ,
      1 + cubeMargin / 2 ≤ (lambda - total (actualPrimeTupleLog N p)) /
        actualPrimeTupleLog N p 3 →
      (lambda - total (actualPrimeTupleLog N p)) / actualPrimeTupleLog N p 3 ≤ 5 →
      |actualSmallRosserPlusDensity N cap (p 3 : ℝ)
          ((N : ℝ)^lambda / (∏ i, p i : ℕ)) * Real.log (N : ℝ) / singularSeries N -
        (2 * Real.exp (-Real.eulerMascheroniConstant) / actualPrimeTupleLog N p 3) *
          suzukiContinuousUpperFactor ((lambda - total (actualPrimeTupleLog N p)) /
            actualPrimeTupleLog N p 3)| < η := by
  let C : Set (ℝ × ℝ) := Icc ((3 / 200 : ℝ), 1 + cubeMargin / 2) ((19 / 96 : ℝ), 5)
  let F : ℝ × ℝ → ℝ × ℝ := fun v => (v.2 * v.1, v.1)
  let T := F '' C
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hT : IsCompact T := isCompact_Icc.image hF
  have hLegal : ∀ v ∈ T, 0 < v.2 ∧ v.2 < v.1 := by
    rintro v ⟨u, hu, rfl⟩
    have hpos : 0 < u.1 := (by norm_num : (0 : ℝ) < 3 / 200).trans_le hu.1.1
    have hmargin : 1 < u.2 := (by norm_num [cubeMargin] : (1 : ℝ) < 1 + cubeMargin / 2).trans_le hu.1.2
    exact ⟨hpos, by dsimp [F]; nlinarith⟩
  obtain ⟨N₀, hN₀, h⟩ :=
    exists_actualSmallRosserPlusDensity_quotient_compact_normalized_threshold T hT hLegal η hη
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN hEven cap hcap p hp htlo lambda hlo hhi
  let t := actualPrimeTupleLog N p
  have hN1 : 1 < N := by omega
  have hpi := mem_actualPrimeBoxTuples_iff.mp hp
  have hpos : ∀ i, 0 < p i := fun i => (hpi i).1.pos
  have htpos : 0 < t 3 := (by norm_num : (0 : ℝ) < 3 / 200).trans_le htlo
  have hx := ((mem_actualPrimeBoxTuples_log_iff hN1 _ _ p).mp hp).2
  have httop : t 3 ≤ (19 / 96 : ℝ) := (mem_logPrimeBox.mp hx 3).2.le
  have hP : (0 : ℝ) < (∏ i, p i : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => hpos i)
  have hy : (0 : ℝ) < p 3 := by exact_mod_cast hpos 3
  have hparams : actualRosserQuotientParameters (N : ℝ) (∏ i, p i : ℕ) (p 3 : ℝ) lambda =
      (lambda - total t, t 3) := by
    change (lambda - Real.log (∏ i, p i : ℕ) / Real.log (N : ℝ), actualPrimeTupleLog N p 3) =
      (lambda - ∑ i, actualPrimeTupleLog N p i, actualPrimeTupleLog N p 3)
    rw [actualPrimeTupleLog_sum_prod p hpos]
  have hmem : (lambda - total t, t 3) ∈ T := by
    refine ⟨(t 3, (lambda - total t) / t 3), ⟨⟨htlo, hlo⟩, ⟨httop, hhi⟩⟩, ?_⟩
    dsimp [F]
    rw [div_mul_cancel₀ _ htpos.ne']
  have hh := h N hN hEven _ _ lambda hP hy
    (by rw [hparams]; exact hmem) cap ((hpi 3).2.2.2.le.trans hcap)
  simpa only [hparams] using hh

private theorem archived_test_cancel (e seed : ℝ) (t : Point) (ht : ∀ i, 0 < t i) :
    archiveSuzukiKernel e seed t * (∏ i : Fin 4, t i) =
      (2 * Real.exp (-Real.eulerMascheroniConstant) / t 3) *
          suzukiContinuousUpperFactor ((seed - total t) / t 3) -
        (2 * Real.exp (-Real.eulerMascheroniConstant) / t 3) *
          suzukiContinuousUpperFactor
            ((producerProfile4 e originalRows4 originalAdmission4 seed t - total t) / t 3) := by
  change (_ - _) * (∏ i : Fin 4, 1 / t i) * (∏ i : Fin 4, t i) = _
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hprod : (∏ i : Fin 4, (1 / t i) * t i) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    simp only [div_mul_cancel₀ 1 (ht i).ne']
  rw [hprod, mul_one]
  rfl

/-- The original admitted fourth prime source has a single uniform
arithmetic threshold on the original physical trim. The natural prefix
product, target deletion, covering cap, and historical policy are literal.
The conclusion is an arithmetic replacement estimate, not the prime-test
integral limit or a lower bound for the signed untrimmed complement. -/
theorem exists_first1500_actual_residual_approximation (δ : ℝ) (hδ : 0 < δ)
    (e : ℝ) (he : 0 < e) (he0 : e < commonE0 δ)
    (chi : ℝ) (hchi : 0 < chi) (hchie : chi ≤ e / 20) (mMin qMin : ℕ) :
    ∃ q₀ : ℕ, qMin ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      mMin ≤ refinedMesh q ∧ ∀ η : ℝ, 0 < η →
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ cap : ℕ, (N : ℝ)^(19 / 96 : ℝ) ≤ cap →
      ∀ omega : ℝ, omega ≤ 3 / 200 →
      ∀ p ∈ actualPrimeBoxTuples N (fun _ : Fin 4 => (0 : ℝ)) (fun _ => (19 / 96 : ℝ)),
      actualPrimeTupleLog N p ∈ supportTrim δ (originalFourthWireRows.take 1500) →
        let m := refinedMesh q
        let t := actualPrimeTupleLog N p
        let seed := exponent e chi m (prefix3 t)
        p ∈ firstExitAdmittedTuples 4 (policy e chi m omega (N : ℝ))
          (roughPrimeUniverse N cap 0 ((N : ℝ)^(19 / 96 : ℝ))) ∧
        |literalTupleResidualDifference (rawLevel e chi m omega (N : ℝ))
            (producerLevel4 e chi m omega (N : ℝ) originalRows4 originalAdmission4) N cap p -
          archiveSuzukiKernel e seed t * (∏ i : Fin 4, t i)| < η := by
  obtain ⟨q₁, hq₁Min, hq₁⟩ := exists_first1500_actual_refined_residual_bounds
    δ hδ e he he0 chi hchi hchie mMin qMin
  obtain ⟨q₂, _, hq₂⟩ := exists_first1500_original_fourth_prime_source
    δ hδ e he he0 chi hchi hchie mMin qMin
  refine ⟨max q₁ q₂, hq₁Min.trans (le_max_left _ _), ?_⟩
  intro q hq
  have hqA := hq₁ q ((le_max_left _ _).trans hq)
  have hqB := hq₂ q ((le_max_right _ _).trans hq)
  refine ⟨hqA.1, ?_⟩
  intro η hη
  obtain ⟨N₀, hN₀, hUniform⟩ := exists_archived_tuple_plus_uniform (η / 2) (by linarith)
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN hEven cap hcap omega hω p hp ht
  let m := refinedMesh q
  let t := actualPrimeTupleLog N p
  let seed := exponent e chi m (prefix3 t)
  let raised := producerProfile4 e originalRows4 originalAdmission4 seed t
  have hN1 : 1 < N := by omega
  obtain ⟨raw, hraw, htrim⟩ := (mem_supportTrim _ _ _).mp ht
  obtain ⟨hc, _, hlo, horder, hhi⟩ := hqA.2 raw hraw t htrim
  obtain ⟨hAdmitted, hseed, hnew⟩ := hqB.2 raw hraw N cap hN1 hcap omega hω p hp htrim
  refine ⟨hAdmitted, ?_⟩
  have hOld := hUniform N hN hEven cap hcap p hp (hc 3) seed hlo (horder.trans hhi)
  have hNew := hUniform N hN hEven cap hcap p hp (hc 3) raised (hlo.trans horder) hhi
  have hHistory : tupleHistory p = history4 p := by
    simp [tupleHistory, history4, List.ofFn_succ]
  have hRaw : rawLevel e chi m omega (N : ℝ) (rosserAncestor 3 (tupleHistory p)) =
      (N : ℝ)^seed := by
    rw [hHistory]
    change frozenLevel e chi m omega (N : ℝ) (history4 p) = _
    rw [frozenLevel_eq_rpow_seed, hseed]
  have hRaised : producerLevel4 e chi m omega (N : ℝ) originalRows4 originalAdmission4
      (tupleHistory p) = (N : ℝ)^raised := by
    rw [hHistory]
    exact hnew
  have htest := archived_test_cancel e seed t
    (fun i => (by norm_num : (0 : ℝ) < 3 / 200).trans_le (hc i))
  unfold literalTupleResidualDifference
  rw [hRaw, hRaised, htest]
  let oldDensity := actualSmallRosserPlusDensity N cap (p 3 : ℝ)
    ((N : ℝ)^seed / (∏ i, p i : ℕ))
  let newDensity := actualSmallRosserPlusDensity N cap (p 3 : ℝ)
    ((N : ℝ)^raised / (∏ i, p i : ℕ))
  let oldTest := (2 * Real.exp (-Real.eulerMascheroniConstant) / t 3) *
    suzukiContinuousUpperFactor ((seed - total t) / t 3)
  let newTest := (2 * Real.exp (-Real.eulerMascheroniConstant) / t 3) *
    suzukiContinuousUpperFactor ((raised - total t) / t 3)
  change |oldDensity * Real.log (N : ℝ) / singularSeries N - oldTest| < η / 2 at hOld
  change |newDensity * Real.log (N : ℝ) / singularSeries N - newTest| < η / 2 at hNew
  change |(oldDensity - newDensity) * Real.log (N : ℝ) / singularSeries N -
    (oldTest - newTest)| < η
  rw [sub_mul, sub_div]
  rw [abs_lt] at hOld hNew ⊢
  constructor <;> linarith only [hOld.1, hOld.2, hNew.1, hNew.2]

end
end ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh
