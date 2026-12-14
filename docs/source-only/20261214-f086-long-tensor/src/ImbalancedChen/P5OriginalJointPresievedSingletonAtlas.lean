import ImbalancedChen.P5OriginalJointPresievedSmoothTrim
import ImbalancedChen.P5OriginalPrimeAtlasReserveBranches
import ImbalancedChen.P5IndependentTestPrimeChartUniformCutoff

/-! F086 V4: exact historical rank-one independent source atlas.
The constant-one licence only supplies smooth integer extension;
it is NOT the full all-rank Family support/derivative licence.
The same common-beta rho appears in every reserve. SOURCE ONLY. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Filter
open scoped BigOperators
open OriginalJointPresievedCompiler OriginalJointPresievedCentrePayment
open ImbalancedChen.PrimeProducts
open LicensedOriginalIntegerProfile ExactOriginalSmoothDyadicPartition
open ActualLabelledPrimeSmoothCharts OriginalPrimeAllGroupHBDiscrepancy
open OriginalPrimeAtlasReserveBranches IndependentTestPrimeChartUniformCutoff
open IndependentPrimeSourceWordDictionary
open Part3.AllKLambdaChartCorrection Part3.OriginalProperPowerActualChart

/-- The original unweighted inclusive prime prefix has exactly one
independent source coordinate. No physical modulus label is a source slot. -/
def singletonUnitLicence : Licence 1 (fun _ => (1:ℝ)) where
  ambient := fun _ => 1
  smooth := contDiff_const
  agrees_on_primes := by intro u hu; rfl

theorem singletonUnitLicence_list {ps : List ℕ} (hlen : ps.length=1) :
    listExtension singletonUnitLicence ps=1 := by
  simp [listExtension,singletonUnitLicence,hlen]

/-- The original complete signed PP is exactly the historical atlas
on the NEW common-beta coefficient, not the old native sigma. -/
theorem actual_common_beta_singleton_atlas
    (n N : ℕ) (etaQ : ℚ) (w B trim zeta : ℝ) (E : ℕ×ℕ→Prop) :
    let Q := activeSupport n N etaQ w B E
    let rho := jointPresievedSigma n N etaQ w B E
    let c := fun q => (rho q:ℂ)
    (actualCommonBetaSingletonPP n N etaQ w B E:ℂ) =
      trimReserve singletonUnitLicence N N trim Q c +
      ∑ js∈chartBank N 1,
        (mediumAtlas singletonUnitLicence 1 N N trim (originalMediumLow zeta js)
            (originalMediumHigh zeta js) Q c js +
          noMediumAtlas singletonUnitLicence 1 N N trim (originalMediumLow zeta js)
            (originalMediumHigh zeta js) Q c js -
          properPowerReserve singletonUnitLicence 1 N N trim Q c js +
          roughPrimeReserve singletonUnitLicence 1 N N trim Q c js) := by
  dsimp only [actualCommonBetaSingletonPP,P5S1SingletonPP.singletonWeight]
  exact original_prime_discrepancy_mode_carriers singletonUnitLicence 1 N N
    trim zeta _ _

/-- The active original rank-one chart gives its own geometric floor
from the literal eta, and its own dyadic window, not from modulus q. -/
theorem actual_unit_singleton_chart_windows
    {N : ℕ} (hN : 0<N) (trim : ℝ) {js ps : List ℕ}
    (hjs : js∈chartBank N 1) (hps : ps∈primeTuples N 1)
    (hactive : originalChart singletonUnitLicence N trim js ps≠0) :
    js.length=1 ∧
      List.Forall₂ (fun j p => psi ActualEtaPsiOccurrenceBudget.chi ((p:ℝ)/R j)≠0 ∧
        R j/2≤(p:ℝ) ∧ (p:ℝ)≤2*R j) js ps ∧
      ∀ p∈ps, (N:ℝ)^(1-trim)≤(p:ℝ) ∧ (p:ℝ)≤N := by
  obtain ⟨hlen,hprime⟩ := primeTuples_spec N 1 hps
  have hprod (p : ℕ) (hp : p∈ps) : ps.prod=p := by
    cases ps with
    | nil => simp at hp
    | cons x xs =>
      have hx : xs=[] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst xs
      simpa using (show x=p from (List.mem_singleton.mp hp).symm)
  have h := hactive
  simp only [originalChart,chartTerm,trimmedWeight] at h
  have htuple := (mul_ne_zero_iff.mp h).1
  have he := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2).1
  refine ⟨(words_spec _ _ _ hjs).1,?_,?_⟩
  · exact profile_nonzero_support ActualEtaPsiOccurrenceBudget.chi
      (fun t ht=>actual_chi_one ht) (fun t ht=>actual_chi_zero ht) js ps htuple
  · intro p hp
    have hpw : singletonTrimWeight N trim p≠0 := by
      intro hz
      apply he
      rw [hprod p hp]
      exact_mod_cast hz
    exact ⟨(singletonTrimWeight_nonzero_scale hN trim hpw).le,
      by exact_mod_cast (hprime p hp).2.2⟩

/-- All actual retained prime words are above the literal original
pre-HB cutoff, using one threshold for the full chart bank. -/
theorem eventually_unit_singleton_rough_reserve_zero
    (trim : ℝ) (ht : trim<1) :
    ∀ᶠ N : ℕ in atTop, ∀ Q : Finset ℕ, ∀ rho : ℕ→ℂ,
      ∀ js∈chartBank N 1,
        roughPrimeReserve singletonUnitLicence 1 N N trim Q rho js=0 := by
  obtain ⟨N0,hcut⟩ := independent_test_chart_cutoff_eventual 1 (1-trim) (by linarith)
  filter_upwards [eventually_ge_atTop N0,eventually_gt_atTop (0:ℕ)]
    with N hN hpos
  intro Q rho js hjs
  unfold roughPrimeReserve
  apply Finset.sum_eq_zero
  intro ps hps
  by_cases hc : originalChart singletonUnitLicence N trim js ps=0
  · simp [hc]
  · obtain ⟨hlen,hwin,hsource⟩ := actual_unit_singleton_chart_windows hpos trim hjs hps hc
    have hz := hcut N hN 1 le_rfl le_rfl ActualEtaPsiOccurrenceBudget.chi
      js ps hlen hwin hsource
    have hp : primeOnly ps := fun p hp => ((primeTuples_spec N 1 hps).2 p hp).1
    have hr : ∀ p∈ps,beforeHBCutoff 1 js<(p:ℝ) :=
      fun p hp => hz.trans_le (hsource p hp).1
    rw [roughWord_one_on_prime_word _ hp hr]
    simp

/-- All-group atlas with the exact zero rough-prime correction removed.
The actual proper-power reserve stays in the formula. -/
theorem eventually_actual_singleton_atlas_no_rough
    (trim : ℝ) (ht : trim<1) :
    ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ) (etaQ : ℚ) (w B zeta : ℝ)
      (E : ℕ×ℕ→Prop),
      let Q := activeSupport n N etaQ w B E
      let c := fun q => (jointPresievedSigma n N etaQ w B E q:ℂ)
      (actualCommonBetaSingletonPP n N etaQ w B E:ℂ) =
        trimReserve singletonUnitLicence N N trim Q c +
        ∑ js∈chartBank N 1,
          (mediumAtlas singletonUnitLicence 1 N N trim (originalMediumLow zeta js)
              (originalMediumHigh zeta js) Q c js +
            noMediumAtlas singletonUnitLicence 1 N N trim (originalMediumLow zeta js)
              (originalMediumHigh zeta js) Q c js -
            properPowerReserve singletonUnitLicence 1 N N trim Q c js) := by
  filter_upwards [eventually_unit_singleton_rough_reserve_zero trim ht] with N hz
  intro n etaQ w B zeta E
  dsimp only
  rw [actual_common_beta_singleton_atlas]
  congr 1
  apply Finset.sum_congr rfl
  intro js hjs
  rw [hz _ _ js hjs,add_zero]

#print axioms singletonUnitLicence_list
#print axioms actual_common_beta_singleton_atlas
#print axioms actual_unit_singleton_chart_windows
#print axioms eventually_unit_singleton_rough_reserve_zero
#print axioms eventually_actual_singleton_atlas_no_rough
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
