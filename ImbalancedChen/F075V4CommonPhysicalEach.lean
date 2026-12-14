import ImbalancedChen.P5OriginalLowerSourceTable
import ImbalancedChen.P5OriginalStartsRoundingWalls

/-!
F075.each/minor/support (V4): one actual small-beta parameter and one rounding mesh serve
the original first lower table and the original restored second table.
The shared beta reserve is selected once, before either coarse table.
The two existing policy-specific rounding theorems then permit a common
smaller tau. All policies below are the literal originalLowerSourceTable
consumers; no free CandidateBank or assumed density estimate is used.

This adds the separate per-start density exports before combining them.
This is the direct physical-density handoff. It does not assert a signed
prime-progression estimate or a Chen counting endpoint.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter Topology
open scoped Classical BigOperators
open P2LowerCapPlanIntegerRetention P2LowerFiniteCellRounding
open P2OriginalLowerCompactStartCapConstructor
open P5OriginalStartsCommonBetaCount

/-- Every divisor in the complete rounded rough carrier avoids the
target's prime factors, including newly retained negative coefficients. -/
theorem f075_rough_universe_coprime (N cap : ℕ) (w z : ℝ) {d : ℕ}
    (hd : d ∈ P2LowerFiniteCellRounding.«universe» N cap w z) :
    d.Coprime N := by
  have hP := roughProduct_squarefree N cap w z
  have hdvd := (Nat.mem_divisors.mp hd).1
  have heq : (roughProduct N cap w z).primeFactors =
      (roughPrimeUniverse N cap w z).toFinset := by
    have hprod : (∏ p ∈ (roughPrimeUniverse N cap w z).toFinset, p) =
        (roughPrimeUniverse N cap w z).prod := by
      simpa using List.prod_toFinset (fun p : ℕ => p) (roughPrimeUniverse_nodup N cap w z)
    change (roughPrimeUniverse N cap w z).prod.primeFactors = _
    rw [← hprod]
    exact Nat.primeFactors_prod (fun p hp =>
      mem_roughPrimeUniverse_prime (List.mem_toFinset.mp hp))
  rw [← Nat.prod_primeFactors_of_squarefree (universe_squarefree N cap w z hd),
    Nat.coprime_prod_left_iff]
  intro p hp
  have hpP : p ∈ (roughProduct N cap w z).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans hdvd, hP.ne_zero⟩
  rw [heq] at hpP
  have hpc := List.mem_toFinset.mp hpP
  exact (mem_roughPrimeUniverse_prime hpc).coprime_iff_not_dvd.mpr
    (mem_roughPrimeUniverse_not_dvd hpc)

/-- The literal complete small/rough carrier is squarefree and avoids N. -/
theorem f075_compiled_carrier_arithmetic (N cap : ℕ) (w z : ℝ) {q : ℕ}
    (hq : q ∈ P2LowerFiniteCellBetaCompiler.support N cap w z) :
    Squarefree q ∧ q.Coprime N := by
  rcases Finset.mem_image.mp hq with ⟨⟨a, b⟩, hab, rfl⟩
  have ha := (Finset.mem_product.mp hab).1
  have hb := (Finset.mem_product.mp hab).2
  refine ⟨?_, ?_⟩
  · exact (Nat.squarefree_mul (smallPrimeSupportedAt_coprime_roughPrimeSupportedAt
      (actualSmallRosserSupport_smallPrimeSupportedAt N cap w ha)
      (universe_rough N cap w z hb))).mpr
        ⟨actualSmallRosserSupport_squarefree N cap w ha,
          universe_squarefree N cap w z hb⟩
  · exact (actualSmallRosserSupport_coprime_target N cap w ha).mul_left
      (f075_rough_universe_coprime N cap w z hb)

/-- No nonzero physical coefficient lies outside that same carrier. -/
theorem f075_compiled_nonzero_arithmetic (retainEven : List ℕ → Bool)
    (N cap : ℕ) (w z tau L : ℝ) {q : ℕ}
    (hq : P2LowerFiniteCellBetaCompiler.rho retainEven N cap w z tau L q ≠ 0) :
    q ∈ P2LowerFiniteCellBetaCompiler.support N cap w z ∧
      Squarefree q ∧ q.Coprime N := by
  have hm : q ∈ P2LowerFiniteCellBetaCompiler.support N cap w z := by
    by_contra hn
    apply hq
    change smallRoughRho _ _ _ _ _ q = 0
    exact smallRoughRho_eq_zero_of_not_mem _ _ _ _ _ hn
  exact ⟨hm, f075_compiled_carrier_arithmetic N cap w z hm⟩

/-- The true first lower source and restored second lower source share
epsilon, tau, rho and the target threshold. Beta and rounding each use
delta/8 per occurrence, so the original 3+1 weights pay exactly delta. -/
theorem exists_originalLowerSource_common_physical_density_each
    (delta epsilonMax : ℝ) (hd : 0 < delta) (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
      ∀ (m : ℕ) (Sa Sh : CompactStart) (e : ℚ) (rho tauMax : ℝ),
        Sa.start = .first → Sh.start = .second →
        0 ≤ rho → rho ≤ 1 / 2500 → 0 < tauMax →
        ∃ tau : ℝ, 0 < tau ∧ tau ≤ tauMax ∧
          tau ≤ ordinaryNu * epsilon ^ 2 / 10000 ∧
        ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
        let ra := retainEven (compactPlan Sa (originalLowerSourceTable Sa m e rho) rho)
          (Sa.epsilon : ℝ) (startCutoff Sa.start : ℝ) (baselineCap rho) N
        let rh := sourceBankRestoredPolicyFromTable Sh
          (originalLowerSourceTable Sh m e rho) rho N
        let carrierA := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
          (commonPresieve epsilon N) (cutoffA N)
        let carrierH := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
          (commonPresieve epsilon N) (cutoffH N)
        let physicalA := P2LowerFiniteCellBetaCompiler.rho ra N (commonCap N)
          (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N)
        let physicalH := P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N)
          (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)
        (∀ n : ℤ, physicalDivisorSum carrierA physicalA n.natAbs ≤
          actualSmallRoughIndicator N (cutoffA N) n) ∧
        (∀ n : ℤ, physicalDivisorSum carrierH physicalH n.natAbs ≤
          actualSmallRoughIndicator N (cutoffH N) n) ∧
        (∀ q : ℕ, |physicalA q| ≤ 1) ∧
        (∀ q : ℕ, |physicalH q| ≤ 1) ∧
        ((rawFullStart N (cutoffA N) ra -
            delta * singularSeries N / Real.log (N : ℝ) / 4 ≤
              physicalDensitySum carrierA physicalA) ∧
          (rawFullStart N (cutoffH N) rh -
            delta * singularSeries N / Real.log (N : ℝ) / 4 ≤
              physicalDensitySum carrierH physicalH) ∧
          (3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh -
            delta * singularSeries N / Real.log (N : ℝ) ≤
              3 * physicalDensitySum carrierA physicalA +
                physicalDensitySum carrierH physicalH)) ∧
        (∀ q : ℕ, physicalA q ≠ 0 →
          (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) ∧
        (∀ q : ℕ, physicalH q ≠ 0 →
          (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) ∧
        (∀ q : ℕ, physicalA q ≠ 0 →
          q ∈ carrierA ∧ Squarefree q ∧ q.Coprime N) ∧
        (∀ q : ℕ, physicalH q ≠ 0 →
          q ∈ carrierH ∧ Squarefree q ∧ q.Coprime N) := by
  have hnu : 0 < ordinaryNu := by norm_num [ordinaryNu]
  have hd8 : 0 < delta / 8 := by positivity
  let r : ℝ := (19 / 125) / ordinaryNu
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨epsilon, he, he8, heMax, _her, D0, _hD0, hdensity⟩ :=
    exists_actual_compiled_raw_density_reserve_paid_beta
      r ((delta / 8) * ordinaryNu) (min (1 / 10000) epsilonMax)
      hr (mul_pos hd8 hnu) (lt_min (by norm_num) hepsilonMax)
  have heSmall : epsilon < 1 / 10000 := heMax.trans_le (min_le_left _ _)
  let alpha := ordinaryNu * epsilon ^ 2
  have ha : 0 < alpha := mul_pos hnu (sq_pos_of_pos he)
  have hsq : epsilon ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := by nlinarith
  have haA : alpha < 417 / 5000 := by
    dsimp [alpha]
    norm_num [ordinaryNu]
    linarith only [hsq]
  have haH : alpha < 19 / 125 := by linarith only [haA]
  have hpower : Tendsto rootLevel atTop atTop :=
    (tendsto_rpow_atTop hnu).comp tendsto_natCast_atTop_atTop
  obtain ⟨Nd, hNd⟩ := eventually_atTop.mp
    (hpower.eventually (eventually_ge_atTop D0))
  refine ⟨epsilon, he, heSmall, heMax.trans_le (min_le_right _ _), ?_⟩
  intro m Sa Sh e rho tauMax _hSa _hSh hrho hrhoMax htMax
  let Ta := originalLowerSourceTable Sa m e rho
  let Th := originalLowerSourceTable Sh m e rho
  have hbase : baselineCap rho ≤ topCap := by
    norm_num [baselineCap, topCap]
    linarith
  have hmA : 2 * (417 / 5000 : ℝ) < baselineCap rho := by
    norm_num [baselineCap]
    linarith
  obtain ⟨ta, hta, Na, hNa, hroundA⟩ :=
    exists_compact_roundingLoss_paid Sa Ta rho alpha (417 / 5000) (delta / 8)
      ha haA hd8 hmA hbase
  obtain ⟨th, hth, Nh, _hNh, hroundH⟩ :=
    exists_sourceBank_restored_roundingLoss_paid_of_table Sh Th rho alpha (delta / 8)
      hrho hrhoMax ha haH hd8
  let tau := min (min ta th) (min tauMax (alpha / 10000))
  have ht : 0 < tau := lt_min (lt_min hta hth) (lt_min htMax (by positivity))
  have htA : tau ≤ ta := (min_le_left _ _).trans (min_le_left _ _)
  have htH : tau ≤ th := (min_le_left _ _).trans (min_le_right _ _)
  have htM : tau ≤ tauMax := (min_le_right _ _).trans (min_le_left _ _)
  have htP : tau ≤ ordinaryNu * epsilon ^ 2 / 10000 :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨tau, ht, htM, htP, max Nd (max Na Nh),
    hNa.trans ((le_max_left Na Nh).trans (le_max_right Nd (max Na Nh))), ?_⟩
  intro N hN hEven
  have hNd' : Nd ≤ N := (le_max_left _ _).trans hN
  have hNa' : Na ≤ N := (le_max_left Na Nh).trans ((le_max_right Nd (max Na Nh)).trans hN)
  have hNh' : Nh ≤ N := (le_max_right Na Nh).trans ((le_max_right Nd (max Na Nh)).trans hN)
  have hN2 : 2 ≤ N := hNa.trans hNa'
  have hNpos : 0 < N := by omega
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNposR : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hlog := Real.log_pos hN1
  obtain ⟨hL, hwL, hwA, hwH, haCap, hhCap⟩ := original_common_gates he he8 hN2
  let ra := retainEven (compactPlan Sa Ta rho) (Sa.epsilon : ℝ)
    (startCutoff Sa.start : ℝ) (baselineCap rho) N
  let rh := sourceBankRestoredPolicyFromTable Sh Th rho N
  let carrierA := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
    (commonPresieve epsilon N) (cutoffA N)
  let carrierH := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
    (commonPresieve epsilon N) (cutoffH N)
  let physicalA := P2LowerFiniteCellBetaCompiler.rho ra N (commonCap N)
    (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N)
  let physicalH := P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N)
    (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact P2LowerFiniteCellBetaCompiler.rho_minorant ra N (commonCap N)
      (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N)
      hL hwL hwA haCap n
  · intro n
    exact P2LowerFiniteCellBetaCompiler.rho_minorant rh N (commonCap N)
      (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)
      hL hwL hwH hhCap n
  · intro q
    exact P2LowerFiniteCellBetaCompiler.rho_abs_le_one ra N (commonCap N)
      (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N) q
  · intro q
    exact P2LowerFiniteCellBetaCompiler.rho_abs_le_one rh N (commonCap N)
      (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N) q
  · have hH : rootLevel N ^ r = cutoffH N := by
      unfold rootLevel cutoffH
      rw [← Real.rpow_mul hNposR.le]
      dsimp [r, ordinaryNu]
      norm_num
    have hAH : cutoffA N ≤ cutoffH N :=
      Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
    have hbetaA := hdensity (rootLevel N) (hNd N hNd') N (commonCap N)
      hNpos hEven ra (cutoffA N) tau hwA (hAH.trans hH.ge) (hwA.trans haCap)
    have hbetaH := hdensity (rootLevel N) (hNd N hNd') N (commonCap N)
      hNpos hEven rh (cutoffH N) tau hwH hH.ge (hwH.trans hhCap)
    change rawFullStart N (cutoffA N) ra -
      actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
        roundingLoss ra N (commonCap N) (commonPresieve epsilon N) (cutoffA N) tau -
      ((delta / 8) * ordinaryNu) * singularSeries N / Real.log (rootLevel N) ≤
        physicalDensitySum carrierA physicalA at hbetaA
    change rawFullStart N (cutoffH N) rh -
      actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
        roundingLoss rh N (commonCap N) (commonPresieve epsilon N) (cutoffH N) tau -
      ((delta / 8) * ordinaryNu) * singularSeries N / Real.log (rootLevel N) ≤
        physicalDensitySum carrierH physicalH at hbetaH
    have hcancel : ((delta / 8) * ordinaryNu) * singularSeries N / Real.log (rootLevel N) =
        (delta / 8) * singularSeries N / Real.log (N : ℝ) := by
      unfold rootLevel
      rw [Real.log_rpow hNposR]
      field_simp [hnu.ne', hlog.ne']
    rw [hcancel] at hbetaA hbetaH
    have hpre : commonPresieve epsilon N = (N : ℝ) ^ alpha := by
      unfold commonPresieve rootLevel alpha
      rw [Real.rpow_mul hNposR.le]
    have hcover : (N : ℝ) ^ alpha ≤ (commonCap N : ℝ) := by
      rw [← hpre]
      exact hwH.trans hhCap
    have hroundAN := hroundA N hNa' hEven (commonCap N) hcover tau ht htA
    have hroundHN := hroundH N hNh' hEven (commonCap N) hcover tau ht htH
    rw [← hpre] at hroundAN hroundHN
    change actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
      roundingLoss ra N (commonCap N) (commonPresieve epsilon N) (cutoffA N) tau ≤
        (delta / 8) * singularSeries N / Real.log (N : ℝ) at hroundAN
    change actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
      roundingLoss rh N (commonCap N) (commonPresieve epsilon N) (cutoffH N) tau ≤
        (delta / 8) * singularSeries N / Real.log (N : ℝ) at hroundHN
    have heighth : (delta / 8) * singularSeries N / Real.log (N : ℝ) =
        (delta * singularSeries N / Real.log (N : ℝ)) / 8 := by ring
    rw [heighth] at hbetaA hbetaH hroundAN hroundHN
    have hEachA : rawFullStart N (cutoffA N) ra -
        delta * singularSeries N / Real.log (N : ℝ) / 4 ≤
          physicalDensitySum carrierA physicalA := by
      linarith only [hbetaA, hroundAN]
    have hEachH : rawFullStart N (cutoffH N) rh -
        delta * singularSeries N / Real.log (N : ℝ) / 4 ≤
          physicalDensitySum carrierH physicalH := by
      linarith only [hbetaH, hroundHN]
    exact ⟨hEachA, hEachH, by linarith only [hEachA, hEachH]⟩
  · intro q hq
    exact common_rounded_physical_modulus_lt_theta Sa Ta rho hN2 epsilon (417 / 5000)
      tau he heSmall ht htP hmA hbase hq
  · intro q hq
    exact sourceBank_restored_physical_modulus_lt_theta_of_table Sh Th rho
      hrho hrhoMax hN2 epsilon tau he heSmall ht htP hq
  · intro q hq
    exact f075_compiled_nonzero_arithmetic ra N (commonCap N)
      (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N) hq
  · intro q hq
    exact f075_compiled_nonzero_arithmetic rh N (commonCap N)
      (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N) hq

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_originalLowerSource_common_physical_density_each

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_rough_universe_coprime
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_compiled_carrier_arithmetic
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.f075_compiled_nonzero_arithmetic
