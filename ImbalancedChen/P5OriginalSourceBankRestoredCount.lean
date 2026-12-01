import ImbalancedChen.P5OriginalSourceBankRoundingLoss

/-!
F075: actual grouped count with the source-bank restored second start.

The common beta payment is taken from the arbitrary-policy counting
entrance. Rounding is paid for the compact first start and for the actual
source-bank restored second start. The two literal signed sharp errors
remain in the resulting inequality, with their policies and coefficients
unchanged. Both of those same physical coefficients have the strict level
bound. No prime-progression smallness assertion is used here.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical BigOperators List
open P2LowerCapPlanIntegerRetention P2LowerFiniteCellRounding
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerSelectedCapConstructor (BranchTable)
open P2OriginalLowerWholeBoxBranchSelect
open P5OriginalStartsCommonBetaCount

/-- The actual original grouped count with the restored source-bank
policy at the second start. One common beta parameter is chosen before
the coarse policies; a fixed fine mesh is then chosen before the target.
The beta and rounding payments total eight density reserves. The exact
signed sharp errors remain, and both corresponding rounded physical
coefficients have strict level `299/500`. -/
theorem exists_sourceBank_restored_starts_count_and_level_paid_rounding
    (delta eta epsilonMax : ℝ) (hd : 0 < delta) (heta : 0 < eta)
    (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
      ∀ (Sa Sh : CompactStart) (ma mh : ℕ)
        (Ta : BranchTable ma) (bank : CandidateBank mh),
        Sa.start = .first → Sh.start = .second →
        ∀ (buffer : ℚ) (rho tauMax : ℝ),
          0 ≤ rho → rho ≤ 1 / 2500 → 0 < tauMax →
          ∃ tau : ℝ, 0 < tau ∧ tau ≤ tauMax ∧
            tau ≤ ordinaryNu * epsilon ^ 2 / 10000 ∧
          ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
          let ra := retainEven (compactPlan Sa Ta rho) (Sa.epsilon : ℝ)
            (startCutoff Sa.start : ℝ) (baselineCap rho) N
          let rh := sourceBankRestoredPolicy Sh bank buffer rho N
          (((chenPrimePrefix N).card : ℝ) *
            (3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh -
                8 * delta * singularSeries N / Real.log (N : ℝ)) +
            3 * sharpError epsilon N (cutoffA N) tau ra +
              sharpError epsilon N (cutoffH N) tau rh -
                eta * singularNormalization N ≤
                  3 * currentChenUpsilon1 N + currentChenUpsilon2 N) ∧
          (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho ra N (commonCap N)
            (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N) q ≠ 0 →
              (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) ∧
          (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N)
            (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N) q ≠ 0 →
              (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) := by
  obtain ⟨epsilon, he, _he8, heMax, Nc, hNc, hcount⟩ :=
    exists_original_common_beta_grouped_count_paid_beta_below delta eta
      (min (1 / 10000) epsilonMax) hd heta (lt_min (by norm_num) hepsilonMax)
  have heSmall := heMax.trans_le (min_le_left _ _)
  refine ⟨epsilon, he, heSmall, heMax.trans_le (min_le_right _ _), ?_⟩
  intro Sa Sh ma mh Ta bank _hSa _hSh buffer rho tauMax hr hrMax htMax
  let alpha := ordinaryNu * epsilon ^ 2
  have ha : 0 < alpha := mul_pos (by norm_num [ordinaryNu]) (sq_pos_of_pos he)
  have hsq : epsilon ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := by nlinarith
  have haA : alpha < 417 / 5000 := by
    dsimp [alpha]
    norm_num [ordinaryNu]
    linarith only [hsq]
  have haH : alpha < 19 / 125 := by linarith only [haA]
  have hbase : baselineCap rho ≤ topCap := by
    norm_num [baselineCap, topCap]
    linarith
  have hmA : 2 * (417 / 5000 : ℝ) < baselineCap rho := by
    norm_num [baselineCap]
    linarith
  obtain ⟨ta, hta, Na, hNa, hroundA⟩ :=
    exists_compact_roundingLoss_paid Sa Ta rho alpha (417 / 5000) delta
      ha haA hd hmA hbase
  obtain ⟨th, hth, Nh, hNh, hroundH⟩ :=
    exists_sourceBank_restored_roundingLoss_paid Sh bank buffer rho alpha delta
      hr hrMax ha haH hd
  let tau := min (min ta th) (min tauMax (alpha / 10000))
  have ht : 0 < tau := lt_min (lt_min hta hth) (lt_min htMax (by positivity))
  have htA : tau ≤ ta := (min_le_left _ _).trans (min_le_left _ _)
  have htH : tau ≤ th := (min_le_left _ _).trans (min_le_right _ _)
  have htM : tau ≤ tauMax := (min_le_right _ _).trans (min_le_left _ _)
  have htP : tau ≤ ordinaryNu * epsilon ^ 2 / 10000 :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨tau, ht, htM, htP, max Nc (max Na Nh), hNc.trans (le_max_left _ _), ?_⟩
  intro N hN hEven
  have hNc' := (le_max_left Nc (max Na Nh)).trans hN
  have hNa' := (le_max_left Na Nh).trans ((le_max_right Nc (max Na Nh)).trans hN)
  have hNh' := (le_max_right Na Nh).trans ((le_max_right Nc (max Na Nh)).trans hN)
  have hN2 : 2 ≤ N := hNc.trans hNc'
  have hNr : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  let ra := retainEven (compactPlan Sa Ta rho) (Sa.epsilon : ℝ)
    (startCutoff Sa.start : ℝ) (baselineCap rho) N
  let rh := sourceBankRestoredPolicy Sh bank buffer rho N
  have hc := hcount N hNc' hEven ra rh tau
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hpre : commonPresieve epsilon N = (N : ℝ) ^ alpha := by
      unfold commonPresieve rootLevel alpha
      rw [Real.rpow_mul (by positivity : (0 : ℝ) ≤ N)]
    have hcover : (N : ℝ) ^ alpha ≤ (commonCap N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hNr.le haH.le).trans (Nat.le_ceil _)
    have haPaid := hroundA N hNa' hEven (commonCap N) hcover tau ht htA
    have hhPaid := hroundH N hNh' hEven (commonCap N) hcover tau ht htH
    rw [← hpre] at haPaid hhPaid
    change actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
      roundingLoss ra N (commonCap N) (commonPresieve epsilon N) (cutoffA N) tau ≤ _ at haPaid
    change actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
      roundingLoss rh N (commonCap N) (commonPresieve epsilon N) (cutoffH N) tau ≤ _ at hhPaid
    have hmain :
        3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh -
          8 * (delta * singularSeries N / Real.log (N : ℝ)) ≤
        3 * rawRoundedMain epsilon N (cutoffA N) tau ra +
          rawRoundedMain epsilon N (cutoffH N) tau rh -
            4 * (delta * singularSeries N / Real.log (N : ℝ)) := by
      unfold rawFullStart rawRoundedMain
      linarith only [haPaid, hhPaid]
    have hpi := mul_le_mul_of_nonneg_left hmain
      (Nat.cast_nonneg (chenPrimePrefix N).card : (0 : ℝ) ≤ (chenPrimePrefix N).card)
    change ((chenPrimePrefix N).card : ℝ) *
      (3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh -
        8 * delta * singularSeries N / Real.log (N : ℝ)) +
      3 * sharpError epsilon N (cutoffA N) tau ra +
        sharpError epsilon N (cutoffH N) tau rh - eta * singularNormalization N ≤ _
    rw [show 4 * delta * singularSeries N / Real.log (N : ℝ) =
      4 * (delta * singularSeries N / Real.log (N : ℝ)) by ring] at hc
    rw [show 8 * delta * singularSeries N / Real.log (N : ℝ) =
      8 * (delta * singularSeries N / Real.log (N : ℝ)) by ring]
    linarith only [hpi, hc]
  · intro q hq
    exact common_rounded_physical_modulus_lt_theta Sa Ta rho hN2
      epsilon (417 / 5000) tau he heSmall ht htP hmA hbase hq
  · intro q hq
    exact sourceBank_restored_physical_modulus_lt_theta Sh bank buffer rho hr hrMax
      hN2 epsilon tau he heSmall ht htP hq

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
