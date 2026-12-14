import ImbalancedChen.P5OriginalSourceBankPhysicalDensity
import ImbalancedChen.P5OriginalSourceBankRestoredCount

/-!
F075 joint direct density candidate (2026-12-14).
The first compact start and the restored second start use the same beta
parameter, cap, rho and fine mesh. Both density bounds are proved
directly, not inferred from the grouped prime count. No PP estimate
is an input. The second table is literal; no new selector is introduced.

SOURCE CANDIDATE ONLY until strict compilation, independent kernel
replay and dependency audit have been recorded.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter Topology
open scoped Classical BigOperators List
open P2LowerCapPlanIntegerRetention P2LowerFiniteCellRounding
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerSelectedCapConstructor (BranchTable)
open P2OriginalLowerWholeBoxBranchSelect
open P5OriginalStartsCommonBetaCount

/-- The exact finite-cell compiler output, for the given policy and
parameters. The density uses the same carrier and rho as the minorant. -/
def f075PhysicalStartContract (N : ℕ) (epsilon z tau delta : ℝ)
    (policy : List ℕ → Bool) : Prop :=
  let carrier := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
    (commonPresieve epsilon N) z
  let physicalRho := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
    (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N)
  (∀ n : ℤ, physicalDivisorSum carrier physicalRho n.natAbs ≤
    actualSmallRoughIndicator N z n) ∧
  (∀ q : ℕ, |physicalRho q| ≤ 1) ∧
  (rawFullStart N z policy - delta * singularSeries N / Real.log (N : ℝ) ≤
    physicalDensitySum carrier physicalRho) ∧
  (∀ q : ℕ, physicalRho q ≠ 0 → (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ))

/-- Simultaneous direct physical realization. Each start pays half its
density reserve for beta and half for rounding. The common epsilon is
selected before both tables, and the common mesh before the target. -/
theorem exists_f075_joint_physical_starts_of_table
    (delta epsilonMax : ℝ) (hd : 0 < delta) (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
      ∀ (Sa Sh : CompactStart) (ma mh : ℕ)
        (Ta : BranchTable ma) (Th : BranchTable mh),
        Sa.start = .first → Sh.start = .second →
        ∀ (rho tauMax : ℝ), 0 ≤ rho → rho ≤ 1 / 2500 → 0 < tauMax →
        ∃ tau : ℝ, 0 < tau ∧ tau ≤ tauMax ∧
          tau ≤ ordinaryNu * epsilon ^ 2 / 10000 ∧
          ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
          let ra := retainEven (compactPlan Sa Ta rho) (Sa.epsilon : ℝ)
            (startCutoff Sa.start : ℝ) (baselineCap rho) N
          let rh := sourceBankRestoredPolicyFromTable Sh Th rho N
          f075PhysicalStartContract N epsilon (cutoffA N) tau delta ra ∧
          f075PhysicalStartContract N epsilon (cutoffH N) tau delta rh := by
  have hnu : 0 < ordinaryNu := by norm_num [ordinaryNu]
  let r : ℝ := (19 / 125) / ordinaryNu
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨epsilon, he, he8, heMax, _her, D0, _hD0, hdensity⟩ :=
    exists_actual_compiled_raw_density_reserve_paid_beta
      r ((delta / 2) * ordinaryNu) (min (1 / 10000) epsilonMax)
      hr (by positivity) (lt_min (by norm_num) hepsilonMax)
  have heSmall := heMax.trans_le (min_le_left _ _)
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
  intro Sa Sh ma mh Ta Th _hSa _hSh rho tauMax hrho hrhoMax htMax
  have hbase : baselineCap rho ≤ topCap := by
    norm_num [baselineCap, topCap]
    linarith
  have hmA : 2 * (417 / 5000 : ℝ) < baselineCap rho := by
    norm_num [baselineCap]
    linarith
  obtain ⟨ta, hta, Na, hNa, hroundA⟩ :=
    exists_compact_roundingLoss_paid Sa Ta rho alpha (417 / 5000) (delta / 2)
      ha haA (half_pos hd) hmA hbase
  obtain ⟨th, hth, Nh, hNh, hroundH⟩ :=
    exists_sourceBank_restored_roundingLoss_paid_of_table Sh Th rho alpha (delta / 2)
      hrho hrhoMax ha haH (half_pos hd)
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
  have hNd' : Nd ≤ N := (le_max_left Nd (max Na Nh)).trans hN
  have hNa' : Na ≤ N := (le_max_left Na Nh).trans ((le_max_right Nd (max Na Nh)).trans hN)
  have hNh' : Nh ≤ N := (le_max_right Na Nh).trans ((le_max_right Nd (max Na Nh)).trans hN)
  have hN2 : 2 ≤ N := hNa.trans hNa'
  have hNpos : 0 < N := by omega
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNposR : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hlog := Real.log_pos hN1
  obtain ⟨hL, hwL, hwA, hwH, haCap, hhCap⟩ := original_common_gates he he8 hN2
  have hH : rootLevel N ^ r = cutoffH N := by
    unfold rootLevel cutoffH
    rw [← Real.rpow_mul hNposR.le]
    dsimp [r, ordinaryNu]
    norm_num
  have hAH : cutoffA N ≤ cutoffH N :=
    Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
  have hpre : commonPresieve epsilon N = (N : ℝ) ^ alpha := by
    unfold commonPresieve rootLevel alpha
    rw [Real.rpow_mul hNposR.le]
  have hcover : (N : ℝ) ^ alpha ≤ (commonCap N : ℝ) := by
    rw [← hpre]
    exact hwH.trans hhCap
  have hcancel : ((delta / 2) * ordinaryNu) * singularSeries N / Real.log (rootLevel N) =
      (delta / 2) * singularSeries N / Real.log (N : ℝ) := by
    unfold rootLevel
    rw [Real.log_rpow hNposR]
    field_simp [hnu.ne', hlog.ne']
  let ra := retainEven (compactPlan Sa Ta rho) (Sa.epsilon : ℝ)
    (startCutoff Sa.start : ℝ) (baselineCap rho) N
  let rh := sourceBankRestoredPolicyFromTable Sh Th rho N
  have hbetaA := hdensity (rootLevel N) (hNd N hNd') N (commonCap N)
    hNpos hEven ra (cutoffA N) tau hwA (hAH.trans hH.ge) (hwA.trans haCap)
  have hbetaH := hdensity (rootLevel N) (hNd N hNd') N (commonCap N)
    hNpos hEven rh (cutoffH N) tau hwH hH.ge (hwH.trans hhCap)
  have haPaid := hroundA N hNa' hEven (commonCap N) hcover tau ht htA
  have hhPaid := hroundH N hNh' hEven (commonCap N) hcover tau ht htH
  rw [← hpre] at haPaid hhPaid
  change actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
    roundingLoss ra N (commonCap N) (commonPresieve epsilon N) (cutoffA N) tau ≤ _ at haPaid
  change actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
    roundingLoss rh N (commonCap N) (commonPresieve epsilon N) (cutoffH N) tau ≤ _ at hhPaid
  change rawFullStart N (cutoffA N) ra -
    actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
      roundingLoss ra N (commonCap N) (commonPresieve epsilon N) (cutoffA N) tau -
    ((delta / 2) * ordinaryNu) * singularSeries N / Real.log (rootLevel N) ≤
    physicalDensitySum (P2LowerFiniteCellBetaCompiler.support N (commonCap N)
      (commonPresieve epsilon N) (cutoffA N))
      (P2LowerFiniteCellBetaCompiler.rho ra N (commonCap N) (commonPresieve epsilon N)
        (cutoffA N) tau (commonBetaLevel epsilon N)) at hbetaA
  change rawFullStart N (cutoffH N) rh -
    actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
      roundingLoss rh N (commonCap N) (commonPresieve epsilon N) (cutoffH N) tau -
    ((delta / 2) * ordinaryNu) * singularSeries N / Real.log (rootLevel N) ≤
    physicalDensitySum (P2LowerFiniteCellBetaCompiler.support N (commonCap N)
      (commonPresieve epsilon N) (cutoffH N))
      (P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N) (commonPresieve epsilon N)
        (cutoffH N) tau (commonBetaLevel epsilon N)) at hbetaH
  rw [hcancel] at hbetaA hbetaH
  have hhalf : (delta / 2) * singularSeries N / Real.log (N : ℝ) =
      (delta * singularSeries N / Real.log (N : ℝ)) / 2 := by ring
  rw [hhalf] at hbetaA hbetaH haPaid hhPaid
  change f075PhysicalStartContract N epsilon (cutoffA N) tau delta ra ∧
    f075PhysicalStartContract N epsilon (cutoffH N) tau delta rh
  constructor
  · unfold f075PhysicalStartContract
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      exact P2LowerFiniteCellBetaCompiler.rho_minorant ra N (commonCap N)
        (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N)
        hL hwL hwA haCap n
    · intro q
      exact P2LowerFiniteCellBetaCompiler.rho_abs_le_one ra N (commonCap N)
        (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N) q
    · linarith only [hbetaA, haPaid]
    · intro q hq
      exact common_rounded_physical_modulus_lt_theta Sa Ta rho hN2
        epsilon (417 / 5000) tau he heSmall ht htP hmA hbase hq
  · unfold f075PhysicalStartContract
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      exact P2LowerFiniteCellBetaCompiler.rho_minorant rh N (commonCap N)
        (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)
        hL hwL hwH hhCap n
    · intro q
      exact P2LowerFiniteCellBetaCompiler.rho_abs_le_one rh N (commonCap N)
        (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N) q
    · linarith only [hbetaH, hhPaid]
    · intro q hq
      exact sourceBank_restored_physical_modulus_lt_theta_of_table Sh Th rho
        hrho hrhoMax hN2 epsilon tau he heSmall ht htP hq

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
