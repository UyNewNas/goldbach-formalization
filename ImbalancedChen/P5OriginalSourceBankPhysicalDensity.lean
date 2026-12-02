import ImbalancedChen.P5OriginalSourceBankRoundingLoss

/-!
F075: the literal source-bank restored policy supplies one physical
coefficient with both its pointwise minorant and its full raw-density
reserve. The beta and rounding payments are each half of the requested
reserve. This argument uses the direct density supplier, independently
of the grouped prime-count inequality.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter Topology
open scoped Classical BigOperators
open P2LowerFiniteCellRounding P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerWholeBoxBranchSelect
open P2OriginalLowerSelectedCapConstructor (BranchTable)
open P5OriginalStartsCommonBetaCount

/-- One fixed positive beta parameter and then one fixed fine mesh give
the pointwise minorant, unit coefficient bound, full-policy density
reserve and strict physical support for the same actual restored rho.
The mesh is chosen after the coarse policy and before the target. -/
theorem exists_sourceBank_restored_physical_density_minorant_of_table
    (delta epsilonMax : ℝ) (hd : 0 < delta) (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
      ∀ (m : ℕ) (S : CompactStart) (table : BranchTable m) (rho tauMax : ℝ),
        0 ≤ rho → rho ≤ 1 / 2500 → 0 < tauMax →
        ∃ tau : ℝ, 0 < tau ∧ tau ≤ tauMax ∧
          tau ≤ ordinaryNu * epsilon ^ 2 / 10000 ∧
        ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
        let policy := sourceBankRestoredPolicyFromTable S table rho N
        let carrier := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
          (commonPresieve epsilon N) (cutoffH N)
        let physicalRho := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
          (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)
        (∀ n : ℤ, physicalDivisorSum carrier physicalRho n.natAbs ≤
          actualSmallRoughIndicator N (cutoffH N) n) ∧
        (∀ q : ℕ, |physicalRho q| ≤ 1) ∧
        (rawFullStart N (cutoffH N) policy -
          delta * singularSeries N / Real.log (N : ℝ) ≤
            physicalDensitySum carrier physicalRho) ∧
        (∀ q : ℕ, physicalRho q ≠ 0 →
          (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) := by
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
  have haH : alpha < 19 / 125 := by
    dsimp [alpha]
    norm_num [ordinaryNu]
    linarith only [hsq]
  have hpower : Tendsto rootLevel atTop atTop :=
    (tendsto_rpow_atTop hnu).comp tendsto_natCast_atTop_atTop
  obtain ⟨Nd, hNd⟩ := eventually_atTop.mp
    (hpower.eventually (eventually_ge_atTop D0))
  refine ⟨epsilon, he, heSmall, heMax.trans_le (min_le_right _ _), ?_⟩
  intro m S table rho tauMax hrho hrhoMax htMax
  obtain ⟨tau0, htau0, Nr, hNr, hround⟩ :=
    exists_sourceBank_restored_roundingLoss_paid_of_table S table rho alpha (delta / 2)
      hrho hrhoMax ha haH (by positivity)
  let tau := min tau0 (min tauMax (alpha / 10000))
  have ht : 0 < tau := lt_min htau0 (lt_min htMax (by positivity))
  have ht0 : tau ≤ tau0 := min_le_left _ _
  have htM : tau ≤ tauMax := (min_le_right _ _).trans (min_le_left _ _)
  have htP : tau ≤ ordinaryNu * epsilon ^ 2 / 10000 :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨tau, ht, htM, htP, max Nd Nr, hNr.trans (le_max_right _ _), ?_⟩
  intro N hN hEven
  have hNd' : Nd ≤ N := (le_max_left _ _).trans hN
  have hNr' : Nr ≤ N := (le_max_right _ _).trans hN
  have hN2 : 2 ≤ N := hNr.trans hNr'
  have hNpos : 0 < N := by omega
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNposR : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hlog := Real.log_pos hN1
  obtain ⟨hL, hwL, _hwA, hwH, _haCap, hhCap⟩ := original_common_gates he he8 hN2
  let policy := sourceBankRestoredPolicyFromTable S table rho N
  let carrier := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
    (commonPresieve epsilon N) (cutoffH N)
  let physicalRho := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
    (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact P2LowerFiniteCellBetaCompiler.rho_minorant policy N (commonCap N)
      (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)
      hL hwL hwH hhCap n
  · intro q
    exact P2LowerFiniteCellBetaCompiler.rho_abs_le_one policy N (commonCap N)
      (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N) q
  · have hH : rootLevel N ^ r = cutoffH N := by
      unfold rootLevel cutoffH
      rw [← Real.rpow_mul hNposR.le]
      dsimp [r, ordinaryNu]
      norm_num
    have hbeta := hdensity (rootLevel N) (hNd N hNd') N (commonCap N)
      hNpos hEven policy (cutoffH N) tau hwH hH.ge (hwH.trans hhCap)
    change rawFullStart N (cutoffH N) policy -
      actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
        roundingLoss policy N (commonCap N) (commonPresieve epsilon N) (cutoffH N) tau -
      ((delta / 2) * ordinaryNu) * singularSeries N / Real.log (rootLevel N) ≤
        physicalDensitySum carrier physicalRho at hbeta
    have hcancel : ((delta / 2) * ordinaryNu) * singularSeries N / Real.log (rootLevel N) =
        (delta / 2) * singularSeries N / Real.log (N : ℝ) := by
      unfold rootLevel
      rw [Real.log_rpow hNposR]
      field_simp [hnu.ne', hlog.ne']
    rw [hcancel] at hbeta
    have hpre : commonPresieve epsilon N = (N : ℝ) ^ alpha := by
      unfold commonPresieve rootLevel alpha
      rw [Real.rpow_mul hNposR.le]
    have hcover : (N : ℝ) ^ alpha ≤ (commonCap N : ℝ) := by
      rw [← hpre]
      exact hwH.trans hhCap
    have hroundN := hround N hNr' hEven (commonCap N) hcover tau ht ht0
    rw [← hpre] at hroundN
    change actualSmallEulerProduct N (commonCap N) (commonPresieve epsilon N) *
      roundingLoss policy N (commonCap N) (commonPresieve epsilon N) (cutoffH N) tau ≤
        (delta / 2) * singularSeries N / Real.log (N : ℝ) at hroundN
    change rawFullStart N (cutoffH N) policy -
      delta * singularSeries N / Real.log (N : ℝ) ≤ physicalDensitySum carrier physicalRho
    have hhalf : (delta / 2) * singularSeries N / Real.log (N : ℝ) =
        (delta * singularSeries N / Real.log (N : ℝ)) / 2 := by ring
    rw [hhalf] at hbeta hroundN
    linarith only [hbeta, hroundN]
  · intro q hq
    exact sourceBank_restored_physical_modulus_lt_theta_of_table S table rho
      hrho hrhoMax hN2 epsilon tau he heSmall ht htP hq


/-- Compatibility with the existing boxed tent selection. -/
theorem exists_sourceBank_restored_physical_density_minorant
    (delta epsilonMax : ℝ) (hd : 0 < delta) (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
      ∀ (m : ℕ) (S : CompactStart) (bank : CandidateBank m)
        (buffer : ℚ) (rho tauMax : ℝ),
        0 ≤ rho → rho ≤ 1 / 2500 → 0 < tauMax →
        ∃ tau : ℝ, 0 < tau ∧ tau ≤ tauMax ∧
          tau ≤ ordinaryNu * epsilon ^ 2 / 10000 ∧
        ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
        let policy := sourceBankRestoredPolicy S bank buffer rho N
        let carrier := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
          (commonPresieve epsilon N) (cutoffH N)
        let physicalRho := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
          (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)
        (∀ n : ℤ, physicalDivisorSum carrier physicalRho n.natAbs ≤
          actualSmallRoughIndicator N (cutoffH N) n) ∧
        (∀ q : ℕ, |physicalRho q| ≤ 1) ∧
        (rawFullStart N (cutoffH N) policy -
          delta * singularSeries N / Real.log (N : ℝ) ≤
            physicalDensitySum carrier physicalRho) ∧
        (∀ q : ℕ, physicalRho q ≠ 0 →
          (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) := by
  obtain ⟨epsilon, he, heSmall, heMax, h⟩ :=
    exists_sourceBank_restored_physical_density_minorant_of_table delta epsilonMax hd hepsilonMax
  refine ⟨epsilon, he, heSmall, heMax, ?_⟩
  intro m S bank buffer rho tauMax hrho hrhoMax htauMax
  exact h m S (boxedTable S (select S bank buffer) buffer) rho tauMax hrho hrhoMax htauMax

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
