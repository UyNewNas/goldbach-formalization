import ImbalancedChen.P5OriginalLowerSourceFullBaseline

open Filter Topology MeasureTheory Set
open scoped Classical BigOperators Topology
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
open P2OriginalLowerCompactStartCapConstructor
open P2LowerCapPlanIntegerRetention
open P5OriginalStartsCommonBetaCount
open MathlibNt.SieveTheory

example (S : CompactStart) :
    0 ≤ lowerGainFullThreeIntegral S := by
  exact lowerGainFullThreeIntegral_nonneg S

example (S : CompactStart) :
    0 ≤ lowerGainFullFourIntegral S := by
  exact lowerGainFullFourIntegral_nonneg S

example (S : CompactStart) :
    0 ≤ lowerGainFullFiveIntegral S := by
  exact lowerGainFullFiveIntegral_nonneg S

example
    (Sa Sh : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ)
    (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (hepos : 0 < e)
    (hmeshH : logPrimeMeshStep (Sh.epsilon : ℝ) (startCutoff Sh.start : ℝ) m <
      (e : ℝ) / 10)
    (heH : (Sh.epsilon : ℝ) ≤ 1 / 25)
    (hr : 0 < rho) (hrMax : rho ≤ 1 / 2500)
    (hhist : ∀ box ∈ sourceBank,
      m800Hi box 0 + 3 * m800Hi box 1 ≤ baselineCap rho) :
    let Ta := originalLowerSourceTable Sa m e rho
    let Th := originalLowerSourceTable Sh m e rho
    let ra := fun N => retainEven (compactPlan Sa Ta rho)
      (Sa.epsilon : ℝ) (startCutoff Sa.start : ℝ) (baselineCap rho) N
    let rh := fun N => sourceBankRestoredPolicyFromTable Sh Th rho N
    Tendsto (fun N : ℕ =>
      (3 * rawFullStart N (cutoffA N) (ra N) + rawFullStart N (cutoffH N) (rh N)) *
        Real.log (N : ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
      (𝓝 (lowerGainOrdinaryGrouped rho +
        (3 * (lowerGainThreeIntegral Sa m e rho + lowerGainFourIntegral Sa m e rho +
            lowerGainFiveIntegral Sa m e rho) +
          (lowerGainThreeIntegral Sh m e rho + lowerGainFourIntegral Sh m e rho +
            lowerGainFiveIntegral Sh m e rho)) +
        (∑ box ∈ sourceBank,
          ∫ t in m800Region box (qA0 box : ℝ) (qA1 box : ℝ),
            restoreKernel (restoreCap box) t))) := by
  exact tendsto_originalLowerSource_grouped_raw_normalized Sa Sh m e rho hSa hSh hepos hmeshH heH hr hrMax hhist

example :
    ContinuousAt lowerGainOrdinaryGrouped 0 := by
  exact continuousAt_lowerGainOrdinaryGrouped_zero

example :
    lowerGainOrdinaryGrouped 0 =
      3 * ((4 / (417 / 5000 : ℝ)) *
        thirdTailLowerFactor ((249 / 448 : ℝ) / (417 / 5000 : ℝ))) +
      (4 / (19 / 125 : ℝ)) *
        thirdTailLowerFactor ((249 / 448 : ℝ) / (19 / 125 : ℝ)) := by
  exact lowerGainOrdinaryGrouped_zero

example
    (Sa Sh : CompactStart) (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (delta : ℝ) (hd : 0 < delta) :
    ∃ (Ta Th : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ),
      Ta.start = .first ∧ Th.start = .second ∧ Ta.epsilon = Th.epsilon ∧
      (Ta.epsilon : ℝ) ≤ 1 / 100 ∧ (Th.epsilon : ℝ) ≤ 1 / 100 ∧
      0 < e ∧ 0 < rho ∧ rho ≤ 1 / 2500 ∧
      logPrimeMeshStep (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) m < (e : ℝ) / 10 ∧
      logPrimeMeshStep (Th.epsilon : ℝ) (startCutoff Th.start : ℝ) m < (e : ℝ) / 10 ∧
      (∀ box ∈ sourceBank,
        m800Hi box 0 + 3 * m800Hi box 1 ≤ baselineCap rho) ∧
      ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
        let ra := retainEven (compactPlan Ta (originalLowerSourceTable Ta m e rho) rho)
          (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) (baselineCap rho) N
        let rh := sourceBankRestoredPolicyFromTable Th
          (originalLowerSourceTable Th m e rho) rho N
        (lowerGainFullRestoredBaseline Sa Sh - delta) *
          singularSeries N / Real.log (N : ℝ) ≤
            3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh := by
  exact exists_originalLowerSource_full_baseline_raw Sa Sh hSa hSh delta hd

example (Sa Sh : CompactStart) :
    lowerGainOrdinaryGrouped 0 + lowerGainFullThreeIntegral Sh +
      (5900940623085383187303 : ℝ) / 2 ^ 80 ≤
        lowerGainFullRestoredBaseline Sa Sh := by
  exact ordinary_third_restore_le_full_baseline Sa Sh

example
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
        (3 * rawFullStart N (cutoffA N) ra + rawFullStart N (cutoffH N) rh -
          delta * singularSeries N / Real.log (N : ℝ) ≤
            3 * physicalDensitySum carrierA physicalA +
              physicalDensitySum carrierH physicalH) ∧
        (∀ q : ℕ, physicalA q ≠ 0 →
          (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) ∧
        (∀ q : ℕ, physicalH q ≠ 0 →
          (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) := by
  exact exists_originalLowerSource_common_physical_density delta epsilonMax hd hepsilonMax

example
    (Sa Sh : CompactStart) (hSa : Sa.start = .first) (hSh : Sh.start = .second)
    (delta epsilonMax : ℝ) (hd : 0 < delta) (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
      ∃ (Ta Th : CompactStart) (m : ℕ) (e : ℚ) (rho : ℝ),
        Ta.start = .first ∧ Th.start = .second ∧ Ta.epsilon = Th.epsilon ∧
        (Ta.epsilon : ℝ) ≤ 1 / 100 ∧ (Th.epsilon : ℝ) ≤ 1 / 100 ∧
        0 < e ∧ 0 < rho ∧ rho ≤ 1 / 2500 ∧
        logPrimeMeshStep (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) m < (e : ℝ) / 10 ∧
        logPrimeMeshStep (Th.epsilon : ℝ) (startCutoff Th.start : ℝ) m < (e : ℝ) / 10 ∧
        (∀ box ∈ sourceBank,
          m800Hi box 0 + 3 * m800Hi box 1 ≤ baselineCap rho) ∧
        ∀ tauMax : ℝ, 0 < tauMax →
          ∃ tau : ℝ, 0 < tau ∧ tau ≤ tauMax ∧
            tau ≤ ordinaryNu * epsilon ^ 2 / 10000 ∧
          ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
          let ra := retainEven (compactPlan Ta (originalLowerSourceTable Ta m e rho) rho)
            (Ta.epsilon : ℝ) (startCutoff Ta.start : ℝ) (baselineCap rho) N
          let rh := sourceBankRestoredPolicyFromTable Th
            (originalLowerSourceTable Th m e rho) rho N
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
          ((lowerGainFullRestoredBaseline Sa Sh - delta) *
            singularSeries N / Real.log (N : ℝ) ≤
              3 * physicalDensitySum carrierA physicalA +
                physicalDensitySum carrierH physicalH) ∧
          ((lowerGainOrdinaryGrouped 0 + lowerGainFullThreeIntegral Sh +
              (5900940623085383187303 : ℝ) / 2 ^ 80 - delta) *
            singularSeries N / Real.log (N : ℝ) ≤
              3 * physicalDensitySum carrierA physicalA +
                physicalDensitySum carrierH physicalH) ∧
          (∀ q : ℕ, physicalA q ≠ 0 →
            (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) ∧
          (∀ q : ℕ, physicalH q ≠ 0 →
            (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) := by
  exact exists_originalLowerSource_full_baseline_physical Sa Sh hSa hSh delta epsilonMax hd hepsilonMax

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.lowerGainFullThreeIntegral_nonneg
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.lowerGainFullFourIntegral_nonneg
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.lowerGainFullFiveIntegral_nonneg
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_originalLowerSource_grouped_raw_normalized
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.continuousAt_lowerGainOrdinaryGrouped_zero
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.lowerGainOrdinaryGrouped_zero
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_originalLowerSource_full_baseline_raw
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.ordinary_third_restore_le_full_baseline
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_originalLowerSource_common_physical_density
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_originalLowerSource_full_baseline_physical

/- The following traversal distinguishes type and proof edges. It traverses
project and imported Goldbach-source declarations, including private lemmas.
Mathlib leaves remain governed by Lean's import trust and the transitive
axiom checks above. The saved graph is evidence, not a new mathematical input. -/
set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← Lean.getEnv
  let roots := #[``ImbalancedChen.P5OriginalRestoreThirdEnvelope.lowerGainFullThreeIntegral_nonneg,
    ``ImbalancedChen.P5OriginalRestoreThirdEnvelope.lowerGainFullFourIntegral_nonneg,
    ``ImbalancedChen.P5OriginalRestoreThirdEnvelope.lowerGainFullFiveIntegral_nonneg,
    ``ImbalancedChen.P5OriginalRestoreThirdEnvelope.tendsto_originalLowerSource_grouped_raw_normalized,
    ``ImbalancedChen.P5OriginalRestoreThirdEnvelope.continuousAt_lowerGainOrdinaryGrouped_zero,
    ``ImbalancedChen.P5OriginalRestoreThirdEnvelope.lowerGainOrdinaryGrouped_zero,
    ``ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_originalLowerSource_full_baseline_raw,
    ``ImbalancedChen.P5OriginalRestoreThirdEnvelope.ordinary_third_restore_le_full_baseline,
    ``ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_originalLowerSource_common_physical_density,
    ``ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_originalLowerSource_full_baseline_physical]
  let projectName := fun n : Lean.Name =>
    let s := n.toString
    s.startsWith "ImbalancedChen." || s.startsWith "_private.ImbalancedChen." ||
      s.startsWith "MathlibNt." || s.startsWith "_private.MathlibNt."
  let jnames := fun a : Array Lean.Name => Lean.Json.arr (a.map (fun n => Lean.Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Lean.Name := {}
  let mut rows : Array Lean.Json := #[]
  let mut modules : Std.HashSet Lean.Name := {}
  let mut i := 0
  while i < pending.size do
    let n := pending[i]!
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing audited declaration: {n}"
    let ty := ci.type.getUsedConstants
    let pr := match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants
      | none => #[]
    let md := match env.getModuleIdxFor? n with
      | some k => env.header.moduleNames[k]!
      | none => `_audit_local
    modules := modules.insert md
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.Json.str n.toString), ("module", Lean.Json.str md.toString),
      ("type_constants", jnames ty), ("proof_constants", jnames pr)])
    if roots.contains n then
      Lean.logInfo m!"TYPE {n}: {ci.type}"
      Lean.logInfo m!"TYPE_CONSTANTS {n}: {ty}"
      Lean.logInfo m!"PROOF_CONSTANTS {n}: {pr}"
    for d in ty ++ pr do
      if projectName d && !seen.contains d then pending := pending.push d
  let result := Lean.Json.mkObj [
    ("roots", jnames roots), ("modules", jnames modules.toArray),
    ("project_declarations", Lean.Json.arr rows)]
  IO.FS.writeFile "s1-declaration-dag.json" result.pretty
  Lean.logInfo m!"AUDITED_PROJECT_DECLARATIONS {rows.size}; MODULES {modules.size}"
