import ImbalancedChen.P5OriginalRestoreLevelCeiling
import ImbalancedChen.P5OriginalRestoredRetainedSupport
import ImbalancedChen.P5OriginalPolicyRoundedSupport

/-! F075: actual source-bank restored policy support. The policy here is
exactly the one used by `tendsto_sourceBank_restore`, with the same old
boxed selector and the same disjoint source masks and frozen levels.
This supplies physical modulus support, not the separate rounding loss
or the signed prime-progression estimate. -/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Set MeasureTheory Filter
open scoped Classical BigOperators Topology
open P2LowerCapPlanIntegerRetention P2LowerFiniteCellRounding
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerWholeBoxBranchSelect
open P2OriginalLowerSelectedCapConstructor (BranchTable)
open P5OriginalStartsCommonBetaCount

/-- The literal restored policy in the accepted source-bank density
limit. The old selector remains the existing boxed tent selector. -/
def sourceBankRestoredPolicyFromTable {m : ℕ} (S : CompactStart)
    (table : BranchTable m) (rho : ℝ) (N : ℕ) : List ℕ → Bool :=
  restoredStartRetain
    (retainEven (compactPlan S table rho)
      (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N)
    (restoreFamilyPick sourceBank
      (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ))))
    (restoreFamilyLevel sourceBank
      (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))
      (fun box (_ : List ℕ) => (N : ℝ) ^ (qCap box (winningCode box) : ℝ)))

/-- The original tent-only entry point is retained without a change of coefficient. -/
def sourceBankRestoredPolicy {m : ℕ} (S : CompactStart)
    (bank : CandidateBank m) (buffer : ℚ) (rho : ℝ) (N : ℕ) : List ℕ → Bool :=
  restoredStartRetain
    (retainEven (boxedPlan S (select S bank buffer) buffer rho)
      (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N)
    (restoreFamilyPick sourceBank
      (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ))))
    (restoreFamilyLevel sourceBank
      (fun box => slabPick N (m800Region box (qA0 box : ℝ) (qA1 box : ℝ)))
      (fun box (_ : List ℕ) => (N : ℝ) ^ (qCap box (winningCode box) : ℝ)))

/-- Every actual retained modulus of the source-bank restored policy
satisfies the original top cap, including odd terminal histories. -/
theorem sourceBank_restored_raw_modulus_le_topCap_of_table
    {m : ℕ} (S : CompactStart) (table : BranchTable m)
    (rho : ℝ) (hr : 0 ≤ rho) (hrMax : rho ≤ 1 / 2500)
    {N : ℕ} (hN : 1 < (N : ℝ)) (cap : ℕ) (z0 : ℝ) {d : ℕ}
    (hd : d ∈ rawSupport (sourceBankRestoredPolicyFromTable S table rho N)
      N cap z0 (cutoffH N)) :
    (d : ℝ) ≤ (N : ℝ) ^ topCap := by
  have hmargin : 2 * (19 / 125 : ℝ) < baselineCap rho := by
    norm_num [baselineCap]
    linarith
  have hbase : baselineCap rho ≤ topCap := by
    norm_num [baselineCap, topCap]
    linarith
  unfold sourceBankRestoredPolicyFromTable at hd
  rcases restored_raw_modulus_cases _ _ _ N cap z0 (cutoffH N) hd with hold | hrest
  · exact compact_raw_modulus_le_topCap S table
      rho hN cap z0 (19 / 125) hmargin hbase hold
  · exact hrest.le.trans (sourceBank_restoreFamilyLevel_le_topCap N hN.le _)

/-- The actual rounded, small-beta-attached coefficient of the restored
source-bank policy has the required strict physical level. No raw-support
bound or replacement coefficient is left as a hypothesis. -/
theorem sourceBank_restored_physical_modulus_lt_theta_of_table
    {m : ℕ} (S : CompactStart) (table : BranchTable m)
    (rho : ℝ) (hr : 0 ≤ rho) (hrMax : rho ≤ 1 / 2500)
    {N : ℕ} (hN : 2 ≤ N) (epsilon tau : ℝ)
    (he : 0 < epsilon) (heMax : epsilon < 1 / 10000)
    (htau : 0 < tau) (htauMax : tau ≤ ordinaryNu * epsilon ^ 2 / 10000)
    {q : ℕ}
    (hq : P2LowerFiniteCellBetaCompiler.rho (sourceBankRestoredPolicyFromTable S table rho N)
      N (commonCap N) (commonPresieve epsilon N) (cutoffH N) tau
      (commonBetaLevel epsilon N) q ≠ 0) :
    (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ) := by
  have hNr : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  exact common_rounded_physical_modulus_lt_theta_of_raw_bound
    (sourceBankRestoredPolicyFromTable S table rho N) hN epsilon (cutoffH N) tau
    he heMax htau htauMax
    (fun d hd => sourceBank_restored_raw_modulus_le_topCap_of_table S table rho
      hr hrMax hNr (commonCap N) (commonPresieve epsilon N) hd) hq

theorem sourceBank_restored_raw_modulus_le_topCap
    {m : ℕ} (S : CompactStart) (bank : CandidateBank m) (buffer : ℚ)
    (rho : ℝ) (hr : 0 ≤ rho) (hrMax : rho ≤ 1 / 2500)
    {N : ℕ} (hN : 1 < (N : ℝ)) (cap : ℕ) (z0 : ℝ) {d : ℕ}
    (hd : d ∈ rawSupport (sourceBankRestoredPolicy S bank buffer rho N)
      N cap z0 (cutoffH N)) :
    (d : ℝ) ≤ (N : ℝ) ^ topCap := by
  exact sourceBank_restored_raw_modulus_le_topCap_of_table S (boxedTable S (select S bank buffer) buffer) rho hr hrMax hN cap z0 hd

theorem sourceBank_restored_physical_modulus_lt_theta
    {m : ℕ} (S : CompactStart) (bank : CandidateBank m) (buffer : ℚ)
    (rho : ℝ) (hr : 0 ≤ rho) (hrMax : rho ≤ 1 / 2500)
    {N : ℕ} (hN : 2 ≤ N) (epsilon tau : ℝ)
    (he : 0 < epsilon) (heMax : epsilon < 1 / 10000)
    (htau : 0 < tau) (htauMax : tau ≤ ordinaryNu * epsilon ^ 2 / 10000)
    {q : ℕ}
    (hq : P2LowerFiniteCellBetaCompiler.rho (sourceBankRestoredPolicy S bank buffer rho N)
      N (commonCap N) (commonPresieve epsilon N) (cutoffH N) tau
      (commonBetaLevel epsilon N) q ≠ 0) :
    (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ) := by
  exact sourceBank_restored_physical_modulus_lt_theta_of_table S (boxedTable S (select S bank buffer) buffer) rho hr hrMax hN epsilon tau he heMax htau htauMax hq

/-- One common source buffer supplies both the already established actual
restoration density limit and the physical support bound for that exact
restored policy. The limit is the same source-bank integral as F073. -/
theorem exists_sourceBank_restore_limit_and_physical_level
    {m : ℕ} (S : CompactStart) (bank : CandidateBank m)
    (buffer : ℚ) (hb : 0 < buffer)
    (hS : S.start = .second) (he : (S.epsilon : ℝ) ≤ 1 / 25) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1 / 2500 ∧
      (let P := boxedPlan S (select S bank buffer) buffer rho
       let old := fun N => retainEven P (S.epsilon : ℝ)
         (startCutoff S.start : ℝ) (baselineCap rho) N
       Tendsto (fun N : ℕ =>
         (rawFullStart N (cutoffH N) (sourceBankRestoredPolicy S bank buffer rho N) -
           rawFullStart N (cutoffH N) (old N)) * Real.log (N : ℝ) / singularSeries N)
         (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N})
         (𝓝 (∑ box ∈ sourceBank,
           ∫ t in m800Region box (qA0 box : ℝ) (qA1 box : ℝ),
             4 * (Real.log (((qCap box (winningCode box) : ℝ) - ∑ i, t i) / t 3 - 1) /
               (((qCap box (winningCode box) : ℝ) - ∑ i, t i) / t 3)) /
               (t 0 * t 1 * t 2 * t 3 ^ 2)))) ∧
      (∀ (N : ℕ), 2 ≤ N → ∀ epsilon tau : ℝ,
        0 < epsilon → epsilon < 1 / 10000 →
        0 < tau → tau ≤ ordinaryNu * epsilon ^ 2 / 10000 →
        ∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho
          (sourceBankRestoredPolicy S bank buffer rho N)
          N (commonCap N) (commonPresieve epsilon N) (cutoffH N) tau
          (commonBetaLevel epsilon N) q ≠ 0 →
          (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) := by
  obtain ⟨rho, hr, hrMax, hlimit⟩ := tendsto_sourceBank_restore S bank buffer hb hS he
  refine ⟨rho, hr, hrMax, ?_, ?_⟩
  · exact hlimit
  · intro N hN epsilon tau heps hepsMax htau htauMax q hq
    exact sourceBank_restored_physical_modulus_lt_theta S bank buffer rho hr.le
      hrMax hN epsilon tau heps hepsMax htau htauMax hq

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
