import ImbalancedChen.F073Auto.Final
import ImbalancedChen.P5OriginalSourceBankPhysicalDensity

/-!
The accepted full F073 certificate is consumed by the actual restored
source-bank policy. The old policy is the same boxed selector that occurs
in the restoration limit. One fixed positive rho works for every positive
asymptotic margin; the buffer and all fine-mesh choices precede the target.

The second result transfers this exact restoration gain to the same
physical coefficient that supplies the pointwise minorant, unit bound
and strict level. Its beta parameter is chosen before the coarse policy.
-/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Set MeasureTheory Filter
open scoped Classical BigOperators Topology
open P2LowerCapPlanIntegerRetention P2LowerFiniteCellRounding
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerWholeBoxBranchSelect
open P5OriginalStartsCommonBetaCount

/-- The fully certified restoration integral gives an eventual numerical
gain over the identical old boxed policy. The fixed rho is chosen before
the margin and before the varying even target. -/
theorem exists_sourceBank_restored_certified_raw_gain
    {m : ℕ} (S : CompactStart) (bank : CandidateBank m)
    (buffer : ℚ) (hb : 0 < buffer) (hS : S.start = .second)
    (he : (S.epsilon : ℝ) ≤ 1 / 25) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1 / 2500 ∧
      ∀ margin : ℝ, 0 < margin →
        ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
        let old := retainEven (boxedPlan S (select S bank buffer) buffer rho)
          (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
        rawFullStart N (cutoffH N) old +
          ((5900940623085383187303 : ℝ) / 2 ^ 80 - margin) *
            singularSeries N / Real.log (N : ℝ) ≤
          rawFullStart N (cutoffH N) (sourceBankRestoredPolicy S bank buffer rho N) := by
  obtain ⟨rho, hr, hrMax, hlimit⟩ := tendsto_sourceBank_restore S bank buffer hb hS he
  let old := fun N : ℕ =>
    retainEven (boxedPlan S (select S bank buffer) buffer rho)
      (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
  let integral : ℝ := ∑ box ∈ sourceBank,
    ∫ t in m800Region box (qA0 box) (qA1 box), restoreKernel (restoreCap box) t
  change Tendsto (fun N : ℕ =>
    (rawFullStart N (cutoffH N) (sourceBankRestoredPolicy S bank buffer rho N) -
      rawFullStart N (cutoffH N) (old N)) * Real.log (N : ℝ) / singularSeries N)
    (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}) (𝓝 integral) at hlimit
  have hcert : (5900940623085383187303 : ℝ) / 2 ^ 80 ≤ integral :=
    sourceRestoreIntegral_bound
  refine ⟨rho, hr, hrMax, ?_⟩
  intro margin hmargin
  have hnear : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (5900940623085383187303 : ℝ) / 2 ^ 80 - margin <
        (rawFullStart N (cutoffH N) (sourceBankRestoredPolicy S bank buffer rho N) -
          rawFullStart N (cutoffH N) (old N)) * Real.log (N : ℝ) / singularSeries N :=
    (tendsto_order.mp hlimit).1 _ ((sub_lt_self _ hmargin).trans_le hcert)
  rw [Filter.eventually_inf_principal] at hnear
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hnear
  refine ⟨max N1 2, le_max_right _ _, ?_⟩
  intro N hN hEven
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNpos : 0 < N := by omega
  have hNreal : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hNreal
  have hbound := (hN1 N ((le_max_left _ _).trans hN) ⟨hNpos, hEven⟩).le
  have hscaled := (le_div_iff₀ (singularSeries_pos N)).mp hbound
  have hraw := (div_le_iff₀ hlog).mpr hscaled
  change rawFullStart N (cutoffH N) (old N) +
    ((5900940623085383187303 : ℝ) / 2 ^ 80 - margin) *
      singularSeries N / Real.log (N : ℝ) ≤
    rawFullStart N (cutoffH N) (sourceBankRestoredPolicy S bank buffer rho N)
  linarith only [hraw]

/-- One common beta parameter, followed by the actual source-bank rho
and a fixed fine mesh, realizes the certified numerical gain in the
physical density. The two half-reserves pay for asymptotic convergence
and physical realization, respectively. All conclusions refer to the
same physical coefficient. -/
theorem exists_sourceBank_restored_certified_physical_density
    (delta epsilonMax : ℝ) (hd : 0 < delta) (hepsilonMax : 0 < epsilonMax) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1 / 10000 ∧ epsilon < epsilonMax ∧
      ∀ (m : ℕ) (S : CompactStart) (bank : CandidateBank m) (buffer : ℚ),
        0 < buffer → S.start = .second → (S.epsilon : ℝ) ≤ 1 / 25 →
        ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1 / 2500 ∧
        ∀ tauMax : ℝ, 0 < tauMax →
        ∃ tau : ℝ, 0 < tau ∧ tau ≤ tauMax ∧
          tau ≤ ordinaryNu * epsilon ^ 2 / 10000 ∧
        ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → Even N →
        let old := retainEven (boxedPlan S (select S bank buffer) buffer rho)
          (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
        let policy := sourceBankRestoredPolicy S bank buffer rho N
        let carrier := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
          (commonPresieve epsilon N) (cutoffH N)
        let physicalRho := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
          (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N)
        (∀ n : ℤ, physicalDivisorSum carrier physicalRho n.natAbs ≤
          actualSmallRoughIndicator N (cutoffH N) n) ∧
        (∀ q : ℕ, |physicalRho q| ≤ 1) ∧
        (rawFullStart N (cutoffH N) old +
          ((5900940623085383187303 : ℝ) / 2 ^ 80 - delta) *
            singularSeries N / Real.log (N : ℝ) ≤
              physicalDensitySum carrier physicalRho) ∧
        (∀ q : ℕ, physicalRho q ≠ 0 →
          (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) := by
  obtain ⟨epsilon, he, heSmall, heMax, hphysical⟩ :=
    exists_sourceBank_restored_physical_density_minorant (delta / 2) epsilonMax
      (half_pos hd) hepsilonMax
  refine ⟨epsilon, he, heSmall, heMax, ?_⟩
  intro m S bank buffer hb hS hepsilon
  obtain ⟨rho, hr, hrMax, hgain⟩ :=
    exists_sourceBank_restored_certified_raw_gain S bank buffer hb hS hepsilon
  obtain ⟨Ng, hNg, hgainN⟩ := hgain (delta / 2) (half_pos hd)
  refine ⟨rho, hr, hrMax, ?_⟩
  intro tauMax htauMax
  obtain ⟨tau, ht, htMax, htLevel, Np, _hNp, hphysicalN⟩ :=
    hphysical m S bank buffer rho tauMax hr.le hrMax htauMax
  refine ⟨tau, ht, htMax, htLevel, max Ng Np, hNg.trans (le_max_left _ _), ?_⟩
  intro N hN hEven
  have hNg' : Ng ≤ N := (le_max_left _ _).trans hN
  have hNp' : Np ≤ N := (le_max_right _ _).trans hN
  have hraw := hgainN N hNg' hEven
  obtain ⟨hminorant, hunit, hdensity, hlevel⟩ := hphysicalN N hNp' hEven
  dsimp only at hraw hdensity ⊢
  refine ⟨hminorant, hunit, ?_, hlevel⟩
  let old := retainEven (boxedPlan S (select S bank buffer) buffer rho)
    (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
  calc
    rawFullStart N (cutoffH N) old +
        ((5900940623085383187303 : ℝ) / 2 ^ 80 - delta) *
          singularSeries N / Real.log (N : ℝ) =
      (rawFullStart N (cutoffH N) old +
        ((5900940623085383187303 : ℝ) / 2 ^ 80 - delta / 2) *
          singularSeries N / Real.log (N : ℝ)) -
        (delta / 2) * singularSeries N / Real.log (N : ℝ) := by ring
    _ ≤ rawFullStart N (cutoffH N) (sourceBankRestoredPolicy S bank buffer rho N) -
        (delta / 2) * singularSeries N / Real.log (N : ℝ) := sub_le_sub_right hraw _
    _ ≤ _ := hdensity

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
