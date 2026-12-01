import ImbalancedChen.P5OriginalStartsSingletonMangoldtPayment

/-!
The original complete-modulus cutoff in the lower starts is paid before
the signed local factorization. Both comparisons use the same physical
beta coefficient and the same normalized singleton von Mangoldt weight.
-/

namespace ImbalancedChen.P5OriginalStartsSmoothTail

noncomputable section
open Filter
open scoped Classical BigOperators Topology
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open P2LowerCapPlanIntegerRetention
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerSelectedCapConstructor (BranchTable)
open P2OriginalLowerWholeBoxBranchSelect
open P5OriginalStartsCommonBetaCount P5OriginalRestoreThirdEnvelope
open P5OriginalStartsClassicalTail P5S1SingletonPP

/-- The genuine normalized von Mangoldt weight on the full actual
rounded modulus carrier. -/
def compiledSmoothFullVonMangoldtPP (kappa epsilon : ℝ) (N : ℕ) (z tau : ℝ)
    (policy : List ℕ → Bool) : ℝ :=
  ∑ q ∈ P2LowerFiniteCellBetaCompiler.support N (commonCap N)
      (commonPresieve epsilon N) z,
    P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
      (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q *
      finitePrimitiveDiscrepancy (Finset.range (2 * N + 1)) (singletonSmoothMangoldtWeight kappa N) N q

private theorem exists_panModulusCutoff_zero (N : ℕ) (hN : 2 ≤ N)
    (hlogN : 1 < Real.log (N : ℝ)) :
    ∃ B : ℝ, panModulusCutoff N B = 0 := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans hNr
  have hlogpos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlogN
  have hden := (Real.log_pos hlogN).ne'
  refine ⟨Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)), ?_⟩
  have hpow :
      Real.log (N : ℝ) ^ (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) = N := by
    rw [Real.rpow_def_of_pos hlogpos, mul_comm, div_mul_cancel₀ _ hden, Real.exp_log hNpos]
  rw [panModulusCutoff, hpow, Nat.floor_eq_zero]
  apply (div_lt_one hNpos).mpr
  simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hNr
    (show (1 / 2 : ℝ) < 1 by norm_num)

private theorem sum_compiledTailModuli_eq_support_of_zero_cutoff
    (B epsilon : ℝ) (N : ℕ) (z tau : ℝ) (policy : List ℕ → Bool)
    (hzero : panModulusCutoff N B = 0) (F : ℕ → ℝ) :
    let rho := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
      (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N)
    (∑ q ∈ compiledTailModuli B epsilon N z tau policy, rho q * F q) =
      ∑ q ∈ P2LowerFiniteCellBetaCompiler.support N (commonCap N)
        (commonPresieve epsilon N) z, rho q * F q := by
  let T := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
    (commonPresieve epsilon N) z
  let Q := compiledTailModuli B epsilon N z tau policy
  let rho := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
    (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N)
  change (∑ q ∈ Q, rho q * F q) = ∑ q ∈ T, rho q * F q
  have hQ : Q ⊆ T := fun _ hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  apply Finset.sum_subset hQ
  intro q hq hnot
  have hpos : 0 < q :=
    Nat.pos_of_ne_zero
      (compiled_support_squarefree N (commonCap N) (commonPresieve epsilon N) z hq).ne_zero
  have hz : rho q = 0 := by
    by_contra hn
    apply hnot
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hq, by rwa [hzero]⟩, hn⟩
  rw [hz, zero_mul]

theorem compiledSmoothVonMangoldtTailPP_eq_full_of_zero_cutoff
    (B kappa epsilon : ℝ) (N : ℕ) (z tau : ℝ) (policy : List ℕ → Bool)
    (hzero : panModulusCutoff N B = 0) :
    compiledSmoothVonMangoldtTailPP B kappa epsilon N z tau policy =
      compiledSmoothFullVonMangoldtPP kappa epsilon N z tau policy :=
  sum_compiledTailModuli_eq_support_of_zero_cutoff B epsilon N z tau policy hzero
    (fun q => finitePrimitiveDiscrepancy (Finset.range (2 * N + 1))
      (singletonSmoothMangoldtWeight kappa N) N q)

private theorem eventually_sharpError_sub_tailPP_of_zero_cutoff
    (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ N : ℕ in atTop, ∀ (B epsilon z tau : ℝ) (policy : List ℕ → Bool),
      panModulusCutoff N B = 0 →
      (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
        (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q ≠ 0 → q ≤ N) →
      |sharpError epsilon N z tau policy - compiledTailPP B epsilon N z tau policy| ≤
        eta * singularNormalization N := by
  filter_upwards [P5PrimeDivisorMean.eventually_log_square_cap_le_normalization eta heta]
    with N hpay
  intro B epsilon z tau policy hzero hlevel
  let Q := compiledTailModuli B epsilon N z tau policy
  let rho := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
    (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N)
  have hsq (q : ℕ) (hq : q ∈ Q) : Squarefree q :=
    compiled_support_squarefree N (commonCap N) (commonPresieve epsilon N) z
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hQ : Q ⊆ Finset.Icc 1 N := by
    intro q hq
    exact Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero (hsq q hq).ne_zero, hlevel q (Finset.mem_filter.mp hq).2⟩
  have hR : ∀ q ∈ Q, |rho q| ≤ 1 := fun q _ =>
    P2LowerFiniteCellBetaCompiler.rho_abs_le_one policy N (commonCap N)
      (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q
  have hm := (P5PrimeDivisorMean.abs_singleton_PP_sub_total_pi_error_le
    N N Q rho hQ hsq hR).trans (hpay N le_rfl)
  have heq := sum_compiledTailModuli_eq_support_of_zero_cutoff B epsilon N z tau policy hzero
    (fun q => chenPrimeAPCount N N q - ((chenPrimePrefix N).card : ℝ) / (Nat.totient q : ℝ))
  change |compiledTailPP B epsilon N z tau policy -
    ∑ q ∈ Q, rho q * (chenPrimeAPCount N N q -
      ((chenPrimePrefix N).card : ℝ) / (Nat.totient q : ℝ))| ≤ eta * singularNormalization N at hm
  change (∑ q ∈ Q, rho q * (chenPrimeAPCount N N q -
    ((chenPrimePrefix N).card : ℝ) / (Nat.totient q : ℝ))) =
      sharpError epsilon N z tau policy at heq
  rw [heq, abs_sub_comm] at hm
  exact hm

/-- The genuine restored starts sharp error has the same full-support
von Mangoldt representative, up to the normalized endpoint,
prime-divisor mean, and proper-power payments. -/
theorem eventually_sourceBank_restored_starts_sharpError_sub_fullVonMangoldt_normalized
    (kappa : ℝ) (hk : 0 < kappa) (hk1 : kappa < 1) (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (Sa Sh : CompactStart) (ma mh : ℕ)
        (Ta : BranchTable ma) (bank : CandidateBank mh)
        (buffer : ℚ) (rho epsilon tau : ℝ),
        0 ≤ rho → rho ≤ 1 / 2500 → 0 < epsilon → epsilon < 1 / 10000 →
          0 < tau → tau ≤ ordinaryNu * epsilon ^ 2 / 10000 →
          let ra := retainEven (compactPlan Sa Ta rho) (Sa.epsilon : ℝ)
            (startCutoff Sa.start : ℝ) (baselineCap rho) N
          let rh := sourceBankRestoredPolicy Sh bank buffer rho N
          |(3 * sharpError epsilon N (cutoffA N) tau ra +
              sharpError epsilon N (cutoffH N) tau rh) -
            (3 * compiledSmoothFullVonMangoldtPP kappa epsilon N (cutoffA N) tau ra +
              compiledSmoothFullVonMangoldtPP kappa epsilon N (cutoffH N) tau rh)| ≤
            eta * singularNormalization N := by
  have hlogLarge : ∀ᶠ N : ℕ in atTop, (1 : ℝ) < Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (1 : ℝ))
  filter_upwards [hlogLarge, eventually_ge_atTop (2 : ℕ),
    eventually_sharpError_sub_tailPP_of_zero_cutoff (eta / 12) (by positivity),
    eventually_sourceBank_restored_starts_tailPP_sub_smooth_normalized
      kappa hk hk1 (eta / 3) (by positivity),
    eventually_sourceBank_restored_starts_smoothTail_sub_vonMangoldt_normalized
      kappa (eta / 3) (by positivity)]
    with N hlog hN hmean hsmooth hvm
  intro heven Sa Sh ma mh Ta bank buffer rho epsilon tau hr hrMax he heMax ht htMax
  let ra := retainEven (compactPlan Sa Ta rho) (Sa.epsilon : ℝ)
    (startCutoff Sa.start : ℝ) (baselineCap rho) N
  let rh := sourceBankRestoredPolicy Sh bank buffer rho N
  obtain ⟨B, hzero⟩ := exists_panModulusCutoff_zero N hN hlog
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ (299 / 500 : ℝ) ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1
      (show (299 / 500 : ℝ) ≤ 1 by norm_num)
  have hbase : baselineCap rho ≤ topCap := by
    norm_num [baselineCap, topCap]
    linarith
  have hmA : 2 * (417 / 5000 : ℝ) < baselineCap rho := by
    norm_num [baselineCap]
    linarith
  have hA := hmean B epsilon (cutoffA N) tau ra hzero (by
    intro q hq
    have hqPow := common_rounded_physical_modulus_lt_theta Sa Ta rho hN
      epsilon (417 / 5000) tau he heMax ht htMax hmA hbase hq
    exact_mod_cast hqPow.le.trans hpow)
  have hH := hmean B epsilon (cutoffH N) tau rh hzero (by
    intro q hq
    have hqPow := sourceBank_restored_physical_modulus_lt_theta Sh bank buffer rho
      hr hrMax hN epsilon tau he heMax ht htMax hq
    exact_mod_cast hqPow.le.trans hpow)
  have hs := hsmooth heven Sa Sh ma mh Ta bank buffer B rho epsilon tau hr hrMax he heMax ht htMax
  have hv := hvm Sa Sh ma mh Ta bank buffer B rho epsilon tau hr hrMax he heMax ht htMax
  change |(3 * compiledTailPP B epsilon N (cutoffA N) tau ra +
      compiledTailPP B epsilon N (cutoffH N) tau rh) -
    (3 * compiledSmoothTailPP B kappa epsilon N (cutoffA N) tau ra +
      compiledSmoothTailPP B kappa epsilon N (cutoffH N) tau rh)| ≤ _ at hs
  change |(3 * compiledSmoothTailPP B kappa epsilon N (cutoffA N) tau ra +
      compiledSmoothTailPP B kappa epsilon N (cutoffH N) tau rh) -
    (3 * compiledSmoothVonMangoldtTailPP B kappa epsilon N (cutoffA N) tau ra +
      compiledSmoothVonMangoldtTailPP B kappa epsilon N (cutoffH N) tau rh)| ≤ _ at hv
  rw [compiledSmoothVonMangoldtTailPP_eq_full_of_zero_cutoff B kappa epsilon N
    (cutoffA N) tau ra hzero, compiledSmoothVonMangoldtTailPP_eq_full_of_zero_cutoff
    B kappa epsilon N (cutoffH N) tau rh hzero] at hv
  change |(3 * sharpError epsilon N (cutoffA N) tau ra +
      sharpError epsilon N (cutoffH N) tau rh) -
    (3 * compiledSmoothFullVonMangoldtPP kappa epsilon N (cutoffA N) tau ra +
      compiledSmoothFullVonMangoldtPP kappa epsilon N (cutoffH N) tau rh)| ≤ _
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hA).1, (abs_le.mp hH).1, (abs_le.mp hs).1, (abs_le.mp hv).1]
  · linarith only [(abs_le.mp hA).2, (abs_le.mp hH).2, (abs_le.mp hs).2, (abs_le.mp hv).2]

/-- For the chosen classical cutoff, the original paired von Mangoldt
tails differ from their full-carrier representatives by an arbitrarily
small normalized error. The physical coefficients are the same on both
sides, so the full terms can enter the original retained-cell grouping. -/
theorem exists_sourceBank_restored_starts_tailVonMangoldt_sub_full_normalized
    (kappa : ℝ) (hk : 0 < kappa) (hk1 : kappa < 1) (eta : ℝ) (heta : 0 < eta) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (Sa Sh : CompactStart) (ma mh : ℕ)
        (Ta : BranchTable ma) (bank : CandidateBank mh)
        (buffer : ℚ) (rho epsilon tau : ℝ),
        0 ≤ rho → rho ≤ 1 / 2500 → 0 < epsilon → epsilon < 1 / 10000 →
          0 < tau → tau ≤ ordinaryNu * epsilon ^ 2 / 10000 →
          let ra := retainEven (compactPlan Sa Ta rho) (Sa.epsilon : ℝ)
            (startCutoff Sa.start : ℝ) (baselineCap rho) N
          let rh := sourceBankRestoredPolicy Sh bank buffer rho N
          |(3 * compiledSmoothVonMangoldtTailPP B kappa epsilon N (cutoffA N) tau ra +
              compiledSmoothVonMangoldtTailPP B kappa epsilon N (cutoffH N) tau rh) -
            (3 * compiledSmoothFullVonMangoldtPP kappa epsilon N (cutoffA N) tau ra +
              compiledSmoothFullVonMangoldtPP kappa epsilon N (cutoffH N) tau rh)| ≤
            eta * singularNormalization N := by
  obtain ⟨B, hB, hshort⟩ :=
    eventually_sourceBank_restored_starts_sharpError_sub_tailPP_normalized
      (eta / 6) (by positivity)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hshort, eventually_sourceBank_restored_starts_tailPP_sub_smooth_normalized
      kappa hk hk1 (eta / 6) (by positivity),
    eventually_sourceBank_restored_starts_smoothTail_sub_vonMangoldt_normalized
      kappa (eta / 6) (by positivity),
    eventually_sourceBank_restored_starts_sharpError_sub_fullVonMangoldt_normalized
      kappa hk hk1 (eta / 2) (half_pos heta)]
    with N hshortN hsmooth hvm hfull
  intro heven Sa Sh ma mh Ta bank buffer rho epsilon tau hr hrMax he heMax ht htMax
  have hp := hshortN Sa Sh ma mh Ta bank buffer rho epsilon tau hr hrMax he heMax ht htMax
  have hs := hsmooth heven Sa Sh ma mh Ta bank buffer B rho epsilon tau hr hrMax he heMax ht htMax
  have hv := hvm Sa Sh ma mh Ta bank buffer B rho epsilon tau hr hrMax he heMax ht htMax
  have hf := hfull heven Sa Sh ma mh Ta bank buffer rho epsilon tau hr hrMax he heMax ht htMax
  dsimp only at hp hs hv hf ⊢
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hp).2, (abs_le.mp hs).2, (abs_le.mp hv).2, (abs_le.mp hf).1]
  · linarith only [(abs_le.mp hp).1, (abs_le.mp hs).1, (abs_le.mp hv).1, (abs_le.mp hf).2]

end
end ImbalancedChen.P5OriginalStartsSmoothTail
