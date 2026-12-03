import ImbalancedChen.P5OriginalSourceBankRestoredCount
import ImbalancedChen.P5OriginalU5ClassicalBV
import ImbalancedChen.P5PrimeDivisorMeanCorrection
import ImbalancedChen.UniformPrimeTail
import AnalyticNumberTheory.PrimeDistribution.PrimeNumberTheorem

/-!
The original restored starts with their actual rounded physical rho.

The classical short-modulus range and the full modulus-prime mean
correction are paid before any policy, beta parameter or fine mesh is
chosen. The remaining term is the singleton PP error on the actual
nonzero coefficients above the complete-modulus classical cutoff.
No signed PP smallness assertion is made or assumed.

The proof evidence is recorded separately from the declarations below.
-/

namespace ImbalancedChen.P5OriginalStartsClassicalTail

noncomputable section
open Filter P5OriginalStartsOneSidedCentre
open scoped Classical BigOperators List
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open P2LowerCapPlanIntegerRetention
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerSelectedCapConstructor (BranchTable)
open P2OriginalLowerWholeBoxBranchSelect
open P5OriginalStartsCommonBetaCount P5OriginalRestoreThirdEnvelope

/-- The complete rounded carrier has squarefree physical moduli. This
uses the existing disjoint small/rough factorization, not a raw policy
coefficient in place of the rounded output. -/
theorem compiled_support_squarefree (N cap : ℕ) (w z : ℝ) {q : ℕ}
    (hq : q ∈ P2LowerFiniteCellBetaCompiler.support N cap w z) :
    Squarefree q := by
  obtain ⟨⟨e, d⟩, hed, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨he, hd⟩ := Finset.mem_product.mp hed
  exact (Nat.squarefree_mul (smallPrimeSupportedAt_coprime_roughPrimeSupportedAt
    (actualSmallRosserSupport_smallPrimeSupportedAt N cap w he)
    (P2LowerFiniteCellRounding.universe_rough N cap w z hd))).mpr
      ⟨actualSmallRosserSupport_squarefree N cap w he,
        P2LowerFiniteCellRounding.universe_squarefree N cap w z hd⟩

private theorem rounding_universe_coprime_target (N cap : ℕ) (w z : ℝ) {d : ℕ}
    (hd : d ∈ P2LowerFiniteCellRounding.«universe» N cap w z) :
    d.Coprime N := by
  have hprod : P2LowerFiniteCellRounding.roughProduct N cap w z =
      ∏ p ∈ (roughPrimeUniverse N cap w z).toFinset, p := by
    symm
    simpa [P2LowerFiniteCellRounding.roughProduct] using
      List.prod_toFinset (fun p : ℕ => p) (roughPrimeUniverse_nodup N cap w z)
  have hcop : (P2LowerFiniteCellRounding.roughProduct N cap w z).Coprime N := by
    rw [hprod, Nat.coprime_prod_left_iff]
    intro p hp
    have hp' := List.mem_toFinset.mp hp
    exact (mem_roughPrimeUniverse_prime hp').coprime_iff_not_dvd.mpr
      (mem_roughPrimeUniverse_not_dvd hp')
  exact Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hd).1 hcop

/-- Every modulus in the rounded carrier remains coprime to the actual
target N, since its actual prime universe excludes the prime divisors of N. -/
theorem compiled_support_coprime_target (N cap : ℕ) (w z : ℝ) {q : ℕ}
    (hq : q ∈ P2LowerFiniteCellBetaCompiler.support N cap w z) :
    q.Coprime N := by
  obtain ⟨⟨e, d⟩, hed, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨he, hd⟩ := Finset.mem_product.mp hed
  exact (actualSmallRosserSupport_coprime_target N cap w he).mul_left
    (rounding_universe_coprime_target N cap w z hd)

/-- The actual nonzero tail of the complete rounded physical modulus,
with the same common beta and fine mesh as `sharpError`. -/
def compiledTailModuli (B epsilon : ℝ) (N : ℕ) (z tau : ℝ)
    (policy : List ℕ → Bool) : Finset ℕ :=
  ((P2LowerFiniteCellBetaCompiler.support N (commonCap N)
      (commonPresieve epsilon N) z).filter
        (fun q => panModulusCutoff N B < q)).filter
    (fun q => P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
      (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q ≠ 0)

/-- A literal Part 3 singleton PP, with the original inclusive prime
prefix, exact coprime mean, and the unchanged rounded physical rho. -/
def compiledTailPP (B epsilon : ℝ) (N : ℕ) (z tau : ℝ)
    (policy : List ℕ → Bool) : ℝ :=
  Part3.primeProductSignedError 1 N N
    (compiledTailModuli B epsilon N z tau policy)
    (P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
      (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N))
    (P5S1SingletonPP.singletonWeight N (fun _ => 1))

/-- Internal reuse at an arbitrary compiled policy. The only geometric
input is discharged below by the accepted support theorem for each of the
two actual starts; it is not a premise of the public actual-family result. -/
private theorem eventually_compiled_sharpError_sub_tailPP_normalized
    (eta : ℝ) (heta : 0 < eta) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (epsilon z tau : ℝ) (policy : List ℕ → Bool),
        (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
          (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q ≠ 0 → q ≤ N) →
        |sharpError epsilon N z tau policy - compiledTailPP B epsilon N z tau policy| ≤
          eta * singularNormalization N := by
  obtain ⟨B, hB, hshort⟩ :=
    P5OriginalU5CausalFinite.eventually_totalPi_short_paid (eta / 2) (half_pos heta)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hshort,
    P5PrimeDivisorMean.eventually_log_square_cap_le_normalization
      (eta / 2) (half_pos heta)] with N hshortN hmeanN
  intro epsilon z tau policy hlevel
  let T := P2LowerFiniteCellBetaCompiler.support N (commonCap N)
    (commonPresieve epsilon N) z
  let R := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
    (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N)
  let S := T.filter (fun q => q ≤ panModulusCutoff N B)
  let U := T.filter (fun q => panModulusCutoff N B < q)
  let V := U.filter (fun q => R q ≠ 0)
  have hpos : ∀ q ∈ T, 1 ≤ q := by
    intro q hq
    exact Nat.pos_of_ne_zero
      (compiled_support_squarefree N (commonCap N) (commonPresieve epsilon N) z hq).ne_zero
  have hR : ∀ q : ℕ, |R q| ≤ 1 := fun q =>
    P2LowerFiniteCellBetaCompiler.rho_abs_le_one policy N (commonCap N)
      (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q
  have hS : S ⊆ Finset.Icc 1 (panModulusCutoff N B) := by
    intro q hq
    obtain ⟨hqT, hqD⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨hpos q hqT, hqD⟩
  have hs := hshortN S hS
    (fun q hq => compiled_support_coprime_target N (commonCap N)
      (commonPresieve epsilon N) z (Finset.mem_filter.mp hq).1)
    R (fun q _ => hR q)
  change |P5OriginalSharpPrime.totalPiError N S R| ≤
    (eta / 2) * singularNormalization N at hs
  have hV : V ⊆ Finset.Icc 1 N := by
    intro q hq
    obtain ⟨hqU, hne⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr
      ⟨hpos q (Finset.mem_filter.mp hqU).1, hlevel q hne⟩
  have hm := P5PrimeDivisorMean.abs_singleton_PP_sub_total_pi_error_le N N V R hV
    (fun q hq => compiled_support_squarefree N (commonCap N)
      (commonPresieve epsilon N) z (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
    (fun q _ => hR q)
  have hmPaid := hm.trans (hmeanN N le_rfl)
  change |compiledTailPP B epsilon N z tau policy -
    P5OriginalSharpPrime.totalPiError N V R| ≤
      (eta / 2) * singularNormalization N at hmPaid
  have hdelete : P5OriginalSharpPrime.totalPiError N V R =
      P5OriginalSharpPrime.totalPiError N U R := by
    unfold P5OriginalSharpPrime.totalPiError
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    have hz : R q = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hq, hne⟩)
    rw [hz, zero_mul]
  have hsplit : sharpError epsilon N z tau policy =
      P5OriginalSharpPrime.totalPiError N S R +
        P5OriginalSharpPrime.totalPiError N V R := by
    rw [hdelete]
    have h := Finset.sum_filter_add_sum_filter_not (s := T)
      (p := fun q => q ≤ panModulusCutoff N B)
      (f := fun q => R q * (chenPrimeAPCount N N q -
        ((chenPrimePrefix N).card : ℝ) / (Nat.totient q : ℝ)))
    simpa only [sharpError, P5OriginalStartsOneSidedCentre.compiledSharpError,
      P5OriginalSharpPrime.totalPiError, S, U, T, R, not_le] using h.symm
  apply abs_le.mpr
  constructor
  · linarith only [hsplit, (abs_le.mp hs).1, (abs_le.mp hmPaid).2]
  · linarith only [hsplit, (abs_le.mp hs).2, (abs_le.mp hmPaid).1]

/-- The actual compact first start and restored source-bank second start
have only their same-rho PP tails left after the classical range and the
complete modulus-prime mean correction. One B and one eventual threshold
precede every coarse policy, buffer, shared beta and allowed fine mesh.
No coefficient, squarefree-support or physical-level hypothesis is left
for a caller to provide. -/
theorem eventually_sourceBank_restored_starts_sharpError_sub_tailPP_normalized
    (eta : ℝ) (heta : 0 < eta) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop,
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
            (3 * compiledTailPP B epsilon N (cutoffA N) tau ra +
              compiledTailPP B epsilon N (cutoffH N) tau rh)| ≤
            eta * singularNormalization N := by
  obtain ⟨B, hB, hbridge⟩ :=
    eventually_compiled_sharpError_sub_tailPP_normalized (eta / 4) (by positivity)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbridge, eventually_ge_atTop (2 : ℕ)] with N hbridgeN hN
  intro Sa Sh ma mh Ta bank buffer rho epsilon tau hr hrMax he heMax ht htMax
  let ra := retainEven (compactPlan Sa Ta rho) (Sa.epsilon : ℝ)
    (startCutoff Sa.start : ℝ) (baselineCap rho) N
  let rh := sourceBankRestoredPolicy Sh bank buffer rho N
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
  have hA := hbridgeN epsilon (cutoffA N) tau ra (by
    intro q hq
    have hqPow := common_rounded_physical_modulus_lt_theta Sa Ta rho hN
      epsilon (417 / 5000) tau he heMax ht htMax hmA hbase hq
    exact_mod_cast hqPow.le.trans hpow)
  have hH := hbridgeN epsilon (cutoffH N) tau rh (by
    intro q hq
    have hqPow := sourceBank_restored_physical_modulus_lt_theta Sh bank buffer rho
      hr hrMax hN epsilon tau he heMax ht htMax hq
    exact_mod_cast hqPow.le.trans hpow)
  change |(3 * sharpError epsilon N (cutoffA N) tau ra +
      sharpError epsilon N (cutoffH N) tau rh) -
    (3 * compiledTailPP B epsilon N (cutoffA N) tau ra +
      compiledTailPP B epsilon N (cutoffH N) tau rh)| ≤ _
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hA).1, (abs_le.mp hH).1]
  · linarith only [(abs_le.mp hA).2, (abs_le.mp hH).2]

/-- A lower bound on the two rounded physical densities enters the original
grouped count. After paying the centre, prime-prefix asymptotic and classical
range, the signed remainder uses exactly the same two rounded policies. -/
theorem eventually_grouped_starts_lower_with_tailPP
    (c eta : ℝ) (hc : 0 ≤ c) (heta : 0 < eta) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (epsilon tau : ℝ) (ra rh : List ℕ → Bool),
        Even N → 0 < epsilon → epsilon < 1 / 10000 →
        (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho ra N (commonCap N)
          (commonPresieve epsilon N) (cutoffA N) tau (commonBetaLevel epsilon N) q ≠ 0 → q ≤ N) →
        (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho rh N (commonCap N)
          (commonPresieve epsilon N) (cutoffH N) tau (commonBetaLevel epsilon N) q ≠ 0 → q ≤ N) →
        c * (singularSeries N / Real.log (N : ℝ)) ≤
          3 * compiledDensity N (commonCap N) (commonPresieve epsilon N) (cutoffA N)
            tau (commonBetaLevel epsilon N) ra +
          compiledDensity N (commonCap N) (commonPresieve epsilon N) (cutoffH N)
            tau (commonBetaLevel epsilon N) rh →
        (c - eta) * singularNormalization N +
          (3 * compiledTailPP B epsilon N (cutoffA N) tau ra +
            compiledTailPP B epsilon N (cutoffH N) tau rh) ≤
          3 * currentChenUpsilon1 N + currentChenUpsilon2 N := by
  let e := eta / (3 * (c + 1))
  have he : 0 < e := div_pos heta (by positivity)
  have hec : e * c ≤ eta / 3 := by
    have h := div_mul_cancel₀ eta (show 3 * (c + 1) ≠ 0 by positivity)
    change e * (3 * (c + 1)) = eta at h
    nlinarith only [h, he.le]
  obtain ⟨X, _, hX⟩ := exists_primeCounting_real_relative_error_threshold_of_real_pnt
    AnalyticNumberTheory.PrimeDistribution.primeCounting_asymptotic_real e he
  obtain ⟨B, hB, htail⟩ :=
    eventually_compiled_sharpError_sub_tailPP_normalized (eta / 12) (by positivity)
  refine ⟨B, hB, ?_⟩
  filter_upwards [htail, eventually_actual_grouped_starts_total_pi_lower_paid (eta / 3)
    (by positivity), eventually_ge_atTop (Nat.ceil X), eventually_ge_atTop (2 : ℕ),
    eventually_singularNormalization_pos] with N htailN hcount hNX hN hnorm
  intro epsilon tau ra rh hEven hε hεSmall hscopeA hscopeH hdensity
  obtain ⟨hlog, hpi⟩ := hX (N : ℝ) ((Nat.le_ceil X).trans (by exact_mod_cast hNX))
  have hpref : chenPrimePrefix N = Nat.primesLE N := by
    ext p
    rw [mem_chenPrimePrefix, Nat.mem_primesLE]
  have hpiLower : (1 - e) * ((N : ℝ) / Real.log (N : ℝ)) ≤ ((chenPrimePrefix N).card : ℝ) := by
    rw [hpref, Nat.primesLE_card_eq_primeCounting]
    simp only [Nat.floor_natCast] at hpi
    linarith only [(abs_le.mp hpi).1]
  have hD : 0 ≤ c * (singularSeries N / Real.log (N : ℝ)) :=
    mul_nonneg hc (div_nonneg (singularSeries_pos N).le hlog.le)
  have hscale : ((N : ℝ) / Real.log (N : ℝ)) * (singularSeries N / Real.log (N : ℝ)) =
      singularNormalization N := by
    simp only [singularNormalization, div_eq_mul_inv]
    ring
  have hpnt : (c - eta / 3) * singularNormalization N ≤
      ((chenPrimePrefix N).card : ℝ) * (c * (singularSeries N / Real.log (N : ℝ))) := by
    calc
      _ ≤ ((1 - e) * c) * singularNormalization N :=
        mul_le_mul_of_nonneg_right (by linarith only [hec]) hnorm.le
      _ = ((1 - e) * ((N : ℝ) / Real.log (N : ℝ))) *
          (c * (singularSeries N / Real.log (N : ℝ))) := by rw [← hscale]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpiLower hD
  have hmain := hpnt.trans (mul_le_mul_of_nonneg_left hdensity (Nat.cast_nonneg _))
  obtain ⟨hL, hwL, hwA, hwH, haCap, hhCap⟩ :=
    original_common_gates hε (hεSmall.trans (by norm_num)) hN
  have hcountN := hcount (commonCap N) (commonPresieve epsilon N) tau
    (commonBetaLevel epsilon N) ra rh hEven hL hwL hwA hwH haCap hhCap
  have hA := (abs_le.mp (htailN epsilon (cutoffA N) tau ra hscopeA)).1
  have hH := (abs_le.mp (htailN epsilon (cutoffH N) tau rh hscopeH)).1
  change ((chenPrimePrefix N).card : ℝ) *
      (3 * compiledDensity N (commonCap N) (commonPresieve epsilon N) (cutoffA N)
        tau (commonBetaLevel epsilon N) ra +
      compiledDensity N (commonCap N) (commonPresieve epsilon N) (cutoffH N)
        tau (commonBetaLevel epsilon N) rh) +
    3 * sharpError epsilon N (cutoffA N) tau ra +
    sharpError epsilon N (cutoffH N) tau rh - _ ≤ _ at hcountN
  linarith only [hmain, hcountN, hA, hH]

end

end ImbalancedChen.P5OriginalStartsClassicalTail
