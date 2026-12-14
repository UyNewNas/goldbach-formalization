import ImbalancedChen.P5OriginalJointPresievedNativeReduction
import ImbalancedChen.Part3PrimeAPDistribution

/-!
# F086 V4: exact common-beta joint AP split at the physical BV cutoff

SOURCE ONLY / UNCOMPILED / NOT ROOT ACCEPTED.

This route starts from the independently proved ALL16 common-beta count
majorant, including the distinct W branch and the unchanged fallback.
It does NOT identify the common-beta coefficient with the all-prime native
sigma. The short physical moduli are paid by genuine ordinary BV. The
remaining long AP sum retains the exact same jointPresievedSigma, source
mask E, common beta pair and full physical modulus; it is the precise
remaining input for the F043 three-factor supplier.
-/

namespace ImbalancedChen.P5Z.OriginalJointPresievedLongAP

noncomputable section
open Classical Filter
open scoped BigOperators
open MathlibNt.SieveTheory.BombieriVinogradov
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open OriginalJointPresievedCompiler
open OriginalJointPresievedCentrePayment
open OriginalJointPresievedArithmeticSupport
open OriginalJointPresievedNativeReduction
open OriginalJointCommonBetaModel
open OriginalCommonBetaActualParameters

/-- Only nonzero coefficients are retained in the analytic AP support. -/
def shortSupport (n N Q : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ × ℕ → Prop) : Finset ℕ :=
  (activeSupport n N eta w B E).filter (fun q => q ≤ Q)

def longSupport (n N Q : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ × ℕ → Prop) : Finset ℕ :=
  (activeSupport n N eta w B E).filter (fun q => Q < q)

/-- The exact li-centred signed AP error on the short physical moduli. -/
def shortAP (n N Q : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ × ℕ → Prop) : ℝ :=
  ∑ q ∈ shortSupport n N Q eta w B E,
    jointPresievedSigma n N eta w B E q * part3PrimeAPError N N q

/-- The exact li-centred signed AP error on the long physical moduli. -/
def longAP (n N Q : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ × ℕ → Prop) : ℝ :=
  ∑ q ∈ longSupport n N Q eta w B E,
    jointPresievedSigma n N eta w B E q * part3PrimeAPError N N q

/-- The original joint AP error is exactly the sum over its nonzero
physical coefficients, with no change of residue or centring. -/
theorem jointAP_eq_active (n N : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ × ℕ → Prop) :
    jointAP n N eta w B E =
      ∑ q ∈ activeSupport n N eta w B E,
        jointPresievedSigma n N eta w B E q * part3PrimeAPError N N q := by
  unfold jointAP activeSupport
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hz : jointPresievedSigma n N eta w B E q = 0
  · simp [hz]
  · simp [hz, ← part3PrimeAPError_target_eq_chenQuotientPrimeAPError]

/-- Exact finite partition at an arbitrary integer physical cutoff. -/
theorem jointAP_eq_short_add_long (n N Q : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ × ℕ → Prop) :
    jointAP n N eta w B E =
      shortAP n N Q eta w B E + longAP n N Q eta w B E := by
  rw [jointAP_eq_active]
  unfold shortAP longAP shortSupport longSupport
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases h : q ≤ Q
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

/-- Every active common-beta coefficient has the original physical
arithmetic profile. In particular the long support remains below the
original 153/256 physical cap, not a factorized auxiliary cap. -/
theorem longSupport_physical_profile {n N Q q : ℕ} {eta : ℚ}
    {nu epsilon : ℝ} {E : ℕ × ℕ → Prop}
    (hN : 1 < N) (heta : 0 < eta) (hnu : 0 < nu)
    (he : 0 < epsilon) (heBudget : epsilon < epsilonBudget n eta nu)
    (hq : q ∈ longSupport n N Q eta
      ((N : ℝ) ^ (nu * epsilon ^ 2)) ((N : ℝ) ^ (nu * epsilon)) E) :
    0 < q ∧ Squarefree q ∧ Nat.Coprime q N ∧
      |jointPresievedSigma n N eta ((N : ℝ) ^ (nu * epsilon ^ 2))
        ((N : ℝ) ^ (nu * epsilon)) E q| ≤ 1 ∧
      (q : ℝ) < (N : ℝ) ^ (153 / 256 : ℝ) := by
  have hactive := (Finset.mem_filter.mp hq).1
  have hnz := (Finset.mem_filter.mp hactive).2
  exact actual_joint_arithmetic_support hN heta hnu he heBudget E hnz

/-- The short support is a genuine subset of [1,Q], with the actual
moving residue N coprime to every physical modulus. -/
theorem shortSupport_subset_Icc {n N Q : ℕ} {eta : ℚ}
    {nu epsilon : ℝ} {E : ℕ × ℕ → Prop}
    (hN : 1 < N) (heta : 0 < eta) (hnu : 0 < nu)
    (he : 0 < epsilon) (heBudget : epsilon < epsilonBudget n eta nu) :
    shortSupport n N Q eta ((N : ℝ) ^ (nu * epsilon ^ 2))
      ((N : ℝ) ^ (nu * epsilon)) E ⊆ Finset.Icc 1 Q := by
  intro q hq
  have hactive := (Finset.mem_filter.mp hq).1
  have hnz := (Finset.mem_filter.mp hactive).2
  have hdata := actual_joint_arithmetic_support hN heta hnu he heBudget E hnz
  exact Finset.mem_Icc.mpr ⟨hdata.1, (Finset.mem_filter.mp hq).2⟩

/-- One genuine BV threshold pays every short physical modulus, uniformly
in the selected ALL16 bank, common-beta pair, source mask and mesh. -/
theorem eventually_jointShortAP_log_saving (A : ℝ) (hA : 0 < A) :
    ∃ Bcut : ℝ, 0 ≤ Bcut ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, Q ≤ panModulusCutoff N Bcut → Q ≤ N →
        ∀ n : ℕ, ∀ eta : ℚ, 0 < eta → ∀ nu epsilon : ℝ,
          0 < nu → 0 < epsilon → epsilon < epsilonBudget n eta nu →
          ∀ E : ℕ × ℕ → Prop,
            |shortAP n N Q eta ((N : ℝ) ^ (nu * epsilon ^ 2))
                ((N : ℝ) ^ (nu * epsilon)) E| ≤
              C * (N : ℝ) / Real.log (N : ℝ) ^ A := by
  obtain ⟨Bcut, hBcut, C, hC, hBV⟩ :=
    part3_abs_sum_mul_primeAPError_log_saving A hA
  refine ⟨Bcut, hBcut, C, hC, ?_⟩
  filter_upwards [hBV, eventually_gt_atTop (1 : ℕ)] with N hN_BV hN
  intro Q hQ hQN n eta heta nu hnu epsilon he heBudget E
  let w : ℝ := (N : ℝ) ^ (nu * epsilon ^ 2)
  let B : ℝ := (N : ℝ) ^ (nu * epsilon)
  have hwTuple (t : U1011OriginalSixteenArithmeticProducts.Four)
      (ht : t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E) :
      w ≤ U1011OriginalSixteenJointNearCapCompiler.Z n N eta t := by
    exact (parameters_on_joint_row hN heta hnu he heBudget ht).1
  have hS :
      shortSupport n N Q eta w B E ⊆ Finset.Icc 1 Q :=
    shortSupport_subset_Icc hN heta hnu he heBudget
  have hcop : ∀ q ∈ shortSupport n N Q eta w B E, Nat.Coprime N q := by
    intro q hq
    have hactive := (Finset.mem_filter.mp hq).1
    have hnz := (Finset.mem_filter.mp hactive).2
    exact (actual_joint_arithmetic_support hN heta hnu he heBudget E hnz).2.2.1.symm
  have hweight : ∀ q ∈ shortSupport n N Q eta w B E,
      |jointPresievedSigma n N eta w B E q| ≤ 1 := by
    intro q hq
    exact jointSigma_abs_le_one hN heta E hwTuple q
  have hBVsum := hN_BV Q hQ (shortSupport n N Q eta w B E) hS
    N le_rfl (fun _ => N) hcop
    (jointPresievedSigma n N eta w B E) hweight
  simpa only [shortAP, w, B] using hBVsum

/-- The BV saving N/log^4 is negligible in the unchanged manuscript
normalization H_N. This is a pure logarithmic comparison, not an AP input. -/
theorem eventually_constant_N_div_log_four_le_normalization
    (C epsilon : ℝ) (hC : 0 < C) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop,
      C * (N : ℝ) / (Real.log (N : ℝ)) ^ (4 : ℕ) ≤
        epsilon * singularNormalization N := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let K : ℝ := max 1 (C / (epsilon * twinPrimeConstant))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlarge := hlog.eventually (eventually_ge_atTop K)
  filter_upwards [hlarge, eventually_gt_atTop (1 : ℕ)] with N hKlog hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hNr
  have hlogN1 : 1 ≤ Real.log (N : ℝ) :=
    (le_max_left 1 (C / (epsilon * twinPrimeConstant))).trans hKlog
  have hcoef : 0 < epsilon * twinPrimeConstant :=
    mul_pos hepsilon twinPrimeConstant_pos
  have hratio0 : C / (epsilon * twinPrimeConstant) ≤ Real.log (N : ℝ) :=
    (le_max_right 1 (C / (epsilon * twinPrimeConstant))).trans hKlog
  have hratio1 : C ≤ epsilon * twinPrimeConstant * Real.log (N : ℝ) :=
    (div_le_iff₀ hcoef).mp hratio0
  have hlogSq : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
    nlinarith
  have hratio2 : C ≤ epsilon * twinPrimeConstant * (Real.log (N : ℝ)) ^ 2 :=
    hratio1.trans (mul_le_mul_of_nonneg_left hlogSq hcoef.le)
  have hratio3 : C / (Real.log (N : ℝ)) ^ 2 ≤ epsilon * twinPrimeConstant :=
    (div_le_iff₀ (sq_pos_of_pos hlogN)).mpr hratio2
  have hbase : 0 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
    div_nonneg (Nat.cast_nonneg N) (sq_nonneg _)
  have hlogne : Real.log (N : ℝ) ≠ 0 := hlogN.ne'
  calc
    C * (N : ℝ) / (Real.log (N : ℝ)) ^ (4 : ℕ) =
        (C / (Real.log (N : ℝ)) ^ 2) *
          ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
      field_simp [hlogne] <;> ring
    _ ≤ (epsilon * twinPrimeConstant) *
          ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_right hratio3 hbase
    _ = epsilon *
          (twinPrimeConstant * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
    _ ≤ epsilon * singularNormalization N :=
      mul_le_mul_of_nonneg_left (singularNormalization_lower N) hepsilon.le

/-- The original complete U10+U11 count now reduces to the SAME common-beta
long physical AP tail. The short AP tail and the original centre correction
are both paid in H_N. No equality with the old native sigma is assumed. -/
theorem exists_original_joint_longAP_reduction
    (n : ℕ) (eta : ℚ) (heta : 0 < eta) (nu error : ℝ)
    (hnu : 0 < nu) (herror : 0 < error) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < epsilonBudget n eta nu ∧
      ∃ Bcut : ℝ, 0 ≤ Bcut ∧
        ∃ N0 : ℕ, 4 ≤ N0 ∧
          ∀ N : ℕ, N0 ≤ N → Even N → ∀ E : ℕ × ℕ → Prop,
            let w := (N : ℝ) ^ (nu * epsilon ^ 2)
            let B := (N : ℝ) ^ (nu * epsilon)
            let Q := min N (panModulusCutoff N Bcut)
            currentChenUpsilon10 N + currentChenUpsilon11 N E ≤
              (∑ t ∈ U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E,
                U11Adaptive.weight N t) +
              trueLogarithmicIntegral N * nativeMean n N eta E +
              longAP n N Q eta w B E +
              error * singularNormalization N := by
  obtain ⟨epsilon, hepsilon, heBudget, Nbase, hNbase, hbase⟩ :=
    exists_original_joint_presieved_reduction n eta heta nu (error / 2)
      hnu (half_pos herror)
  obtain ⟨Bcut, hBcut, C, hC, hshortBV⟩ :=
    eventually_jointShortAP_log_saving 4 (by norm_num)
  have hshortPay := eventually_constant_N_div_log_four_le_normalization
    C (error / 2) hC (half_pos herror)
  obtain ⟨Nshort, hNshort⟩ := Filter.eventually_atTop.mp (hshortBV.and hshortPay)
  refine ⟨epsilon, hepsilon, heBudget, Bcut, hBcut,
    max Nbase Nshort, le_trans hNbase (le_max_left _ _), ?_⟩
  intro N hN hEven E
  have hNb : Nbase ≤ N := (le_max_left _ _).trans hN
  have hNs : Nshort ≤ N := (le_max_right _ _).trans hN
  have hshortPair := hNshort N hNs
  let w : ℝ := (N : ℝ) ^ (nu * epsilon ^ 2)
  let B : ℝ := (N : ℝ) ^ (nu * epsilon)
  let Q : ℕ := min N (panModulusCutoff N Bcut)
  have hshort0 := hshortPair.1 Q (min_le_right _ _) (min_le_left _ _)
    n eta heta nu hnu epsilon hepsilon heBudget E
  have hrpow : Real.log (N : ℝ) ^ (4 : ℝ) =
      Real.log (N : ℝ) ^ (4 : ℕ) := Real.rpow_natCast _ 4
  rw [hrpow] at hshort0
  have hshort := hshort0
  have hpaid := hshortPair.2
  have hbaseN := hbase N hNb hEven E
  have hsplit := jointAP_eq_short_add_long n N Q eta w B E
  rw [hsplit] at hbaseN
  have hshortUpper :
      shortAP n N Q eta w B E ≤ (error / 2) * singularNormalization N :=
    (le_abs_self _).trans (hshort.trans hpaid)
  change currentChenUpsilon10 N + currentChenUpsilon11 N E ≤
    (∑ t ∈ U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E,
      U11Adaptive.weight N t) +
    trueLogarithmicIntegral N * nativeMean n N eta E +
    longAP n N Q eta w B E + error * singularNormalization N
  linarith

#print axioms jointAP_eq_active
#print axioms jointAP_eq_short_add_long
#print axioms eventually_jointShortAP_log_saving
#print axioms exists_original_joint_longAP_reduction

end
end ImbalancedChen.P5Z.OriginalJointPresievedLongAP
