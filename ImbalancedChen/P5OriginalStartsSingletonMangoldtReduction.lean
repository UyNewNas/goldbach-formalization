import ImbalancedChen.P5OriginalStartsSmoothTail
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
The direct singleton von Mangoldt reduction on the actual physical
starts carrier. The exact centre term of the proper-power residual is
paid on the same beta-attached modulus coefficient.
-/

namespace ImbalancedChen.P5OriginalStartsSmoothTail

noncomputable section
open Filter
open scoped Classical BigOperators Topology
open P2LowerCapPlanIntegerRetention
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerSelectedCapConstructor (BranchTable)
open P2OriginalLowerWholeBoxBranchSelect
open P5OriginalStartsCommonBetaCount P5OriginalRestoreThirdEnvelope
open P5OriginalStartsClassicalTail P5S1SingletonPP

/-- The normalized von Mangoldt coefficient of the actual smooth
singleton. The inclusive (2N) integer prefix below includes zero with
its zero arithmetic weight. -/
def singletonSmoothMangoldtWeight (kappa : ℝ) (N n : ℕ) : ℝ :=
  singletonSmoothWeight kappa N n *
    (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ))

private def singletonSmoothProperPowerWeight (kappa : ℝ) (N n : ℕ) : ℝ :=
  if IsPrimePow n ∧ ¬ n.Prime then singletonSmoothMangoldtWeight kappa N n else 0

private theorem singletonSmoothProperPowerWeight_mem_Icc
    (kappa : ℝ) (N n : ℕ) :
    singletonSmoothProperPowerWeight kappa N n ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hp : IsPrimePow n ∧ ¬n.Prime
  · rw [singletonSmoothProperPowerWeight, if_pos hp]
    have h1 : 1 < n := hp.1.one_lt
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h1)
    have hm0 : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg hl.le
    have hm1 : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
      (div_le_one hl).mpr ArithmeticFunction.vonMangoldt_le_log
    exact ⟨mul_nonneg (singletonSmoothProfile_bounds kappa N n).1 hm0,
      (mul_le_mul (singletonSmoothProfile_bounds kappa N n).2 hm1 hm0 zero_le_one).trans_eq
        (one_mul _)⟩
  · rw [singletonSmoothProperPowerWeight, if_neg hp]
    exact ⟨le_rfl, zero_le_one⟩

private theorem singletonSmoothPrimeWeight_eq
    (kappa : ℝ) (N n : ℕ) :
    (if n.Prime then singletonSmoothWeight kappa N n else 0) =
      singletonSmoothMangoldtWeight kappa N n - singletonSmoothProperPowerWeight kappa N n := by
  by_cases hp : n.Prime
  · have hl : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    simp [hp, singletonSmoothProperPowerWeight, singletonSmoothMangoldtWeight,
      ArithmeticFunction.vonMangoldt_apply_prime hp, hl]
  · by_cases hpp : IsPrimePow n
    · simp [hp, hpp, singletonSmoothProperPowerWeight]
    · simp [hp, hpp, singletonSmoothProperPowerWeight, singletonSmoothMangoldtWeight,
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]

def compiledSmoothVonMangoldtTailPP (B kappa epsilon : ℝ) (N : ℕ) (z tau : ℝ)
    (policy : List ℕ → Bool) : ℝ :=
  ∑ q ∈ compiledTailModuli B epsilon N z tau policy,
    P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
      (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q *
      finitePrimitiveDiscrepancy (Finset.range (2 * N + 1)) (singletonSmoothMangoldtWeight kappa N) N q

def compiledSmoothProperPowerTailPP (B kappa epsilon : ℝ) (N : ℕ) (z tau : ℝ)
    (policy : List ℕ → Bool) : ℝ :=
  ∑ q ∈ compiledTailModuli B epsilon N z tau policy,
    P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
      (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q *
      finitePrimitiveDiscrepancy (Finset.range (2 * N + 1)) (singletonSmoothProperPowerWeight kappa N) N q

/-- The signed count and exact coprime mean both use the original beta
coefficient in the singleton proper-power identity. -/
theorem compiledSmoothTailPP_eq_vonMangoldt_sub_properPower
    (B kappa epsilon : ℝ) (N : ℕ) (z tau : ℝ) (policy : List ℕ → Bool) :
    compiledSmoothTailPP B kappa epsilon N z tau policy =
      compiledSmoothVonMangoldtTailPP B kappa epsilon N z tau policy -
        compiledSmoothProperPowerTailPP B kappa epsilon N z tau policy := by
  rw [compiledSmoothTailPP, primeProductSignedError_singleton_eq,
    compiledSmoothVonMangoldtTailPP, compiledSmoothProperPowerTailPP,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← mul_sub, ← finitePrimitiveDiscrepancy_sub,
    finitePrimitiveDiscrepancy_eq_sum, finitePrimitiveDiscrepancy_eq_sum,
    chenPrimePrefix, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [← singletonSmoothPrimeWeight_eq]
  by_cases hp : n.Prime <;> simp [hp]

/-- The literal contribution of the centre to the proper-power residual. -/
def compiledSmoothProperPowerCentrePP (B kappa epsilon : ℝ) (N : ℕ) (z tau : ℝ)
    (policy : List ℕ → Bool) : ℝ :=
  ∑ q ∈ compiledTailModuli B epsilon N z tau policy,
    P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
      (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q *
      finitePrimitiveDiscrepancy {N} (singletonSmoothProperPowerWeight kappa N) N q

/-- Exact separation of the unique centre from the proper-power
complete-product difference. -/
theorem compiledSmoothProperPowerTailPP_eq_centre_add_noncentre
    (B kappa epsilon : ℝ) (N : ℕ) (z tau : ℝ) (policy : List ℕ → Bool) :
    compiledSmoothProperPowerTailPP B kappa epsilon N z tau policy =
      compiledSmoothProperPowerCentrePP B kappa epsilon N z tau policy +
        ∑ q ∈ compiledTailModuli B epsilon N z tau policy,
          P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
            (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q *
          finitePrimitiveDiscrepancy ((Finset.range (2 * N + 1)).erase N)
            (singletonSmoothProperPowerWeight kappa N) N q := by
  rw [compiledSmoothProperPowerTailPP, compiledSmoothProperPowerCentrePP, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← mul_add]
  congr 1
  simp only [finitePrimitiveDiscrepancy_eq_sum, Finset.sum_singleton]
  have h := (Finset.sum_erase_add (Finset.range (2 * N + 1))
    (fun m : ℕ =>
      (if Nat.ModEq q m N then singletonSmoothProperPowerWeight kappa N m else 0) -
        (if Nat.Coprime m q then singletonSmoothProperPowerWeight kappa N m else 0) /
          (Nat.totient q : ℝ))
    (Finset.mem_range.mpr (by omega : N < 2 * N + 1))).symm
  exact h.trans (add_comm _ _)

/-- The centre costs at most the size of the genuinely active physical
modulus support. -/
theorem abs_compiledSmoothProperPowerCentrePP_le
    (B kappa epsilon : ℝ) (N : ℕ) (z tau : ℝ) (policy : List ℕ → Bool)
    (hlevel : ∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
      (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q ≠ 0 →
        (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) :
    |compiledSmoothProperPowerCentrePP B kappa epsilon N z tau policy| ≤
      (N : ℝ) ^ (299 / 500 : ℝ) := by
  let Q := compiledTailModuli B epsilon N z tau policy
  let w := singletonSmoothProperPowerWeight kappa N
  let rho := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
    (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N)
  let X := (N : ℝ) ^ (299 / 500 : ℝ)
  have hq (q : ℕ) (hqQ : q ∈ Q) : 0 < q ∧ (q : ℝ) ≤ X := by
    obtain ⟨ht, hn⟩ := Finset.mem_filter.mp hqQ
    exact ⟨Nat.pos_of_ne_zero (compiled_support_squarefree N (commonCap N)
      (commonPresieve epsilon N) z (Finset.mem_filter.mp ht).1).ne_zero,
      (hlevel q hn).le⟩
  have hQ : Q ⊆ Finset.Icc 1 (Nat.floor X) := by
    intro q hqQ
    exact Finset.mem_Icc.mpr ⟨(hq q hqQ).1, Nat.le_floor (hq q hqQ).2⟩
  have hX : 0 ≤ X := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hcard : (Q.card : ℝ) ≤ X := by
    have hc := Finset.card_le_card hQ
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hX)
  have hw := singletonSmoothProperPowerWeight_mem_Icc kappa N N
  have hm (q : ℕ) (hqQ : q ∈ Q) :
      |finitePrimitiveDiscrepancy {N} w N q| ≤ 1 := by
    simp only [finitePrimitiveDiscrepancy_eq_sum, Finset.sum_singleton, Nat.ModEq.refl, if_pos]
    by_cases hc : Nat.Coprime N q
    · rw [if_pos hc]
      have hphi : (1 : ℝ) ≤ q.totient := by
        exact_mod_cast (Nat.totient_pos.mpr (hq q hqQ).1)
      have hd : w N / (q.totient : ℝ) ≤ w N := div_le_self hw.1 hphi
      rw [abs_of_nonneg (sub_nonneg.mpr hd)]
      exact (sub_le_self _ (div_nonneg hw.1 (Nat.cast_nonneg _))).trans hw.2
    · rw [if_neg hc, zero_div, sub_zero, abs_of_nonneg hw.1]
      exact hw.2
  change |∑ q ∈ Q, rho q * finitePrimitiveDiscrepancy {N} w N q| ≤ X
  calc
    _ ≤ ∑ q ∈ Q, |rho q * finitePrimitiveDiscrepancy {N} w N q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ Q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro q hqQ
      rw [abs_mul]
      exact (mul_le_mul (P2LowerFiniteCellBetaCompiler.rho_abs_le_one policy N (commonCap N)
        (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q) (hm q hqQ)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (Q.card : ℝ) := by simp
    _ ≤ X := hcard

/-- One normalized centre budget for the actual first and restored
second starts, with the common beta coefficient and the 3 + 1 weights. -/
theorem eventually_sourceBank_restored_starts_properPowerCentre_normalized
    (kappa eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (Sa Sh : CompactStart) (ma mh : ℕ)
        (Ta : BranchTable ma) (bank : CandidateBank mh)
        (buffer : ℚ) (B rho epsilon tau : ℝ),
        0 ≤ rho → rho ≤ 1 / 2500 → 0 < epsilon → epsilon < 1 / 10000 →
          0 < tau → tau ≤ ordinaryNu * epsilon ^ 2 / 10000 →
          let ra := retainEven (compactPlan Sa Ta rho) (Sa.epsilon : ℝ)
            (startCutoff Sa.start : ℝ) (baselineCap rho) N
          let rh := sourceBankRestoredPolicy Sh bank buffer rho N
          |3 * compiledSmoothProperPowerCentrePP B kappa epsilon N (cutoffA N) tau ra +
              compiledSmoothProperPowerCentrePP B kappa epsilon N (cutoffH N) tau rh| ≤
            eta * singularNormalization N := by
  filter_upwards [eventually_powerLog_le_singularNormalization 1 (299 / 500) 0
      (by norm_num) (eta / 4) (by positivity), eventually_ge_atTop (2 : ℕ)] with N hpay hN
  intro Sa Sh ma mh Ta bank buffer B rho epsilon tau hr hrMax he heMax ht htMax
  let ra := retainEven (compactPlan Sa Ta rho) (Sa.epsilon : ℝ)
    (startCutoff Sa.start : ℝ) (baselineCap rho) N
  let rh := sourceBankRestoredPolicy Sh bank buffer rho N
  have hbase : baselineCap rho ≤ topCap := by
    norm_num [baselineCap, topCap]
    linarith
  have hmA : 2 * (417 / 5000 : ℝ) < baselineCap rho := by
    norm_num [baselineCap]
    linarith
  have hpow : (N : ℝ) ^ (299 / 500 : ℝ) ≤ (eta / 4) * singularNormalization N := by
    simpa only [one_mul, pow_zero, mul_one] using hpay
  have hA := (abs_compiledSmoothProperPowerCentrePP_le B kappa epsilon N (cutoffA N) tau ra (by
    intro q hq
    exact common_rounded_physical_modulus_lt_theta Sa Ta rho hN
      epsilon (417 / 5000) tau he heMax ht htMax hmA hbase hq)).trans hpow
  have hH := (abs_compiledSmoothProperPowerCentrePP_le B kappa epsilon N (cutoffH N) tau rh (by
    intro q hq
    exact sourceBank_restored_physical_modulus_lt_theta Sh bank buffer rho
      hr hrMax hN epsilon tau he heMax ht htMax hq)).trans hpow
  change |3 * compiledSmoothProperPowerCentrePP B kappa epsilon N (cutoffA N) tau ra +
      compiledSmoothProperPowerCentrePP B kappa epsilon N (cutoffH N) tau rh| ≤ _
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hA).1, (abs_le.mp hH).1]
  · linarith only [(abs_le.mp hA).2, (abs_le.mp hH).2]

end
end ImbalancedChen.P5OriginalStartsSmoothTail
