import ImbalancedChen.P5OriginalStartsSingletonMangoldtReduction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log

/-!
The off-centre proper-prime-power correction for the concrete starts
tail. Every nonzero complete difference is paid by its own divisors.
The primitive coprime mean keeps the same signed physical coefficient.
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
open P5OriginalStartsClassicalTail P5OriginalPrimeEndpoint

private theorem properPowerCount_le (Y : ℕ) :
    ((Finset.range (Y + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤
      Nat.sqrt Y * Nat.log 2 Y := by
  let A := (Finset.Icc 1 (Nat.sqrt Y)).product (Finset.Icc 2 (Nat.log 2 Y))
  have hsub : ((Finset.range (Y + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)) ⊆
      A.image (fun a : ℕ × ℕ => a.1 ^ a.2) := by
    intro n hn
    obtain ⟨hnY, hpp, hnp⟩ := Finset.mem_filter.mp hn
    have hnY' := Nat.le_of_lt_succ (Finset.mem_range.mp hnY)
    obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hj1 : j ≠ 1 := by
      rintro rfl
      exact hnp (by simpa only [pow_one] using hp)
    have hj2 : 2 ≤ j := by omega
    have hsqrt : p ≤ Nat.sqrt Y :=
      Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hp.pos hj2).trans hnY')
    have hlog : j ≤ Nat.log 2 Y :=
      Nat.le_log_of_pow_le Nat.one_lt_two ((Nat.pow_le_pow_left hp.two_le j).trans hnY')
    exact Finset.mem_image.mpr ⟨(p, j),
      Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hsqrt⟩,
          Finset.mem_Icc.mpr ⟨hj2, hlog⟩⟩, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  dsimp only [A]
  rw [Finset.product_eq_sprod, Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem properPowerCount_twoMul_le (N : ℕ) (hN : 2 ≤ N) :
    (((Finset.range (2 * N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) ≤
      (4 / Real.log 2) * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hsqrt : (Nat.sqrt (2 * N) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ Real.sqrt ((2 * N : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
      _ = Real.sqrt (2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Real.sqrt_le_iff).mpr (by norm_num)) (Real.rpow_nonneg hNpos.le _)
  have hpow : (2 : ℝ) ^ Nat.log 2 (2 * N) ≤ (2 : ℝ) * N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * N ≠ 0)
  have hl := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
  rw [Real.log_pow, Real.log_mul (by norm_num) hNpos.ne'] at hl
  have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hN2
  have hlog : (Nat.log 2 (2 * N) : ℝ) ≤ (2 / Real.log 2) * Real.log (N : ℝ) := by
    calc
      _ ≤ (2 * Real.log (N : ℝ)) / Real.log 2 := by
        apply (le_div_iff₀ hlog2).mpr
        linarith only [hl, hle]
      _ = _ := by ring
  have hc : (((Finset.range (2 * N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ)
      ≤ (Nat.sqrt (2 * N) : ℝ) * (Nat.log 2 (2 * N) : ℝ) := by
    exact_mod_cast properPowerCount_le (2 * N)
  calc
    _ ≤ _ := hc
    _ ≤ (2 * (N : ℝ) ^ (1 / 2 : ℝ)) * ((2 / Real.log 2) * Real.log (N : ℝ)) :=
      mul_le_mul hsqrt hlog (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

/-- Proper-prime-power deletion on the actual smoothed singleton tail.
The eventual threshold is uniform in the genuine policy, full modulus
carrier, beta and mesh. The level premise is discharged for both actual
starts in the theorem below. -/
theorem eventually_compiledSmoothTail_sub_vonMangoldt_normalized
    (kappa eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (B epsilon z tau : ℝ) (policy : List ℕ → Bool),
        (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
          (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q ≠ 0 →
            (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)) →
        |compiledSmoothTailPP B kappa epsilon N z tau policy -
          compiledSmoothVonMangoldtTailPP B kappa epsilon N z tau policy| ≤
          eta * singularNormalization N := by
  obtain ⟨Ctau, hCtau, htau⟩ := Part3.M001.divisor_pow_subpower 1
    (show (0 : ℝ) < 1 / 4 by norm_num)
  let C : ℝ := 4 / Real.log 2
  let D : ℝ := Ctau * (2 : ℝ) ^ (1 / 4 : ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_one_le_nat_log,
    eventually_powerLog_le_singularNormalization (C * D) (3 / 4) 1
      (by norm_num) (eta / 3) (by positivity),
    eventually_powerLog_le_singularNormalization (8 * C) (1 / 2) 2
      (by norm_num) (eta / 3) (by positivity),
    eventually_powerLog_le_singularNormalization 1 (299 / 500) 0
      (by norm_num) (eta / 3) (by positivity)] with N hN hlog hA hM hC
  intro B epsilon z tau policy hlevel
  let Q := compiledTailModuli B epsilon N z tau policy
  let rho := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
    (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N)
  let U := (Finset.range (2 * N + 1)).erase N
  let S := U.filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  let w : ℕ → ℝ := fun n =>
    if IsPrimePow n ∧ ¬ n.Prime then singletonSmoothMangoldtWeight kappa N n else 0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  have hS : S ⊆ U := Finset.filter_subset _ _
  have hgeom (n : ℕ) (hn : n ∈ S) : n ≠ N ∧ n ≤ 2 * N :=
    ⟨(Finset.mem_erase.mp (hS hn)).1,
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp (hS hn)).2)⟩
  have hcard : (S.card : ℝ) ≤ C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) := by
    apply le_trans _ (properPowerCount_twoMul_le N hN)
    exact_mod_cast Finset.card_le_card (show S ⊆
        (Finset.range (2 * N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) from by
      intro n hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hgeom n hn).2),
        (Finset.mem_filter.mp hn).2⟩)
  have hw (n : ℕ) (hn : n ∈ S) : |w n| ≤ 1 := by
    have hp := (Finset.mem_filter.mp hn).2
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hp.1.one_lt)
    have hm0 : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg hln.le
    have hm1 : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
      (div_le_one hln).mpr ArithmeticFunction.vonMangoldt_le_log
    have hf := singletonSmoothProfile_bounds kappa N n
    change |if IsPrimePow n ∧ ¬ n.Prime then singletonSmoothMangoldtWeight kappa N n else 0| ≤ 1
    rw [if_pos hp, singletonSmoothMangoldtWeight, singletonSmoothWeight,
      abs_of_nonneg (mul_nonneg hf.1 hm0)]
    exact (mul_le_mul hf.2 hm1 hm0 zero_le_one).trans_eq (one_mul _)
  have hq (q : ℕ) (hqQ : q ∈ Q) : 1 ≤ q ∧ q ≤ N := by
    obtain ⟨ht, hn⟩ := Finset.mem_filter.mp hqQ
    have hpow : (N : ℝ) ^ (299 / 500 : ℝ) ≤ N := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1
        (show (299 / 500 : ℝ) ≤ 1 by norm_num)
    exact ⟨Nat.pos_of_ne_zero (compiled_support_squarefree N (commonCap N)
      (commonPresieve epsilon N) z (Finset.mem_filter.mp ht).1).ne_zero,
      Nat.cast_le.mp ((hlevel q hn).le.trans hpow)⟩
  have hQ : Q ⊆ Finset.Icc 1 N := fun q hqQ => Finset.mem_Icc.mpr (hq q hqQ)
  have hR (q : ℕ) (_hqQ : q ∈ Q) : |rho q| ≤ 1 :=
    P2LowerFiniteCellBetaCompiler.rho_abs_le_one policy N (commonCap N)
      (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q
  have hcollapse (q : ℕ) : finitePrimitiveDiscrepancy U w N q =
      finitePrimitiveDiscrepancy S w N q := by
    apply finitePrimitiveDiscrepancy_eq_of_subset S U w N q hS
    intro n hn hnS
    have hp : ¬ (IsPrimePow n ∧ ¬n.Prime) :=
      fun hp => hnS (Finset.mem_filter.mpr ⟨hn, hp⟩)
    exact if_neg hp
  have hdist (n : ℕ) (hn : n ∈ S) :
      ((distance N n).divisors.card : ℝ) ≤ D * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hpos := distance_pos (hgeom n hn).1
    have hdN : distance N n ≤ 2 * N := by
      have hh := (hgeom n hn).2
      unfold distance
      split_ifs <;> omega
    have hb := htau (distance N n) hpos
    rw [pow_one] at hb
    calc
      _ ≤ Ctau * (distance N n : ℝ) ^ (1 / 4 : ℝ) := hb
      _ ≤ Ctau * ((2 : ℝ) * N) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hdN) (by norm_num))
          hCtau.le
      _ = _ := by rw [Real.mul_rpow (by norm_num) hNpos.le]; simp only [D]; ring
  have hAP :
      |∑ q ∈ Q, rho q * finiteCongruenceMass S w N q| ≤
        (S.card : ℝ) * (D * (N : ℝ) ^ (1 / 4 : ℝ)) := by
    have hswap : (∑ q ∈ Q, rho q * finiteCongruenceMass S w N q) =
        ∑ n ∈ S, w n * ∑ q ∈ Q with Nat.ModEq q n N, rho q := by
      simp only [finiteCongruenceMass, Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : Nat.ModEq q n N <;> simp [h, mul_comm]
    rw [hswap]
    calc
      _ ≤ ∑ n ∈ S, |w n * ∑ q ∈ Q with Nat.ModEq q n N, rho q| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ S, D * (N : ℝ) ^ (1 / 4 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [abs_mul]
        calc
          _ ≤ 1 * ∑ q ∈ Q with Nat.ModEq q n N, |rho q| :=
            mul_le_mul (hw n hn) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
          _ ≤ _ := by
            rw [one_mul]
            exact (sum_abs_rho_congruence_le_divisors Q rho N n (hgeom n hn).1 hR).trans
              (hdist n hn)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hmeanMass : (∑ q ∈ Q, |rho q| / (Nat.totient q : ℝ)) ≤ 8 * Real.log (N : ℝ) := by
    have hpay := sum_reciprocal_totient_subset_le_log Q N hQ
    rw [max_eq_right hN1] at hpay
    calc
      _ ≤ ∑ q ∈ Q, 1 / (Nat.totient q : ℝ) := Finset.sum_le_sum fun q hqQ =>
        div_le_div_of_nonneg_right (hR q hqQ) (Nat.cast_nonneg _)
      _ ≤ 4 * (1 + Real.log (N : ℝ)) := hpay
      _ ≤ _ := by linarith only [hlog]
  have hmean : |∑ q ∈ Q, rho q * (finiteCoprimeMass S w q / (Nat.totient q : ℝ))| ≤
      (S.card : ℝ) * (8 * Real.log (N : ℝ)) :=
    (abs_signed_coprime_mean_le S Q rho w hw).trans
      (mul_le_mul_of_nonneg_left hmeanMass (Nat.cast_nonneg _))
  have hA' : |∑ q ∈ Q, rho q * finiteCongruenceMass S w N q| ≤
      (eta / 3) * singularNormalization N := by
    refine hAP.trans ((mul_le_mul_of_nonneg_right hcard (by dsimp [D]; positivity)).trans ?_)
    calc
      _ = (C * D) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) *
          Real.log (N : ℝ) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hNpos, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
        simpa only [pow_one] using hA
  have hM' : |∑ q ∈ Q, rho q * (finiteCoprimeMass S w q / (Nat.totient q : ℝ))| ≤
      (eta / 3) * singularNormalization N := by
    refine hmean.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_)
    calc
      _ = (8 * C) * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) ^ 2 := by ring
      _ ≤ _ := hM
  have hOff : |∑ q ∈ Q, rho q * finitePrimitiveDiscrepancy U w N q| ≤
      (eta / 3) * singularNormalization N + (eta / 3) * singularNormalization N := by
    simp_rw [hcollapse]
    simp only [finitePrimitiveDiscrepancy, mul_sub, Finset.sum_sub_distrib]
    exact (abs_sub _ _).trans (add_le_add hA' hM')
  have hCentre :
      |compiledSmoothProperPowerCentrePP B kappa epsilon N z tau policy| ≤
        (eta / 3) * singularNormalization N :=
    (abs_compiledSmoothProperPowerCentrePP_le B kappa epsilon N z tau policy
      hlevel).trans (by simpa only [one_mul, pow_zero, mul_one] using hC)
  have he := compiledSmoothProperPowerTailPP_eq_centre_add_noncentre
    B kappa epsilon N z tau policy
  change compiledSmoothProperPowerTailPP B kappa epsilon N z tau policy =
    compiledSmoothProperPowerCentrePP B kappa epsilon N z tau policy +
      ∑ q ∈ Q, rho q * finitePrimitiveDiscrepancy U w N q at he
  rw [compiledSmoothTailPP_eq_vonMangoldt_sub_properPower, sub_sub_cancel_left, abs_neg, he]
  exact (abs_add_le _ _).trans (by linarith only [hCentre, hOff])

/-- Proper-power deletion is paid for the actual paired starts, preserving
the original rounded rho, both cutoff families and the 3 + 1 weights. -/
theorem eventually_sourceBank_restored_starts_smoothTail_sub_vonMangoldt_normalized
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
          |(3 * compiledSmoothTailPP B kappa epsilon N (cutoffA N) tau ra +
              compiledSmoothTailPP B kappa epsilon N (cutoffH N) tau rh) -
            (3 * compiledSmoothVonMangoldtTailPP B kappa epsilon N (cutoffA N) tau ra +
              compiledSmoothVonMangoldtTailPP B kappa epsilon N (cutoffH N) tau rh)| ≤
            eta * singularNormalization N := by
  filter_upwards [eventually_compiledSmoothTail_sub_vonMangoldt_normalized
    kappa (eta / 4) (by positivity), eventually_ge_atTop (2 : ℕ)] with N hpay hN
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
  have hA := hpay B epsilon (cutoffA N) tau ra (by
    intro q hq
    exact common_rounded_physical_modulus_lt_theta Sa Ta rho hN
      epsilon (417 / 5000) tau he heMax ht htMax hmA hbase hq)
  have hH := hpay B epsilon (cutoffH N) tau rh (by
    intro q hq
    exact sourceBank_restored_physical_modulus_lt_theta Sh bank buffer rho
      hr hrMax hN epsilon tau he heMax ht htMax hq)
  change |(3 * compiledSmoothTailPP B kappa epsilon N (cutoffA N) tau ra +
      compiledSmoothTailPP B kappa epsilon N (cutoffH N) tau rh) -
    (3 * compiledSmoothVonMangoldtTailPP B kappa epsilon N (cutoffA N) tau ra +
      compiledSmoothVonMangoldtTailPP B kappa epsilon N (cutoffH N) tau rh)| ≤ _
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hA).1, (abs_le.mp hH).1]
  · linarith only [(abs_le.mp hA).2, (abs_le.mp hH).2]

end
end ImbalancedChen.P5OriginalStartsSmoothTail
