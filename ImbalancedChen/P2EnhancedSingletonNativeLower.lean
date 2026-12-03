import ImbalancedChen.ActualRosserResidualDensity
import ImbalancedChen.CurrentChenInitialSource
import MathlibNt.Wu2008DoubleSieve.CanonicalLowerDensity

/-!
The actual lower coefficient at the strict real child level. Its prime
sum, reciprocal-totient main term and signed AP remainder use the same
mask and coefficient for every inserted singleton.
-/

namespace ImbalancedChen.P2EnhancedSingletonNativeLower

noncomputable section

open Finset Set Wu2008DoubleSieve
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open scoped Classical

/-- The signed remainder on the original prime sequence at the full modulus. -/
def nativeRemainder (N d cap : ℕ) (z R : ℝ) : ℝ :=
  ∑ k ∈ actualSmallRosserSupport (d * N) cap z,
    actualSmallRosserMinus (d * N) cap z R k * primeAPError N (d * k) N

def atomTheta (N d : ℕ) (R : ℝ) : ℝ :=
  4 * logarithmicIntegral N * wuSingularSeries (d * N) /
    ((Nat.totient d : ℝ) * Real.log R)

theorem coprime_native_iff {M cap n : ℕ} {z : ℝ} (hcap : z ≤ (cap : ℝ)) :
    (actualSmallPrimeProduct M cap z).Coprime n ↔ Sifted M n z := by
  unfold actualSmallPrimeProduct Sifted
  rw [Nat.coprime_prod_left_iff]
  constructor
  · intro h q hq hqM hqz
    exact hq.coprime_iff_not_dvd.mp
      (h q (mem_actualSmallPrimeFinset_iff_of_cutoff_le_cap hcap |>.mpr
        ⟨hq, hq.coprime_iff_not_dvd.mp hqM, hqz⟩))
  · intro h q hq
    obtain ⟨hq, hqM, hqz⟩ := (mem_actualSmallPrimeFinset_iff_of_cutoff_le_cap hcap).mp hq
    exact hq.coprime_iff_not_dvd.mpr (h q hq (hq.coprime_iff_not_dvd.mpr hqM) hqz)

/-- The physical divisor sum over the original prime labels has exactly the
reciprocal-totient main term and the signed error on complete moduli. -/
theorem physicalPrimeSum_eq_density_add_remainder (N d : ℕ)
    (S : Finset ℕ) (beta : ℕ → ℝ) (hcop : ∀ k ∈ S, d.Coprime k) :
    (∑ p ∈ goldbachDivisible N d, physicalDivisorSum S beta ((N - p) / d)) =
      logarithmicIntegral N / (Nat.totient d : ℝ) * physicalDensitySum S beta +
        ∑ k ∈ S, beta k * primeAPError N (d * k) N := by
  have hsum :
      (∑ p ∈ goldbachDivisible N d, physicalDivisorSum S beta ((N - p) / d)) =
        ∑ k ∈ S, beta k *
          ((MathlibNt.SieveTheory.BombieriVinogradov.primesInAP N (d * k) N : ℕ) : ℝ) := by
    unfold physicalDivisorSum
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    rw [← sum_filter]
    have hfilter : (goldbachDivisible N d).filter (fun p => k ∣ (N - p) / d) =
        (goldbachDivisible N d).filter (fun p => k ∣ N - p) := by
      apply filter_congr
      intro p hp
      have hdiv := (mem_filter.mp hp).2.2
      exact (Nat.dvd_div_iff_mul_dvd hdiv).trans
        ⟨(dvd_mul_left k d).trans,
          fun h => (hcop k hk).mul_dvd_of_dvd_of_dvd hdiv h⟩
    rw [hfilter]
    simp only [sum_const, nsmul_eq_mul]
    rw [show ((goldbachDivisible N d).filter (fun p => k ∣ N - p)).card =
        sourceSequenceCount N d k from rfl, sourceSequenceCount_eq_AP N (hcop k hk), mul_comm]
  have hdecomp :
      (∑ k ∈ S, beta k *
          ((MathlibNt.SieveTheory.BombieriVinogradov.primesInAP N (d * k) N : ℕ) : ℝ)) =
        logarithmicIntegral N / (Nat.totient d : ℝ) *
          physicalDensitySum S beta + (∑ k ∈ S, beta k * primeAPError N (d * k) N) := by
    simp only [physicalDensitySum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    unfold primeAPError
    rw [Nat.totient_mul (hcop k hk), Nat.cast_mul]
    ring
  exact hsum.trans hdecomp

theorem sieveCount_eq_prime_indicator_sum (N d : ℕ) (z : ℝ) :
    (sieveCount N d (d * N) z : ℝ) =
      ∑ p ∈ goldbachDivisible N d, if Sifted (d * N) ((N - p) / d) z then (1 : ℝ) else 0 := by
  have hcar : (goldbachDivisible N d).filter (fun p => Sifted (d*N) ((N-p)/d) z) =
      sieveCarrier N d (d*N) z := by
    ext p
    simp only [goldbachDivisible, sieveCarrier, mem_filter, and_assoc]
  rw [← sum_filter, hcar]
  simp [sieveCount]

/-- A lower physical coefficient on the same quotient sequence has its
exact reciprocal-totient density and signed error on complete moduli. -/
theorem physical_density_add_remainder_le_sieveCount (N d : ℕ) (z : ℝ)
    (S : Finset ℕ) (beta : ℕ → ℝ) (hcop : ∀ k ∈ S, d.Coprime k)
    (hweight : ∀ n : ℕ, physicalDivisorSum S beta n ≤ (if Sifted (d * N) n z then 1 else 0)) :
    logarithmicIntegral N / (Nat.totient d : ℝ) * physicalDensitySum S beta +
      (∑ k ∈ S, beta k * primeAPError N (d * k) N) ≤ (sieveCount N d (d * N) z : ℝ) := by
  rw [← physicalPrimeSum_eq_density_add_remainder N d S beta hcop, sieveCount_eq_prime_indicator_sum]
  exact sum_le_sum fun p _ => hweight ((N - p) / d)

/-- The exact finite lower sieve, including its genuine signed AP error. -/
theorem native_density_add_remainder_le_sieveCount (N d cap : ℕ) (z R : ℝ)
    (hcap : z ≤ (cap : ℝ)) (hR : 1 < R) (hzR : z ≤ R) :
    logarithmicIntegral N / (Nat.totient d : ℝ) *
      actualSmallRosserMinusDensity (d * N) cap z R + nativeRemainder N d cap z R ≤
      (sieveCount N d (d * N) z : ℝ) := by
  let S := actualSmallRosserSupport (d * N) cap z
  let beta := actualSmallRosserMinus (d * N) cap z R
  apply physical_density_add_remainder_le_sieveCount N d z S beta
  · intro k hk
    exact ((actualSmallRosserSupport_coprime_target (d * N) cap z hk).of_dvd_right
      (dvd_mul_right d N)).symm
  · intro n
    rw [← coprime_native_iff hcap]
    have h := (actualSmallRosser_sandwich_nat (d * N) cap z R hR hzR n).1
    unfold supportedDivisorSum at h
    rw [sum_filter] at h
    by_cases hc : (actualSmallPrimeProduct (d * N) cap z).Coprime n
    · simpa only [S, beta, physicalDivisorSum, if_pos hc] using h
    · simpa only [S, beta, physicalDivisorSum, if_neg hc] using h

/-- A nonzero literal native coefficient gives a strict full modulus. -/
theorem active_native_modulus_lt {N d cap k : ℕ} {z Q : ℝ} (hd : 0 < d)
    (hk : actualSmallRosserMinus (d * N) cap z (Q / (d : ℝ)) k ≠ 0) :
    ((d * k : ℕ) : ℝ) < Q := by
  have h := (actualSmallRosserMinus_active hk).2.1
  rw [Nat.cast_mul, mul_comm]
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hd)).mp h

/-- Uniform lower density at the real child level, for all later selected
moduli. The ordinary coefficient is the original log(s-1) branch. -/
theorem native_density_firstInterval {eta epsilon : ℝ} (heta : 0 < eta)
    (heps : 0 < epsilon) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ N d cap : ℕ, T ≤ N → Even N → 0 < d → d ≤ N →
      ∀ z R s : ℝ, (N : ℝ) ^ eta ≤ z → z ≤ (cap : ℝ) → 1 < R → R ≤ N →
      s = Real.log R / Real.log z → 2 ≤ s → s ≤ 4 →
      (Real.log (s - 1) - epsilon) * (4 * wuSingularSeries (d * N) / Real.log R) ≤
        actualSmallRosserMinusDensity (d * N) cap z R := by
  let K : Set (ℝ × ℝ) := Set.Icc (eta / 2) 1 ×ˢ Set.Icc 2 4
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hparams : ∀ x ∈ K, 0 < x.1 ∧ 2 ≤ x.2 := by
    intro x hx
    exact ⟨(half_pos heta).trans_le hx.1.1, hx.2.1⟩
  obtain ⟨T, hT, hbound⟩ := exists_actualSmallRosserMinusDensity_compact_normalized_threshold
    K hK hparams (4 * epsilon) (by positivity)
  refine ⟨T, hT, ?_⟩
  intro N d cap hNT he hd hdN z R s hz hcap hR hRN hs hs2 hs4
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 := zero_lt_one.trans hN1
  let M := d * N
  have hNM : N ≤ M := by dsimp [M]; exact Nat.le_mul_of_pos_left _ hd
  have hM1 : (1 : ℝ) < M := hN1.trans_le (by exact_mod_cast hNM)
  have hM0 := zero_lt_one.trans hM1
  have hlogM := Real.log_pos hM1
  have hlogR := Real.log_pos hR
  have hz1 := (Real.one_lt_rpow hN1 heta).trans_le hz
  have hlogz := Real.log_pos hz1
  have hlogzR : Real.log z ≤ Real.log R := by
    have h := (le_div_iff₀ hlogz).mp (show 1 ≤ Real.log R / Real.log z by linarith [hs])
    simpa only [one_mul] using h
  have hlogRM : Real.log R ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by linarith) (hRN.trans (by exact_mod_cast hNM))
  let u := Real.log z / Real.log (M : ℝ)
  have hu : 0 < u := div_pos hlogz hlogM
  have hu1 : u ≤ 1 := (div_le_one hlogM).mpr (hlogzR.trans hlogRM)
  have hM2 : (M : ℝ) ≤ (N : ℝ) ^ 2 := by
    dsimp only [M]
    rw [Nat.cast_mul, pow_two]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdN) hN0.le
  have hlogM2 := Real.log_le_log hM0 hM2
  rw [Real.log_pow] at hlogM2
  norm_num at hlogM2
  have hlogcut := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hz
  rw [Real.log_rpow hN0] at hlogcut
  have huη : eta / 2 ≤ u := by
    apply (le_div_iff₀ hlogM).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlogM2 heta.le]
  have huPow : (M : ℝ) ^ u = z := by
    dsimp only [u]
    rw [Real.rpow_def_of_pos hM0, mul_div_cancel₀ _ hlogM.ne',
      Real.exp_log (zero_lt_one.trans hz1)]
  have hsu : s * u = Real.log R / Real.log (M : ℝ) := by
    rw [hs]
    dsimp only [u]
    field_simp [hlogz.ne', hlogM.ne']
  have hRPow : (M : ℝ) ^ (s * u) = R := by
    rw [hsu, Real.rpow_def_of_pos hM0, mul_div_cancel₀ _ hlogM.ne',
      Real.exp_log (zero_lt_one.trans hR)]
  have h := hbound M (hNT.trans hNM) (he.mul_left d) (u,s) ⟨⟨huη,hu1⟩,⟨hs2,hs4⟩⟩ cap
    (huPow ▸ hcap)
  simp only [huPow, hRPow] at h
  have hMnat : 0 < M := Nat.mul_pos hd (by omega)
  have hC : 0 < wuSingularSeries M := wuSingularSeries_pos _ hMnat
  have hCs : singularSeries M = wuSingularSeries M := by
    rw [currentChen_singularSeries_eq_liuSingularSeries, wuSingularSeries_eq_liu _ hMnat]
  rw [hCs, suzukiContinuousLowerFactor_eq_jr1965f_firstInterval hs2 hs4,
    jr1965f_eq_log_firstInterval hs2 hs4] at h
  have hmain :
      (2 * Real.exp (-Real.eulerMascheroniConstant) / u) *
        (2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1) / s) =
      4 * Real.log (s - 1) * Real.log (M : ℝ) / Real.log R := by
    rw [Real.exp_neg]
    have hes := Real.exp_pos Real.eulerMascheroniConstant
    have hspos : 0 < s := by linarith
    calc
      _ = 4 * Real.log (s - 1) / (s * u) := by
        field_simp [hes.ne', hspos.ne', hu.ne']
        ring
      _ = _ := by
        rw [hsu]
        field_simp [hlogM.ne', hlogR.ne']
  rw [hmain] at h
  have hm := (abs_lt.mp h).1.le
  have hNfac : 1 ≤ Real.log (M : ℝ) / Real.log R := (one_le_div hlogR).mpr hlogRM
  have hbudget : 4 * epsilon ≤ 4 * epsilon * (Real.log (M : ℝ) / Real.log R) :=
    le_mul_of_one_le_right (by positivity) hNfac
  have hbound' :
      (Real.log (s - 1) - epsilon) * (4 * Real.log (M : ℝ) / Real.log R) ≤
        actualSmallRosserMinusDensity M cap z R * Real.log (M : ℝ) / wuSingularSeries M := by
    calc
      _ = 4 * Real.log (s - 1) * Real.log (M : ℝ) / Real.log R -
            4 * epsilon * (Real.log (M : ℝ) / Real.log R) := by ring
      _ ≤ 4 * Real.log (s - 1) * Real.log (M : ℝ) / Real.log R - 4 * epsilon :=
        sub_le_sub_left hbudget _
      _ ≤ _ := by linarith
  have hfin := mul_le_mul_of_nonneg_right hbound'
    (show 0 ≤ wuSingularSeries M / Real.log (M : ℝ) by positivity)
  change (Real.log (s - 1) - epsilon) * (4 * wuSingularSeries M / Real.log R) ≤ _
  calc
    _ = ((Real.log (s - 1) - epsilon) * (4 * Real.log (M : ℝ) / Real.log R)) *
        (wuSingularSeries M / Real.log (M : ℝ)) := by field_simp [hlogM.ne']
    _ ≤ _ := hfin
    _ = actualSmallRosserMinusDensity M cap z R := by field_simp [hlogM.ne', hC.ne']

/-- The normalized ordinary lower estimate on the actual strict child,
with the signed remainder left at the exact real level. -/
theorem native_log_lower {eta epsilon : ℝ} (heta : 0 < eta) (heps : 0 < epsilon) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ N d cap : ℕ, T ≤ N → Even N → 0 < d → d ≤ N →
      ∀ z R s : ℝ, (N : ℝ) ^ eta ≤ z → z ≤ (cap : ℝ) → 1 < R → R ≤ N →
      s = Real.log R / Real.log z → 2 ≤ s → s ≤ 4 →
      (Real.log (s - 1) - epsilon) * atomTheta N d R + nativeRemainder N d cap z R ≤
        (sieveCount N d (d * N) z : ℝ) := by
  obtain ⟨T, hT, h⟩ := native_density_firstInterval heta heps
  refine ⟨T, hT, ?_⟩
  intro N d cap hNT he hd hdN z R s hz hcap hR hRN hs hs2 hs4
  have hN2 := hT.trans hNT
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 (by norm_num)
      (by exact_mod_cast hN2)
  have hden := mul_le_mul_of_nonneg_left (h N d cap hNT he hd hdN z R s hz hcap hR hRN hs hs2 hs4)
    (div_nonneg hli (Nat.cast_nonneg (Nat.totient d)))
  have hz1 := (Real.one_lt_rpow (by exact_mod_cast (show 1 < N by omega)) heta).trans_le hz
  have hlz := Real.log_pos hz1
  have hzR : z ≤ R := (Real.log_le_log_iff (by linarith) (by linarith)).mp (by
    have h1 : 1 ≤ Real.log R / Real.log z := by linarith
    simpa only [one_mul] using (le_div_iff₀ hlz).mp h1)
  have hfinite := native_density_add_remainder_le_sieveCount N d cap z R hcap hR hzR
  apply le_trans (add_le_add _ le_rfl) hfinite
  convert hden using 1
  unfold atomTheta
  ring

end
end ImbalancedChen.P2EnhancedSingletonNativeLower
