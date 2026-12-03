import ImbalancedChen.P5U6ManuscriptSingletonAnalytic
import MathlibNt.Wu2008DoubleSieve.CanonicalBoundedFactors

/-! The original two positive base counts use the actual native upper
Rosser weight at each marked row. The mean and the signed prime error
retain that same coefficient and full modulus. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve
open scoped Classical BigOperators
open P5CausalPrimeCorrectionPayment (cutoff)
open P2EnhancedTwentyOneSameQWeighted (Theta)
open P2EnhancedTwentyOneTrimError (cleanCount cleanCount_le_literalCount)
open P2EnhancedLiteralSieveError (literalCount literalCarrier)
open P2EnhancedSingletonNativeLower (physicalPrimeSum_eq_density_add_remainder
  sieveCount_eq_prime_indicator_sum coprime_native_iff)
open P2EnhancedSingletonSignedAP (largePrimeDivisors_card_le)
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open MathlibNt.SieveTheory (suzukiContinuousUpperFactor)

local notation "seedCutoff" => P2EnhancedTwentyOneSameQWeighted.cutoff

def nativeUpperRemainder (N d cap : ℕ) (z R : ℝ) : ℝ :=
  ∑ k ∈ actualSmallRosserSupport (d * N) cap z,
    actualSmallRosserPlus (d * N) cap z R k * primeAPError N (d * k) N

theorem sieveCount_le_nativeUpper (N d cap : ℕ) {z R : ℝ}
    (hcap : z ≤ (cap : ℝ)) (hR : 1 < R) (hzR : z ≤ R) :
    (sieveCount N d (d * N) z : ℝ) ≤
      logarithmicIntegral N / (Nat.totient d : ℝ) * actualSmallRosserPlusDensity (d * N) cap z R +
        nativeUpperRemainder N d cap z R := by
  let S := actualSmallRosserSupport (d * N) cap z
  let c := actualSmallRosserPlus (d * N) cap z R
  have hcop (k : ℕ) (hk : k ∈ S) : d.Coprime k :=
    ((actualSmallRosserSupport_coprime_target (d * N) cap z hk).of_dvd_right (dvd_mul_right d N)).symm
  change (sieveCount N d (d * N) z : ℝ) ≤ logarithmicIntegral N / (Nat.totient d : ℝ) *
    physicalDensitySum S c + ∑ k ∈ S, c k * primeAPError N (d * k) N
  rw [sieveCount_eq_prime_indicator_sum, ← physicalPrimeSum_eq_density_add_remainder N d S c hcop]
  apply Finset.sum_le_sum
  intro p _
  rw [← coprime_native_iff hcap]
  have h := (actualSmallRosser_sandwich_nat (d * N) cap z R hR hzR ((N - p) / d)).2
  unfold supportedDivisorSum at h
  rw [Finset.sum_filter] at h
  by_cases hc : (actualSmallPrimeProduct (d * N) cap z).Coprime ((N - p) / d)
  · simpa only [S, c, physicalDivisorSum, if_pos hc] using h
  · simpa only [S, c, physicalDivisorSum, if_neg hc] using h

theorem cleanCount_le_nativeUpper (N b d cap : ℕ) {y z R : ℝ}
    (hzy : z ≤ y) (hcap : z ≤ (cap : ℝ)) (hR : 1 < R) (hzR : z ≤ R) :
    cleanCount N b d y ≤
      logarithmicIntegral N / (Nat.totient d : ℝ) * actualSmallRosserPlusDensity (d * N) cap z R +
        nativeUpperRemainder N d cap z R := by
  have hsub : literalCarrier N d y ⊆ sieveCarrier N d (d * N) z := by
    intro p hp
    obtain ⟨hr, hprime, hdvd, hs⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hr, hprime, hdvd, fun r hr _ hlt =>
      hs r hr (Nat.coprime_one_right _) (hlt.trans_le hzy)⟩
  have hcount : cleanCount N b d y ≤ (sieveCount N d (d * N) z : ℝ) :=
    (cleanCount_le_literalCount _ _ _ _).trans (by unfold literalCount sieveCount; exact_mod_cast Finset.card_le_card hsub)
  exact hcount.trans (sieveCount_le_nativeUpper N d cap hcap hR hzR)

theorem nativeUpperDensity_bound {eta epsilon : ℝ} (heta : 0 < eta) (heps : 0 < epsilon) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ N b cap : ℕ, T ≤ N → Even N → 0 < b → b ≤ N →
      ∀ z R s : ℝ, (N : ℝ) ^ eta ≤ z → z ≤ (cap : ℝ) → 1 < R → R ≤ N →
      s = Real.log R / Real.log z → 2 ≤ s → s ≤ 5 →
      actualSmallRosserPlusDensity (b * N) cap z R ≤
        (wuUpperCoefficient s + epsilon) * (4 * wuSingularSeries (b * N) / Real.log R) := by
  let K : Set (ℝ × ℝ) := Set.Icc (eta / 2) 1 ×ˢ Set.Icc 2 5
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hparams : ∀ x ∈ K, 0 < x.1 ∧ 1 < x.2 := by
    intro x hx
    exact ⟨(half_pos heta).trans_le hx.1.1, (by norm_num : (1 : ℝ) < 2).trans_le hx.2.1⟩
  obtain ⟨T, hT, hbound⟩ := exists_actualSmallRosserPlusDensity_compact_normalized_threshold
    K hK hparams (4 * epsilon) (by positivity)
  refine ⟨T, hT, ?_⟩
  intro N b cap hNT hEven hb hbN z R s hz hcap hR hRN hs hs3 hs5
  let M := b * N
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNp := zero_lt_one.trans hN1
  have hNM : N ≤ M := Nat.le_mul_of_pos_left _ hb
  have hM1 : (1 : ℝ) < M := hN1.trans_le (by exact_mod_cast hNM)
  have hMp := zero_lt_one.trans hM1
  have hlogM := Real.log_pos hM1
  have hlogR := Real.log_pos hR
  have hz1 := (Real.one_lt_rpow hN1 heta).trans_le hz
  have hlogz := Real.log_pos hz1
  have hsuz : s * Real.log z = Real.log R := (eq_div_iff hlogz.ne').mp hs
  have hlogzR : Real.log z ≤ Real.log R := by linarith [mul_nonneg (show 0 ≤ s - 1 by linarith) hlogz.le]
  have hlogRM : Real.log R ≤ Real.log (M : ℝ) :=
    Real.log_le_log (zero_lt_one.trans hR) (hRN.trans (by exact_mod_cast hNM))
  let u := Real.log z / Real.log (M : ℝ)
  have hu : 0 < u := div_pos hlogz hlogM
  have hu1 : u ≤ 1 := (div_le_one hlogM).mpr (hlogzR.trans hlogRM)
  have hM2 : (M : ℝ) ≤ (N : ℝ) ^ 2 := by
    dsimp only [M]
    rw [Nat.cast_mul, pow_two]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbN) hNp.le
  have hlogM2 := Real.log_le_log hMp hM2
  rw [Real.log_pow] at hlogM2
  norm_num at hlogM2
  have hlogcut := Real.log_le_log (Real.rpow_pos_of_pos hNp _) hz
  rw [Real.log_rpow hNp] at hlogcut
  have huη : eta / 2 ≤ u := by
    apply (le_div_iff₀ hlogM).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlogM2 heta.le]
  have huz : (M : ℝ) ^ u = z := by
    unfold u
    rw [Real.rpow_def_of_pos hMp, mul_div_cancel₀ _ hlogM.ne', Real.exp_log (zero_lt_one.trans hz1)]
  have huR : s * u = Real.log R / Real.log (M : ℝ) := by
    unfold u
    rw [← mul_div_assoc, hsuz]
  have hRPow : (M : ℝ) ^ (s * u) = R := by
    rw [huR, Real.rpow_def_of_pos hMp, mul_div_cancel₀ _ hlogM.ne', Real.exp_log (zero_lt_one.trans hR)]
  have h := hbound M (hNT.trans hNM) (hEven.mul_left b) (u, s) ⟨⟨huη, hu1⟩, ⟨hs3, hs5⟩⟩ cap
    (huz ▸ hcap)
  simp only [huz, hRPow] at h
  have hMnat : 0 < M := Nat.mul_pos hb (by omega)
  have hC := wuSingularSeries_pos _ hMnat
  have hCs : singularSeries M = wuSingularSeries M := by
    rw [currentChen_singularSeries_eq_liuSingularSeries, wuSingularSeries_eq_liu _ hMnat]
  have hmain : (2 * Real.exp (-Real.eulerMascheroniConstant) / u) * suzukiContinuousUpperFactor s =
      wuUpperCoefficient s * (4 * Real.log (M : ℝ) / Real.log R) := by
    have he := Real.exp_pos Real.eulerMascheroniConstant
    have hs0 : 0 < s := by linarith
    calc
      _ = wuUpperCoefficient s * (4 / (s * u)) := by
        rw [suzukiContinuousUpperFactor_eq_jr1965F_bounded (by linarith : 1 < s) (by linarith : s ≤ 10),
          Real.exp_neg, wuUpperCoefficient]
        field_simp [hu.ne', he.ne', hs0.ne']
        ring
      _ = _ := by rw [huR, div_div_eq_mul_div]
  rw [hCs, hmain] at h
  have hE : 4 * epsilon ≤ 4 * epsilon * (Real.log (M : ℝ) / Real.log R) :=
    le_mul_of_one_le_right (by positivity) ((one_le_div hlogR).mpr hlogRM)
  have hnorm : actualSmallRosserPlusDensity M cap z R * Real.log (M : ℝ) / wuSingularSeries M ≤
      (wuUpperCoefficient s + epsilon) * (4 * Real.log (M : ℝ) / Real.log R) := by
    calc
      _ ≤ wuUpperCoefficient s * (4 * Real.log (M : ℝ) / Real.log R) + 4 * epsilon := by
        linarith only [(abs_lt.mp h).2]
      _ ≤ wuUpperCoefficient s * (4 * Real.log (M : ℝ) / Real.log R) +
          4 * epsilon * (Real.log (M : ℝ) / Real.log R) := add_le_add le_rfl hE
      _ = _ := by ring
  have hfin := mul_le_mul_of_nonneg_right hnorm (div_nonneg hC.le hlogM.le)
  change actualSmallRosserPlusDensity M cap z R ≤
    (wuUpperCoefficient s + epsilon) * (4 * wuSingularSeries M / Real.log R)
  calc
    _ = (actualSmallRosserPlusDensity M cap z R * Real.log (M : ℝ) / wuSingularSeries M) *
        (wuSingularSeries M / Real.log (M : ℝ)) := by field_simp [hlogM.ne', hC.ne']
    _ ≤ _ := hfin
    _ = _ := by field_simp [hlogM.ne']

private def seedBasePart (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (keep : ℕ → Prop)
    [DecidablePred keep] : ℝ :=
  let b := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let R := Q / (b : ℝ)
  ∑ i : Fin 2,
    let s := (![227 / 50, 353 / 100] : Fin 2 → ℝ) i
    let z := seedCutoff Q b s
    ∑ k ∈ actualSmallRosserSupport (b * N) (Nat.ceil (cutoff N)) z,
      if keep (b * k) then (![4, 1] : Fin 2 → ℝ) i *
        actualSmallRosserPlus (b * N) (Nat.ceil (cutoff N)) z R k * primeAPError N (b * k) N else 0

/-- The signed long error of the two positive base counts. Both weights
are the native upper weights used in the same count and mean. -/
def manuscriptWSeedBaseLong (N : ℕ) (D : ℝ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  seedBasePart N t q (fun m => panModulusCutoff N D < m)

private theorem eventually_seedBase_nativeUpper (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (E : ℕ × ℕ → Prop),
      ∀ t ∈ manuscriptRows N E, ∀ q ∈ manuscriptWSeedPrimes N t,
      let b := t.1 * t.2 * q
      let Q := manuscriptPrimeLevel N t
      let z := seedCutoff Q b
      4 * cleanCount N b b (z (227 / 50)) + cleanCount N b b (z (353 / 100)) ≤
        (4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) + epsilon) *
          Theta N Q {b} (fun _ => 1) + seedBasePart N t q (fun _ => True) := by
  let eta := a / (227 / 50)
  have heta : 0 < eta := by norm_num [eta, a]
  obtain ⟨T, hT, hden⟩ := nativeUpperDensity_bound heta (show 0 < epsilon / 5 by positivity)
  filter_upwards [eventually_ge_atTop (max 4 T)] with N hN
  intro hEven E t ht q hq
  have hN4 := (le_max_left 4 T).trans hN
  have hN1 : 1 < N := by omega
  let b := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let R := Q / (b : ℝ)
  let z := seedCutoff Q b
  let cap := Nat.ceil (cutoff N)
  let theta := Theta N Q {b} (fun _ => 1)
  obtain ⟨hb, hR, hQN, _, hzmin, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hbN : b ≤ N := by
    have h := ((lt_div_iff₀ hbR).mp hR).le
    exact_mod_cast ((by simpa only [one_mul] using h : (b : ℝ) ≤ Q).trans hQN)
  have hRN := P2EnhancedCollisionThetaPayment.residual_level_le_N hb hQN
  have hqTop := (mem_primeWindow.mp ((manuscriptWSeedPrimes_eq_primeWindow hN1 ht) ▸ hq)).2.2.2
  have hlogN := Real.log_pos (by exact_mod_cast hN1 : (1 : ℝ) < N)
  have hli : 0 ≤ logarithmicIntegral N :=
    (div_nonneg (Nat.cast_nonneg N) (by positivity : 0 ≤ 2 * Real.log (N : ℝ))).trans (box_trueLi_lower hN4)
  have hf (s : ℝ) (hs₃ : 3 ≤ s) (hs₀ : s ≤ 227 / 50) :
      cleanCount N b b (z s) ≤ (wuUpperCoefficient s + epsilon / 5) * theta +
        nativeUpperRemainder N b cap (z s) R := by
    have hs : 0 < s := by linarith
    have hcutMin := hzmin.trans (Real.rpow_le_rpow_of_exponent_le hR.le
      (one_div_le_one_div_of_le hs hs₀))
    have hcap : z s ≤ (cap : ℝ) := (manuscriptWSeed_comparison_cutoff_le hN1 ht hq
      (by linarith : (11 / 5 : ℝ) ≤ s)).trans (hqTop.le.trans (Nat.le_ceil _))
    have hzR : z s ≤ R := Real.rpow_le_self_of_one_le hR.le (by
      apply (div_le_iff₀ hs).mpr
      linarith)
    have hratio : s = Real.log R / Real.log (z s) := by
      change s = Real.log R / Real.log (R ^ (1 / s))
      rw [Real.log_rpow (zero_lt_one.trans (show 1 < R from hR))]
      field_simp [hs.ne', (Real.log_pos (show 1 < R from hR)).ne']
    have hdensity := hden N b cap ((le_max_right 4 T).trans hN) hEven hb hbN (z s) R s
      hcutMin hcap hR hRN hratio (by linarith) (by linarith)
    calc
      _ ≤ logarithmicIntegral N / (Nat.totient b : ℝ) *
          actualSmallRosserPlusDensity (b * N) cap (z s) R + nativeUpperRemainder N b cap (z s) R :=
        cleanCount_le_nativeUpper N b b cap le_rfl hcap hR hzR
      _ ≤ logarithmicIntegral N / (Nat.totient b : ℝ) *
          ((wuUpperCoefficient s + epsilon / 5) * (4 * wuSingularSeries (b * N) / Real.log R)) +
          nativeUpperRemainder N b cap (z s) R :=
        add_le_add (mul_le_mul_of_nonneg_left hdensity (div_nonneg hli (Nat.cast_nonneg _))) le_rfl
      _ = _ := by simp only [theta, Theta, Finset.sum_singleton, one_mul, R, div_eq_mul_inv, mul_inv_rev]; ring
  have hremainder : seedBasePart N t q (fun _ => True) =
      4 * nativeUpperRemainder N b cap (z (227 / 50)) R +
        nativeUpperRemainder N b cap (z (353 / 100)) R := by
    simp only [seedBasePart, if_true, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_zero, one_mul, nativeUpperRemainder, Finset.mul_sum, mul_assoc]
    simp only [b, cap, z, R, Q, Nat.mul_assoc]
  change 4 * cleanCount N b b (z (227 / 50)) + cleanCount N b b (z (353 / 100)) ≤ _
  rw [hremainder]
  linarith only [hf (227 / 50) (by norm_num) le_rfl, hf (353 / 100) (by norm_num) (by norm_num)]

private abbrev SeedBaseAtom := Σ _ : ℕ × ℕ, Σ _ : ℕ, Σ _ : Fin 2, ℕ

private theorem eventually_seedBase_short_paid (delta : ℝ) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      |∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        seedBasePart N t q (fun m => m ≤ panModulusCutoff N D)| ≤ delta * singularNormalization N := by
  let eta := a / (227 / 50)
  have heta : 0 < eta := by norm_num [eta, a]
  obtain ⟨D, hD, C, hC, hBV⟩ := richert418 (3 : ℝ) (by norm_num)
  let M : ℝ := 4 * (2 * ⌊1 / eta⌋₊ ^ 3 : ℕ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hlogTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨D, hD, ?_⟩
  filter_upwards [hBV, eventually_ge_atTop (2 : ℕ),
    hlogTop.eventually (eventually_ge_atTop (max 1 (M * C / (delta * twinPrimeConstant))))]
    with N hBVN hN hlog
  intro E
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  have hlogN := Real.log_pos hNr
  let X := panModulusCutoff N D
  have hXN : X ≤ N := by
    have hden := Real.one_le_rpow ((le_max_left _ _).trans hlog) hD.le
    have hpow : (N : ℝ) ^ (1 / 2 : ℝ) ≤ N := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have h : (X : ℝ) ≤ N := by
      unfold X panModulusCutoff
      refine (Nat.floor_le (by positivity)).trans ?_
      exact (div_le_self (by positivity) hden).trans hpow
    exact_mod_cast h
  let B (t : ℕ × ℕ) (q : ℕ) := t.1 * t.2 * q
  let args : Fin 2 → ℝ := ![227 / 50, 353 / 100]
  let weight : Fin 2 → ℝ := ![4, 1]
  let cap := Nat.ceil (cutoff N)
  let z (t : ℕ × ℕ) (q : ℕ) (i : Fin 2) := seedCutoff (manuscriptPrimeLevel N t) (B t q) (args i)
  let R (t : ℕ × ℕ) (q : ℕ) := manuscriptPrimeLevel N t / (B t q : ℝ)
  let modulus (u : SeedBaseAtom) := B u.1 u.2.1 * u.2.2.2
  let coeff (u : SeedBaseAtom) := weight u.2.2.1 *
    actualSmallRosserPlus (B u.1 u.2.1 * N) cap (z u.1 u.2.1 u.2.2.1) (R u.1 u.2.1) u.2.2.2
  let A : Finset SeedBaseAtom := (manuscriptRows N E).sigma fun t =>
    (manuscriptWSeedPrimes N t).sigma fun q => (Finset.univ : Finset (Fin 2)).sigma fun i =>
      actualSmallRosserSupport (B t q * N) cap (z t q i)
  let S := A.filter (fun u => modulus u ≤ X)
  let T := S.image modulus
  let f (u : SeedBaseAtom) := coeff u * primeAPError N (modulus u) N
  have hdata (u : SeedBaseAtom) (hu : u ∈ A) :=
    manuscriptWSeed_comparison_admitted hN1 (Finset.mem_sigma.mp hu).1
      (Finset.mem_sigma.mp (Finset.mem_sigma.mp hu).2).1
  have hslots (u : SeedBaseAtom) (hu : u ∈ A) (i : Fin 3) :=
    manuscriptWSeed_prefix_prime_coprime hN1 (Finset.mem_sigma.mp hu).1
      (Finset.mem_sigma.mp (Finset.mem_sigma.mp hu).2).1 i
  have hmod (m : ℕ) (hm : m ∈ T) : 0 < m ∧ m ≤ X ∧ m.Coprime N := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨huA, huX⟩ := Finset.mem_filter.mp hu
    have hk := (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp huA).2).2).2
    have hB : (B u.1 u.2.1).Coprime N :=
      ((hslots u huA 0).2.mul_left (hslots u huA 1).2).mul_left (hslots u huA 2).2
    have hK := (actualSmallRosserSupport_coprime_target (B u.1 u.2.1 * N) cap
      (z u.1 u.2.1 u.2.2.1) hk).of_dvd_right (dvd_mul_left N _)
    have hkpos := Nat.pos_of_ne_zero (actualSmallRosserSupport_squarefree _ _ _ hk).ne_zero
    exact ⟨Nat.mul_pos (hdata u huA).1 hkpos, huX, hB.mul_left hK⟩
  have hsum : (∑ u ∈ S, f u) = ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
      seedBasePart N t q (fun m => m ≤ X) := by
    simp only [S, A, f, coeff, Finset.sum_filter, Finset.sum_sigma, seedBasePart, B, modulus, z, R,
      cap, weight, args]
  have hmass (m : ℕ) (hm : m ∈ T) :
      (∑ u ∈ S.filter (fun u => modulus u = m), |coeff u|) ≤ M := by
    let F := S.filter (fun u => modulus u = m)
    let P := m.primeFactors.filter (fun p : ℕ => (N : ℝ) ^ eta ≤ p)
    let slot (u : SeedBaseAtom) : Fin 3 → ℕ := ![u.1.1, u.1.2, u.2.1]
    have hA (u : F) : u.val ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp u.property).1).1
    have hfull (u : F) : modulus u.val = m := (Finset.mem_filter.mp u.property).2
    have hold (u : F) (i : Fin 3) : slot u.val i ∈ P := by
      have hprime := (hslots u.val (hA u) i).1
      have hBpos := (hdata u.val (hA u)).1
      have hdivB : slot u.val i ∣ B u.val.1 u.val.2.1 := by
        fin_cases i
        · exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
        · exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
        · exact dvd_mul_left _ _
      have hmem := Nat.mem_primeFactors.mpr ⟨hprime, hdivB, hBpos.ne'⟩
      refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, ?_, (hmod m hm).1.ne'⟩,
        (hdata u.val (hA u)).2.2.2.1 _ hmem⟩
      rw [← hfull u]
      exact hdivB.trans (dvd_mul_right _ _)
    let encode (u : F) : Fin 2 × (Fin 3 → P) :=
      (u.val.2.2.1, fun i => ⟨slot u.val i, hold u i⟩)
    have hinj : Function.Injective encode := by
      intro u v huv
      have ht : u.val.1 = v.val.1 := Prod.ext
        (congrArg (fun s : Fin 2 × (Fin 3 → P) => (s.2 0).val) huv)
        (congrArg (fun s : Fin 2 × (Fin 3 → P) => (s.2 1).val) huv)
      have hq : u.val.2.1 = v.val.2.1 := congrArg (fun s : Fin 2 × (Fin 3 → P) => (s.2 2).val) huv
      have hi : u.val.2.2.1 = v.val.2.2.1 := congrArg Prod.fst huv
      have hk : u.val.2.2.2 = v.val.2.2.2 := by
        apply Nat.eq_of_mul_eq_mul_left (hdata u.val (hA u)).1
        change modulus u.val = B u.val.1 u.val.2.1 * v.val.2.2.2
        rw [ht, hq]
        exact (hfull u).trans (hfull v).symm
      apply Subtype.ext
      exact Sigma.ext ht (heq_of_eq (Sigma.ext hq (heq_of_eq (Sigma.ext hi (heq_of_eq hk)))))
    have hP := largePrimeDivisors_card_le hN1 (hmod m hm).1 ((hmod m hm).2.1.trans hXN) heta
    have hF : F.card ≤ 2 * ⌊1 / eta⌋₊ ^ 3 := by
      have hcard : F.card ≤ 2 * P.card ^ 3 := by
        simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi_const, Fintype.card_coe] using
          Fintype.card_le_of_injective encode hinj
      exact hcard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP _))
    calc
      _ ≤ ∑ _u ∈ F, (4 : ℝ) := by
        apply Finset.sum_le_sum
        intro u _
        unfold coeff
        rw [abs_mul]
        have hw : |weight u.2.2.1| ≤ 4 := by
          generalize u.2.2.1 = i
          fin_cases i <;> norm_num [weight]
        exact (mul_le_mul hw (actualSmallRosserPlus_abs_le_one _ _ _ _ _) (abs_nonneg _) (by norm_num)).trans_eq
          (by norm_num)
      _ = 4 * F.card := by simp [mul_comm]
      _ ≤ M := (mul_le_mul_of_nonneg_left (by exact_mod_cast hF) (by norm_num : (0 : ℝ) ≤ 4)).trans
        (le_add_of_nonneg_right zero_le_one)
  have hshort : |∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        seedBasePart N t q (fun m => m ≤ X)| ≤ M * (C * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℝ)) := by
    rw [← hsum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem modulus hu) (fun u => |f u|)]
    calc
      _ ≤ ∑ m ∈ T, M * primeAPPrefixMaxError N m := by
        apply Finset.sum_le_sum
        intro m hm
        have hfactor : (∑ u ∈ S.filter (fun u => modulus u = m), |f u|) =
            (∑ u ∈ S.filter (fun u => modulus u = m), |coeff u|) * |primeAPError N m N| := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun u hu => by simp only [f, abs_mul, (Finset.mem_filter.mp hu).2])
        rw [hfactor]
        exact mul_le_mul (hmass m hm) (abs_primeAPError_le_prefix N m hN (hmod m hm).1 (hmod m hm).2.2.symm)
          (abs_nonneg _) hM.le
      _ ≤ M * ∑ m ∈ Finset.Icc 1 X, primeAPPrefixMaxError N m := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm => Finset.mem_Icc.mpr ⟨(hmod m hm).1, (hmod m hm).2.1⟩)
          (fun m _ _ => primeAPPrefixMaxError_nonneg N m)) hM.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (hBVN hN) hM.le
  refine hshort.trans ?_
  have hbudget := (div_le_iff₀ (mul_pos hdelta twinPrimeConstant_pos)).mp ((le_max_right _ _).trans hlog)
  have hc : M * C / Real.log (N : ℝ) ≤ delta * twinPrimeConstant :=
    (div_le_iff₀ hlogN).mpr (by simpa only [mul_comm] using hbudget)
  calc
    _ = (M * C / Real.log (N : ℝ)) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) := by
      rw [Real.rpow_ofNat, pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (delta * twinPrimeConstant) * ((N : ℝ) / Real.log (N : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = delta * (twinPrimeConstant * (N : ℝ) / Real.log (N : ℝ) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (singularNormalization_lower N) hdelta.le

/-- The two original positive bases need only their signed long remainder
after the global classical short-modulus payment. -/
theorem exists_manuscriptWSeedBase_upper_with_long_remainder (epsilon delta : ℝ)
    (heps : 0 < epsilon) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        let b := t.1 * t.2 * q
        let z := seedCutoff (manuscriptPrimeLevel N t) b
        4 * cleanCount N b b (z (227 / 50)) + cleanCount N b b (z (353 / 100))) ≤
      (4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) + epsilon) *
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, manuscriptWSeedBaseLong N D t q) +
        delta * singularNormalization N := by
  obtain ⟨D, hD, hshort⟩ := eventually_seedBase_short_paid delta hdelta
  refine ⟨D, hD, ?_⟩
  filter_upwards [hshort, eventually_seedBase_nativeUpper epsilon heps] with N hshortN hbase
  intro hEven E
  have hsum (t : ℕ × ℕ) (q : ℕ) : seedBasePart N t q (fun _ => True) =
      seedBasePart N t q (fun m => m ≤ panModulusCutoff N D) + manuscriptWSeedBaseLong N D t q := by
    simp only [manuscriptWSeedBaseLong, seedBasePart, if_true, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : t.1 * t.2 * q * k ≤ panModulusCutoff N D
    · simp only [if_pos h, if_neg (not_lt_of_ge h), add_zero]
    · simp only [if_neg h, if_pos (lt_of_not_ge h), zero_add]
  have h := Finset.sum_le_sum (s := manuscriptRows N E) (fun t ht =>
    Finset.sum_le_sum (s := manuscriptWSeedPrimes N t) (fun q hq => hbase hEven E t ht q hq))
  simp only [hsum, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [h, (abs_le.mp (hshortN E)).2]

open P2EnhancedTwentyOneManuscript (manuscriptPair) in
open P2EnhancedTwentyOneManuscriptWords (manuscriptSwitched) in
/-- The positive pair and switched terms left after the two ordinary bases. -/
def manuscriptWSeedPositiveNonbase (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  let b := t.1 * t.2 * q
  let z := seedCutoff (manuscriptPrimeLevel N t) b
  let z₀ := z (227 / 50)
  let z₁ := z (353 / 100)
  let z₂ := z (29 / 10)
  let z₃ := z (61 / 25)
  let z₄ := z (11 / 5)
  manuscriptPair N b z₀ z₂ z₀ z₂ + manuscriptPair N b z₀ z₁ z₂ z₃ +
    manuscriptSwitched N b z₀ z₁ z₂ z₃ z₄

open P2EnhancedSingletonBaseIntegral (singletonBase) in
/-- The ordinary seed terms enter the actual sixth count with their original signs. -/
theorem exists_manuscriptRows_lower_of_ordinary_seed_means
    (epsilon delta betaMax : ℝ) (heps : 0 < epsilon) (hdelta : 0 < delta) (hMax : 0 < betaMax) :
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ beta < betaMax ∧ beta ^ 2 ≤ a / (227 / 50) ∧
    ∃ Dneg Dpos : ℝ, 0 < Dneg ∧ 0 < Dpos ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
      let base := 4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) -
        (∑ i, singletonBase (227 / 50) (args i))
      (∑ t ∈ manuscriptRows N E,
        (sourceSieveCount N (t.1 * t.2) (t.1 * t.2 * N) (manuscriptSeedParentCutoff N t) : ℝ)) -
      ((∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, manuscriptWSeedPositiveNonbase N t q) +
        (base + epsilon) * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          (manuscriptWSeedBaseLong N Dpos t q - manuscriptWSeedSingletonLong N beta Dneg t q))) / 5 -
        delta * singularNormalization N ≤ currentChenUpsilon6 N E := by
  obtain ⟨beta, hb, hb8, hbMax, hbEta, Dneg, hDneg, hneg⟩ :=
    exists_manuscriptRows_lower_of_negative_singleton_means (epsilon / 2) (delta / 2) betaMax
      (half_pos heps) (half_pos hdelta) hMax
  obtain ⟨Dpos, hDpos, hpos⟩ := exists_manuscriptWSeedBase_upper_with_long_remainder
    (epsilon / 2) (5 * delta / 2) (half_pos heps) (by positivity)
  refine ⟨beta, hb, hb8, hbMax, hbEta, Dneg, Dpos, hDneg, hDpos, ?_⟩
  filter_upwards [hneg, hpos] with N hnegN hposN
  intro hEven E
  let ordinary (t : ℕ × ℕ) (q : ℕ) :=
    let b := t.1 * t.2 * q
    let z := seedCutoff (manuscriptPrimeLevel N t) b
    4 * cleanCount N b b (z (227 / 50)) + cleanCount N b b (z (353 / 100))
  have hsplit : (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        manuscriptWSeedPositiveTerms N t q) =
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, ordinary t q) +
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, manuscriptWSeedPositiveNonbase N t q) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro q _
    simp only [manuscriptWSeedPositiveTerms, manuscriptWSeedPositiveNonbase, ordinary]
    ring
  have hn := hnegN hEven E
  have hp := hposN hEven E
  change (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, ordinary t q) ≤ _ at hp
  dsimp only at hn ⊢
  rw [hsplit] at hn
  simp only [Finset.sum_sub_distrib]
  linarith only [hn, hp]

end

end ImbalancedChen.P5U6CausalLevelGeometry
