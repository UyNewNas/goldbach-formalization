import ImbalancedChen.P5ZU1011OriginalSameQSeed
import ImbalancedChen.P5U6ManuscriptPairShort
import ImbalancedChen.P5U6ManuscriptPairMean

/-! The ordinary positive pairs in the original 21-term seed at the cell's total level. -/

namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed

noncomputable section

open Finset Filter U11Integral Wu2008DoubleSieve
open scoped Classical BigOperators Topology
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalSixteenStaticCellWinner (chosenTag)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy)
open U1011OriginalSixteenJointNearCapCompiler (ordinaryTuples)
open P2EnhancedTwentyOneSameQWeighted (cutoff Theta)
open P5U6CausalLevelGeometry (a seed_pair_geometry sieveCount_le_nativeUpper nativeUpperDensity_bound
  nativeUpperRemainder manuscriptNativePairAPPart manuscriptNativePairAPPart_all
  manuscriptNativePairAPPart_split exists_native_pair_short_paid
  pairPointAt ordinaryPairClosed ordinaryPairClosed_iff ordinaryPairWeight ordinaryPairTheta_le
  exists_ordinaryPairHarmonic_upper manuscriptWSeedOrdinaryPairIntegral seed_pair_wall_iff)
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418 (logarithmicIntegral)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne (jr1965F_eq_of_le_three)

/-- The actual inclusive-lower, exclusive-upper windows of Γ5 and Γ6. -/
def seedPairPrimes (N : ℕ) (Q : ℝ) (b : ℕ) (i : Fin 2) : Finset (ℕ × ℕ) :=
  let z := cutoff Q b
  let smallHi := z ((![29 / 10, 353 / 100] : Fin 2 → ℝ) i)
  let largeLo := z ((![227 / 50, 29 / 10] : Fin 2 → ℝ) i)
  let largeHi := z ((![29 / 10, 61 / 25] : Fin 2 → ℝ) i)
  (primeWindow N (z (227 / 50)) smallHi ×ˢ primeWindow N largeLo largeHi).filter (fun p => p.1 < p.2)

/-- The ordinary part of Γ5 and the full Γ6. The equality face stays in the Γ5 corner. -/
def seedOrdinaryPairPrimes (N : ℕ) (Q : ℝ) (b : ℕ) (i : Fin 2) : Finset (ℕ × ℕ) :=
  (seedPairPrimes N Q b i).filter (fun p => i ≠ 0 ∨ (p.1 : ℝ) ^ 2 * p.2 < Q / b)

private def seedPairCount (N : ℕ) (Q : ℝ) (b : ℕ) (p : ℕ × ℕ) : ℝ :=
  sourceSieveCount N (b * p.1 * p.2) (b * N) (cutoff Q b (227 / 50))

/-- The original Γ5 pairs on and above the switching face. -/
def seedCornerPairPrimes (N : ℕ) (Q : ℝ) (b : ℕ) : Finset (ℕ × ℕ) :=
  (seedPairPrimes N Q b 0).filter (fun p => Q / b ≤ (p.1 : ℝ) ^ 2 * p.2)

/-- The retained Γ5 count on and above the switching face. -/
def gammaFiveCorner (N : ℕ) (Q : ℝ) (D : Finset ℕ) : ℝ :=
  ∑ b ∈ D, ∑ p ∈ seedCornerPairPrimes N Q b, seedPairCount N Q b p

/-- The original switched occurrences Γ7 through Γ21. -/
def gammaSevenTwentyOne (N : ℕ) (Q : ℝ) (D : Finset ℕ) : ℝ :=
  ∑ b ∈ D, P2EnhancedTwentyOneQuotientFinite.quotientSwitched N b N
    (cutoff Q b (227 / 50)) (cutoff Q b (353 / 100)) (cutoff Q b (29 / 10))
    (cutoff Q b (61 / 25)) (cutoff Q b (11 / 5))

private theorem fourthRowMotherPair_eq_sum (N b : ℕ) (a u v w : ℝ) :
    fourthRowMotherPair N b N a u v w =
      ∑ p ∈ (primeWindow N a u ×ˢ primeWindow N v w).filter (fun p => p.1 < p.2),
        (sourceSieveCount N (b * p.1 * p.2) (b * N) a : ℝ) := by
  rw [Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_comm

theorem gammaFiveTwentyOne_split (N : ℕ) (Q : ℝ) (D : Finset ℕ) :
    gammaFiveTwentyOne N Q D =
      (∑ b ∈ D, ∑ i : Fin 2, ∑ p ∈ seedOrdinaryPairPrimes N Q b i, seedPairCount N Q b p) +
        gammaFiveCorner N Q D + gammaSevenTwentyOne N Q D := by
  unfold gammaFiveTwentyOne gammaFiveCorner seedCornerPairPrimes gammaSevenTwentyOne
  simp only [← Finset.sum_add_distrib, Fin.sum_univ_two]
  apply Finset.sum_congr rfl
  intro b _
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not (s := seedPairPrimes N Q b 0)
      (p := fun p => (p.1 : ℝ) ^ 2 * p.2 < Q / b) (seedPairCount N Q b)
  simp only [not_lt] at hsplit
  have h0 : seedOrdinaryPairPrimes N Q b 0 =
      (seedPairPrimes N Q b 0).filter (fun p => (p.1 : ℝ) ^ 2 * p.2 < Q / b) := by
    simp [seedOrdinaryPairPrimes]
  have h1 : seedOrdinaryPairPrimes N Q b 1 = seedPairPrimes N Q b 1 := by
    simp [seedOrdinaryPairPrimes]
  rw [h0, h1]
  have h2 : ∀ i : Fin 2, (∑ p ∈ seedPairPrimes N Q b i, seedPairCount N Q b p) =
      fourthRowMotherPair N b N (cutoff Q b (227 / 50))
        (cutoff Q b ((![29 / 10, 353 / 100] : Fin 2 → ℝ) i))
        (cutoff Q b ((![227 / 50, 29 / 10] : Fin 2 → ℝ) i))
        (cutoff Q b ((![29 / 10, 61 / 25] : Fin 2 → ℝ) i)) := by
    intro i
    rw [fourthRowMotherPair_eq_sum]
    rfl
  have h2₀ : (∑ p ∈ seedPairPrimes N Q b 0, seedPairCount N Q b p) =
      fourthRowMotherPair N b N (cutoff Q b (227 / 50)) (cutoff Q b (29 / 10))
        (cutoff Q b (227 / 50)) (cutoff Q b (29 / 10)) := h2 0
  have h2₁ : (∑ p ∈ seedPairPrimes N Q b 1, seedPairCount N Q b p) =
      fourthRowMotherPair N b N (cutoff Q b (227 / 50)) (cutoff Q b (353 / 100))
        (cutoff Q b (29 / 10)) (cutoff Q b (61 / 25)) := h2 1
  linarith only [hsplit, h2₀, h2₁]

private def pairChildCutoff (Q : ℝ) (b : ℕ) (p : ℕ × ℕ) : ℝ :=
  min (cutoff Q b (227 / 50)) ((Q / ((b * p.1 * p.2 : ℕ) : ℝ)) ^ (1 / 2 : ℝ))

def seedPairTheta (P : ℕ → ℝ → ℕ → Fin 2 → Finset (ℕ × ℕ))
    (N : ℕ) (Q : ℝ) (D : Finset ℕ) : ℝ :=
  ∑ b ∈ D, ∑ i : Fin 2, ∑ p ∈ P N Q b i, Theta N Q {b * p.1 * p.2} (fun _ => 1)

/-- The actual child main terms at the common total level. -/
def gammaFiveSixTheta (N : ℕ) (Q : ℝ) (D : Finset ℕ) : ℝ :=
  seedPairTheta seedOrdinaryPairPrimes N Q D

def seedPairAPPart (P : ℕ → ℝ → ℕ → Fin 2 → Finset (ℕ × ℕ))
    (cap : ℕ → ℝ → ℕ → ℕ) (cut : ℝ → ℕ → ℕ × ℕ → ℝ)
    (N : ℕ) (Q : ℝ) (D : Finset ℕ) (keep : ℕ → Prop) [DecidablePred keep] : ℝ :=
  ∑ b ∈ D, ∑ i : Fin 2, ∑ p ∈ P N Q b i,
    manuscriptNativePairAPPart N (b * p.1 * p.2) (cap N Q b)
      (cut Q b p) (Q / ((b * p.1 * p.2 : ℕ) : ℝ)) keep

private def gammaFiveSixAPPart (N : ℕ) (Q : ℝ) (D : Finset ℕ)
    (keep : ℕ → Prop) [DecidablePred keep] : ℝ :=
  seedPairAPPart seedOrdinaryPairPrimes (fun _ Q b => ⌈cutoff Q b (227 / 50)⌉₊) pairChildCutoff N Q D keep

theorem seedPairAPPart_split (P : ℕ → ℝ → ℕ → Fin 2 → Finset (ℕ × ℕ))
    (cap : ℕ → ℝ → ℕ → ℕ) (cut : ℝ → ℕ → ℕ × ℕ → ℝ)
    (N : ℕ) (Q : ℝ) (D : Finset ℕ) (X : ℕ) :
    seedPairAPPart P cap cut N Q D (fun _ => True) =
      seedPairAPPart P cap cut N Q D (fun m => m ≤ X) +
        seedPairAPPart P cap cut N Q D (fun m => X < m) := by
  simp only [seedPairAPPart, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
    (fun q _ => manuscriptNativePairAPPart_split N _ _ _ _ _)))

/-- The signed native upper remainder on the complete long child moduli of Γ5 and Γ6. -/
def gammaFiveSixLongAP (N : ℕ) (Q : ℝ) (D : Finset ℕ) (X : ℝ) : ℝ :=
  gammaFiveSixAPPart N Q D (fun m => panModulusCutoff N X < m)

private theorem seedPairCount_le_sieve (N b d : ℕ) (hb : b ∣ d) {y z : ℝ} (hy : y ≤ z) :
    (sourceSieveCount N d (b * N) z : ℝ) ≤ (sieveCount N d (d * N) y : ℝ) := by
  have hsub : sourceSieveCarrier N d (b * N) z ⊆ sieveCarrier N d (d * N) y := by
    intro P hP
    obtain ⟨hPN, hp, hd, hz⟩ := Finset.mem_filter.mp hP
    refine Finset.mem_filter.mpr ⟨hPN, hp, hd, ?_⟩
    intro q hq hcop hqy hqd
    exact hz q hq (hcop.of_dvd_right (Nat.mul_dvd_mul_right hb N)) (hqy.trans_le hy)
      (hqd.trans (Nat.div_dvd_of_dvd hd))
  unfold sourceSieveCount sieveCount
  exact_mod_cast Finset.card_le_card hsub

theorem pairCutoff_floor {N b : ℕ} {Q : ℝ} (hN : 1 < N)
    (hU : (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / b) :
    (N : ℝ) ^ (a / (227 / 50)) ≤ cutoff Q b (227 / 50) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have heq : a / (227 / 50) = (417 / 5000 : ℝ) * (1 / (227 / 50 : ℝ)) := by norm_num [a]
  rw [cutoff, heq, Real.rpow_mul (zero_lt_one.trans hNr).le]
  exact Real.rpow_le_rpow (by positivity) hU (by norm_num)

/-- The native upper at an admitted pair child level, in the parent's
physical Theta units and with the same signed remainder. -/
theorem eventually_seedPair_native_upper (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (Q : ℝ) (m cap : ℕ) (y : ℝ),
      let R := Q / (m : ℝ)
      0 < m → m ≤ N → 1 < R → R ≤ N → (N : ℝ) ^ (a / 20) ≤ y →
      y ≤ (cap : ℝ) → y ≤ R → 2 ≤ Real.log R / Real.log y → Real.log R / Real.log y ≤ 3 →
      (sieveCount N m (m * N) y : ℝ) ≤
        (1 + epsilon) * Theta N Q {m} (fun _ => 1) + nativeUpperRemainder N m cap y R := by
  obtain ⟨T, _, hden⟩ := nativeUpperDensity_bound (eta := a / 20) (by norm_num [a]) hepsilon
  filter_upwards [eventually_ge_atTop (max 4 T)] with N hNT
  intro hEven Q m cap y R hm hmN hR hRN hyfloor hycap hyR hslo hshi
  have hn4 := (le_max_left 4 T).trans hNT
  let s := Real.log R / Real.log y
  have hone : wuUpperCoefficient s = 1 := by
    have hs : 0 < s := zero_lt_two.trans_le hslo
    rw [wuUpperCoefficient, jr1965F_eq_of_le_three (show s ≤ 3 from hshi)]
    field_simp [hs.ne', (Real.exp_pos _).ne']
  have hupper := hden N m cap ((le_max_right 4 T).trans hNT) hEven hm hmN y R s
    hyfloor hycap hR hRN rfl hslo (hshi.trans (by norm_num))
  rw [hone] at hupper
  have hli : 0 ≤ logarithmicIntegral N :=
    (show 0 ≤ (N : ℝ) / (2 * Real.log (N : ℝ)) from by positivity).trans (box_trueLi_lower hn4)
  calc
    _ ≤ logarithmicIntegral N / (Nat.totient m : ℝ) *
        actualSmallRosserPlusDensity (m * N) cap y R + nativeUpperRemainder N m cap y R :=
      sieveCount_le_nativeUpper N m cap hycap hR hyR
    _ ≤ logarithmicIntegral N / (Nat.totient m : ℝ) *
        ((1 + epsilon) * (4 * wuSingularSeries (m * N) / Real.log R)) +
          nativeUpperRemainder N m cap y R :=
      add_le_add (mul_le_mul_of_nonneg_left hupper (div_nonneg hli (Nat.cast_nonneg _))) le_rfl
    _ = _ := by
      simp only [Theta, Finset.sum_singleton, one_mul, R, div_eq_mul_inv, mul_inv_rev]
      ring

private theorem eventually_seedPair_upper (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (Q : ℝ) (b : ℕ), 0 < b → Q ≤ N →
      (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / b → ∀ (i : Fin 2) (p : ℕ × ℕ),
      p ∈ seedOrdinaryPairPrimes N Q b i →
      seedPairCount N Q b p ≤
        (1 + epsilon) * Theta N Q {b * p.1 * p.2} (fun _ => 1) +
          nativeUpperRemainder N (b * p.1 * p.2) ⌈cutoff Q b (227 / 50)⌉₊
            (pairChildCutoff Q b p) (Q / ((b * p.1 * p.2 : ℕ) : ℝ)) := by
  filter_upwards [eventually_ge_atTop 2, eventually_seedPair_native_upper epsilon hepsilon] with N hN2 hu
  intro hEven Q b hb hQN hUfloor i p hp
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  let U := Q / (b : ℝ)
  let m := b * p.1 * p.2
  let R := Q / (m : ℝ)
  let z := cutoff Q b (227 / 50)
  let y := pairChildCutoff Q b p
  let cap := ⌈z⌉₊
  have hU : 1 < U := (Real.one_lt_rpow hNr (by norm_num)).trans_le hUfloor
  have hzfloor : (N : ℝ) ^ (a / (227 / 50)) ≤ z := pairCutoff_floor hN1 hUfloor
  have hp' := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  have hp₁ := mem_primeWindow.mp (Finset.mem_product.mp hp'.1).1
  have hp₂ := mem_primeWindow.mp (Finset.mem_product.mp hp'.1).2
  have horder : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast hp'.2.le
  have hp₂top : (p.2 : ℝ) ≤ U ^ (25 / 61 : ℝ) := by
    have hh := hp₂.2.2.2.le
    fin_cases i
    · change (p.2 : ℝ) ≤ U ^ (1 / (29 / 10 : ℝ)) at hh
      exact hh.trans (Real.rpow_le_rpow_of_exponent_le hU.le (by norm_num))
    · change (p.2 : ℝ) ≤ U ^ (1 / (61 / 25 : ℝ)) at hh
      simpa only [show (1 / (61 / 25 : ℝ)) = 25 / 61 by norm_num] using hh
  obtain ⟨hm, hmN, hR, hRN, hyfloor, hyz, hyR, hslo, hshi⟩ :=
    seed_pair_geometry (p := p) hN1 hb hU hQN hzfloor hp₁.1 hp₂.1 hp₁.2.2.1 horder hp₂top
  have hycap : y ≤ (cap : ℝ) := hyz.trans (Nat.le_ceil _)
  exact (seedPairCount_le_sieve N b m
    ((dvd_mul_right b p.1).trans (dvd_mul_right (b * p.1) p.2)) hyz).trans
    (hu hEven Q m cap y hm hmN hR hRN hyfloor hycap hyR hslo hshi)

/-- In the original four-prefix cell, the two ordinary positive pairs have their
actual child main terms and the signed AP remainder at the same total Q. -/
private theorem eventually_cell_gammaFiveSix_upper {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop, Even N →
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      gammaFiveTwentyOne N Q D ≤
        (1 + epsilon) * gammaFiveSixTheta N Q D + gammaFiveSixAPPart N Q D (fun _ => True) +
          gammaFiveCorner N Q D + gammaSevenTwentyOne N Q D := by
  intro B p level hshort
  obtain ⟨hprofile, hlevel⟩ := cell_level_bounds heta j hordinary
  filter_upwards [eventually_ge_atTop 2, eventually_seedPair_upper epsilon hepsilon] with N hN2 hup
  intro hEven Q S D
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hQN : Q ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hNr.le (hlevel.le.trans (by norm_num))).trans_eq (Real.rpow_one _)
  rw [gammaFiveTwentyOne_split]
  apply add_le_add_left
  apply add_le_add_left
  simp only [gammaFiveSixTheta, seedPairTheta, gammaFiveSixAPPart, seedPairAPPart, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b hb
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
  have hUfloor := (cell_row_bounds hN E heta j ht hprofile hshort).1
  have hUpos : 0 < Q / (fullPrefix t : ℝ) := (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _).trans_le hUfloor
  have hbpos : 0 < fullPrefix t := by
    by_contra! h
    rw [Nat.le_zero.mp h, Nat.cast_zero, div_zero] at hUpos
    exact (lt_irrefl 0) hUpos
  have ht' := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro q hq
  have hq' := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hcop : (fullPrefix t * q.1 * q.2).Coprime N :=
    ((subproduct_coprime_target ht' Finset.univ).mul_left (mem_primeWindow.mp hq'.1).2.1).mul_left
      (mem_primeWindow.mp hq'.2).2.1
  rw [manuscriptNativePairAPPart_all, if_pos hcop]
  exact hup hEven Q (fullPrefix t) hbpos hQN hUfloor i q hq

/-- Each active positive-pair coefficient has the original strict cap on
the full modulus, with six distinct marked primes in its prefix. -/
theorem cell_seedPair_native_scope {n N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    {t : Four} (ht : t ∈ (ordinaryTuples n N E).filter (fun u => coordinates N u ∈ cell n j))
    (i : Fin 2) {q : ℕ × ℕ} {k cap : ℕ} {y : ℝ} :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    let Q := (N : ℝ) ^ level
    let b := fullPrefix t
    let m := b * q.1 * q.2
    let rho := actualSmallRosserPlus (m * N) cap y (Q / m)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    q ∈ seedPairPrimes N Q b i → rho k ≠ 0 →
    Squarefree (m * k) ∧ (m * k).Coprime N ∧
      ((m * k : ℕ) : ℝ) < (N : ℝ) ^ (153 / 256 : ℝ) ∧ |rho k| ≤ 1 := by
  intro B p level Q b m rho hshort hq hk
  obtain ⟨hprofile, hlevel⟩ := cell_level_bounds heta j hordinary
  obtain ⟨hUfloor, hrow, hwall⟩ := cell_row_bounds hN E heta j ht hprofile hshort
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hU : 1 < Q / (b : ℝ) := (Real.one_lt_rpow hNr (by norm_num)).trans_le hUfloor
  have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hq' := Finset.mem_filter.mp hq
  have h₁ := mem_primeWindow.mp (Finset.mem_product.mp hq'.1).1
  have h₂ := mem_primeWindow.mp (Finset.mem_product.mp hq'.1).2
  have hlarge : (q.2 : ℝ) < cutoff Q b (11 / 5) := by
    have h := h₂.2.2.2
    fin_cases i
    · exact h.trans_le (Real.rpow_le_rpow_of_exponent_le hU.le
        (show (1 / (29 / 10 : ℝ)) ≤ 1 / (11 / 5 : ℝ) by norm_num))
    · exact h.trans_le (Real.rpow_le_rpow_of_exponent_le hU.le
        (show (1 / (61 / 25 : ℝ)) ≤ 1 / (11 / 5 : ℝ) by norm_num))
  have hq₂slots (l : Fin 4) : (q.2 : ℝ) < slots t l := by
    have hmin : t.1.1 ≤ slots t l := (slots_strictAnti hs).antitone (Fin.le_last l)
    exact hlarge.trans_le (hwall.trans (hrow.trans (by exact_mod_cast hmin)))
  have hqb (s : ℕ) (hp : s.Prime) (hle : s ≤ q.2) : s.Coprime b := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨l, _, hl⟩ := (hp.prime.dvd_finsetProd_iff (slots t)).mp hd
    have hsl : s < slots t l := hle.trans_lt (by exact_mod_cast hq₂slots l)
    exact hsl.ne ((Nat.prime_dvd_prime_iff_eq hp (slots_prime hs l)).mp hl)
  have hq₁q₂ : q.2.Coprime q.1 :=
    h₂.1.coprime_iff_not_dvd.mpr (fun hd =>
      (Nat.not_le_of_gt hq'.2) (Nat.le_of_dvd h₁.1.pos hd))
  have hmsf : Squarefree m :=
    (Nat.squarefree_mul ((hqb q.2 h₂.1 le_rfl).mul_right hq₁q₂).symm).mpr
      ⟨(Nat.squarefree_mul (hqb q.1 h₁.1 hq'.2.le).symm).mpr
        ⟨U1011OriginalFifteenTopFourUniqueness.fullPrefix_squarefree hs, h₁.1.squarefree⟩,
        h₂.1.squarefree⟩
  have hmN : m.Coprime N :=
    ((subproduct_coprime_target hs Finset.univ).mul_left h₁.2.1).mul_left h₂.2.1
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos
    (Finset.prod_pos (fun l _ => (slots_prime hs l).pos)) h₁.1.pos) h₂.1.pos
  have ha := actualSmallRosserPlus_active hk
  have hsf := actualSmallRosserSupport_squarefree _ _ _ ha.1
  have hcop := actualSmallRosserSupport_coprime_target _ _ _ ha.1
  have hkm : k.Coprime m := hcop.of_dvd_right (dvd_mul_right _ _)
  have hkN : k.Coprime N := hcop.of_dvd_right (dvd_mul_left _ _)
  refine ⟨(Nat.squarefree_mul hkm.symm).mpr ⟨hmsf, hsf⟩, hmN.mul_left hkN, ?_,
    actualSmallRosserPlus_abs_le_one _ _ _ _ _⟩
  rw [Nat.cast_mul]
  exact ((mul_comm (m : ℝ) (k : ℝ)).trans_lt ((lt_div_iff₀ (Nat.cast_pos.mpr hm)).mp ha.2.1)).trans
    (Real.rpow_lt_rpow_of_exponent_lt hNr hlevel)

theorem cell_gammaFiveSix_native_scope {n N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    {t : Four} (ht : t ∈ (ordinaryTuples n N E).filter (fun u => coordinates N u ∈ cell n j))
    (i : Fin 2) {q : ℕ × ℕ} {k : ℕ} :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    let Q := (N : ℝ) ^ level
    let b := fullPrefix t
    let m := b * q.1 * q.2
    let z := cutoff Q b (227 / 50)
    let rho := actualSmallRosserPlus (m * N) ⌈z⌉₊ (pairChildCutoff Q b q) (Q / m)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    q ∈ seedOrdinaryPairPrimes N Q b i → rho k ≠ 0 →
    Squarefree (m * k) ∧ (m * k).Coprime N ∧
      ((m * k : ℕ) : ℝ) < (N : ℝ) ^ (153 / 256 : ℝ) ∧ |rho k| ≤ 1 := by
  intro B p level Q b m z rho hshort hq hk
  exact cell_seedPair_native_scope hN heta j hordinary ht i hshort (Finset.mem_filter.mp hq).1 hk

abbrev PairLabel := Σ _ : Four, Σ _ : Fin 2, ℕ × ℕ

def pairModulus (j : PairLabel) : ℕ := fullPrefix j.1 * j.2.2.1 * j.2.2.2

def pairSlot (j : PairLabel) : Fin 6 → ℕ :=
  ![slots j.1 0, slots j.1 1, slots j.1 2, slots j.1 3, j.2.2.1, j.2.2.2]

theorem pairModulus_eq_prod (j : PairLabel) : (∏ i, pairSlot j i) = pairModulus j := by
  simp only [pairSlot, pairModulus, fullPrefix, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  change _ = (slots j.1 0 * (slots j.1 1 * (slots j.1 2 * (slots j.1 3 * 1)))) * j.2.2.1 * j.2.2.2
  ring

theorem pairLabel_eq_of_tag_slot {j k : PairLabel}
    (hi : j.2.1 = k.2.1) (h : pairSlot j = pairSlot k) : j = k := by
  have hs (i : Fin 6) := congrFun h i
  have ht : j.1 = k.1 := U1011OriginalSixteenNativeHarmonic.slots_injective (by
    funext i
    fin_cases i
    · exact hs 0
    · exact hs 1
    · exact hs 2
    · exact hs 3)
  have hp : j.2.2 = k.2.2 := Prod.ext (hs 4) (hs 5)
  exact Sigma.ext ht (heq_of_eq (Sigma.ext hi (heq_of_eq hp)))

theorem pairSlot_prime_floor {N : ℕ} {Q : ℝ} {E : ℕ × ℕ → Prop} {u : PairLabel}
    (hN : 1 < N) (ht : u.1 ∈ P5U1011JointOverlap.jointSelector N E)
    (hU : (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / fullPrefix u.1) {tag : Fin 2}
    (hp : u.2.2 ∈ seedPairPrimes N Q (fullPrefix u.1) tag) (i : Fin 6) :
    (pairSlot u i).Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (pairSlot u i : ℝ) := by
  have hp' := Finset.mem_filter.mp hp
  obtain ⟨hs, hl⟩ := Finset.mem_product.mp hp'.1
  have hs' := mem_primeWindow.mp hs
  have hl' := mem_primeWindow.mp hl
  have hz := pairCutoff_floor hN hU
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hslots (k : Fin 4) : (slots u.1 k).Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (slots u.1 k : ℝ) :=
    ⟨slots_prime ht k, (Real.rpow_le_rpow_of_exponent_le hNr (by norm_num [a])).trans
      (joint_slot_floor hN ht k)⟩
  fin_cases i
  · exact hslots 0
  · exact hslots 1
  · exact hslots 2
  · exact hslots 3
  · exact ⟨hs'.1, hz.trans hs'.2.2.1⟩
  · exact ⟨hl'.1, (hz.trans hs'.2.2.1).trans (by exact_mod_cast hp'.2.le)⟩

/-- Classical distribution on the actual six marks, valid for subwindows
of the same physical pair cells and their own upper coefficients. -/
theorem exists_cell_seedPair_short_paid {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (P : ℕ → ℝ → ℕ → Fin 2 → Finset (ℕ × ℕ))
    (cap : ℕ → ℝ → ℕ → ℕ) (cut : ℝ → ℕ → ℕ × ℕ → ℝ) (tag : Fin 2 → Fin 2)
    (hsub : ∀ (N : ℕ) (Q : ℝ) (b : ℕ), 1 < Q / (b : ℝ) → ∀ i, P N Q b i ⊆ seedPairPrimes N Q b (tag i))
    (reserve : ℝ) (hreserve : 0 < reserve) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ N : ℕ in atTop,
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      |seedPairAPPart P cap cut N Q D (fun m => m ≤ panModulusCutoff N X)| ≤
        reserve * singularNormalization N := by
  intro B p level hshort
  have hprofile := (cell_level_bounds heta j hordinary).1
  let Q (N : ℕ) := (N : ℝ) ^ level
  let S (N : ℕ) (F : ℕ × ℕ → Prop) := (ordinaryTuples n N F).filter (fun t => coordinates N t ∈ cell n j)
  let labels (N : ℕ) (F : ℕ × ℕ → Prop) : Finset PairLabel :=
    (S N F).sigma fun t => (Finset.univ : Finset (Fin 2)).sigma fun i => P N (Q N) (fullPrefix t) i
  have hselector (N : ℕ) (F : ℕ × ℕ → Prop) : S N F ⊆ P5U1011JointOverlap.jointSelector N F :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hfloor (N : ℕ) (F : ℕ × ℕ → Prop) (hN : 1 < N) (u : PairLabel)
      (hu : u ∈ labels N F) (i : Fin 6) :
      (pairSlot u i).Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ (pairSlot u i : ℝ) := by
    obtain ⟨ht, hu⟩ := Finset.mem_sigma.mp hu
    have hUfloor := (cell_row_bounds hN F heta j ht hprofile hshort).1
    have hU : 1 < Q N / (fullPrefix u.1 : ℝ) :=
      (Real.one_lt_rpow (by exact_mod_cast hN) (by norm_num)).trans_le hUfloor
    exact pairSlot_prime_floor hN (hselector N F ht) hUfloor
      (hsub N (Q N) (fullPrefix u.1) hU u.2.1 (Finset.mem_sigma.mp hu).2) i
  obtain ⟨X, hX, hpaid⟩ := exists_native_pair_short_paid labels pairModulus
    (fun u => u.2.1) pairSlot (fun N u => cap N (Q N) (fullPrefix u.1))
    (fun N u => cut (Q N) (fullPrefix u.1) u.2.2)
    (fun N u => Q N / (pairModulus u : ℝ)) pairModulus_eq_prod
    (fun _ _ _ _ _ _ => pairLabel_eq_of_tag_slot) hfloor reserve hreserve
  refine ⟨X, hX, ?_⟩
  filter_upwards [hpaid] with N h
  have hprefix : Set.InjOn fullPrefix (S N E : Set Four) :=
    prefix_injOn_joint.mono (hselector N E)
  change |seedPairAPPart P cap cut N (Q N) ((S N E).image fullPrefix) _| ≤ _
  simpa only [seedPairAPPart, Finset.sum_image hprefix, labels, Finset.sum_sigma, pairModulus] using h E

/-- Classical distribution pays the short portion of the actual positive pair remainders. -/
theorem exists_cell_gammaFiveSix_long {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon reserve : ℝ) (hepsilon : 0 < epsilon) (hreserve : 0 < reserve) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ N : ℕ in atTop, Even N →
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      gammaFiveTwentyOne N Q D ≤
        (1 + epsilon) * gammaFiveSixTheta N Q D + gammaFiveSixLongAP N Q D X +
          gammaFiveCorner N Q D + gammaSevenTwentyOne N Q D + reserve * singularNormalization N := by
  intro B p level hshort
  obtain ⟨X, hX, hpaid⟩ := exists_cell_seedPair_short_paid E heta j hordinary
    seedOrdinaryPairPrimes (fun _ Q b => ⌈cutoff Q b (227 / 50)⌉₊) pairChildCutoff id
    (fun _ _ _ _ _ => Finset.filter_subset _ _) reserve hreserve hshort
  refine ⟨X, hX, ?_⟩
  filter_upwards [eventually_cell_gammaFiveSix_upper E heta j hordinary epsilon hepsilon hshort,
    hpaid] with N hupper hpay
  intro hEven
  dsimp only at hpay ⊢
  let Q := (N : ℝ) ^ level
  let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
  let D := S.image fullPrefix
  have hsplit : gammaFiveSixAPPart N Q D (fun _ => True) =
      gammaFiveSixAPPart N Q D (fun m => m ≤ panModulusCutoff N X) +
        gammaFiveSixLongAP N Q D X := seedPairAPPart_split _ _ _ _ _ _ _
  have hu := hupper hEven
  change gammaFiveTwentyOne N Q D ≤ (1 + epsilon) * gammaFiveSixTheta N Q D +
    gammaFiveSixAPPart N Q D (fun _ => True) +
    gammaFiveCorner N Q D + gammaSevenTwentyOne N Q D at hu
  rw [hsplit] at hu
  change gammaFiveTwentyOne N Q D ≤
    (1 + epsilon) * gammaFiveSixTheta N Q D + gammaFiveSixLongAP N Q D X +
    gammaFiveCorner N Q D + gammaSevenTwentyOne N Q D + reserve * singularNormalization N
  change |gammaFiveSixAPPart N Q D (fun m => m ≤ panModulusCutoff N X)| ≤ _ at hpay
  exact (le_trans hu (by linarith only [(abs_le.mp hpay).2]))

private theorem seedOrdinaryPairPrimes_coordinates {N b : ℕ} {Q : ℝ} (hU : 1 < Q / (b : ℝ))
    {i : Fin 2} {p : ℕ × ℕ} (hp : p ∈ seedOrdinaryPairPrimes N Q b i) :
    let x := pairPointAt (Q / b) p
    ordinaryPairClosed i x ∧ ∀ k, x k < 25 / 61 := by
  let U := Q / (b : ℝ)
  let x := pairPointAt U p
  have hU0 := zero_lt_one.trans hU
  have hl := Real.log_pos hU
  obtain ⟨hp, hwall⟩ := Finset.mem_filter.mp hp
  obtain ⟨hw, hord⟩ := Finset.mem_filter.mp hp
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hw
  have hs := mem_primeWindow.mp h₁
  have ht := mem_primeWindow.mp h₂
  have hbelow {s : ℝ} {r : ℕ} (h : cutoff Q b s ≤ (r : ℝ)) :
      1 / s ≤ Real.log (r : ℝ) / Real.log U := by
    apply (le_div_iff₀ hl).mpr
    change U ^ (1 / s) ≤ (r : ℝ) at h
    have h' := Real.log_le_log (Real.rpow_pos_of_pos hU0 _) h
    rwa [Real.log_rpow hU0] at h'
  have habove {s : ℝ} {r : ℕ} (hr : r.Prime) (h : (r : ℝ) < cutoff Q b s) :
      Real.log (r : ℝ) / Real.log U < 1 / s := by
    apply (div_lt_iff₀ hl).mpr
    change (r : ℝ) < U ^ (1 / s) at h
    have h' := Real.log_lt_log (Nat.cast_pos.mpr hr.pos) h
    rwa [Real.log_rpow hU0] at h'
  have hlo : 50 / 227 ≤ x 0 := by
    simpa only [x, pairPointAt, Matrix.cons_val_zero,
      show (1 / (227 / 50 : ℝ)) = 50 / 227 by norm_num] using hbelow hs.2.2.1
  have horder : x 0 < x 1 :=
    div_lt_div_of_pos_right (Real.log_lt_log (Nat.cast_pos.mpr hs.1.pos) (by exact_mod_cast hord)) hl
  refine ⟨(ordinaryPairClosed_iff i x).mpr ?_, ?_⟩
  · fin_cases i
    · have htop : x 1 < 10 / 29 := by
        change Real.log (p.2 : ℝ) / Real.log U < 10 / 29
        simpa only [show (1 / (29 / 10 : ℝ)) = 10 / 29 by norm_num] using
          habove (s := 29 / 10) ht.1 ht.2.2.2
      have hw := (seed_pair_wall_iff hs.1.pos ht.1.pos hU).mp
        (hwall.resolve_left (by decide))
      refine ⟨hlo, horder.le, htop.le, ?_⟩
      change 2 * (Real.log (p.1 : ℝ) / Real.log U) + Real.log (p.2 : ℝ) / Real.log U ≤ 1
      linarith only [hw]
    · have htop₁ : x 0 < 100 / 353 := by
        change Real.log (p.1 : ℝ) / Real.log U < 100 / 353
        simpa only [show (1 / (353 / 100 : ℝ)) = 100 / 353 by norm_num] using
          habove (s := 353 / 100) hs.1 hs.2.2.2
      have hlo₂ : 10 / 29 ≤ x 1 := by
        change 10 / 29 ≤ Real.log (p.2 : ℝ) / Real.log U
        simpa only [show (1 / (29 / 10 : ℝ)) = 10 / 29 by norm_num] using
          hbelow (s := 29 / 10) ht.2.2.1
      have htop₂ : x 1 < 25 / 61 := by
        change Real.log (p.2 : ℝ) / Real.log U < 25 / 61
        simpa only [show (1 / (61 / 25 : ℝ)) = 25 / 61 by norm_num] using
          habove (s := 61 / 25) ht.1 ht.2.2.2
      exact ⟨hlo, htop₁.le, hlo₂, htop₂.le⟩
  · have htop₂ : x 1 < 25 / 61 := by
      fin_cases i
      · exact (habove ht.1 ht.2.2.2).trans (by norm_num)
      · exact (habove ht.1 ht.2.2.2).trans_le (by norm_num)
    exact Fin.forall_fin_two.mpr ⟨horder.trans htop₂, htop₂⟩

theorem eventually_cell_seedPairTheta_upper {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (P : ℕ → ℝ → ℕ → Fin 2 → Finset (ℕ × ℕ)) (tag : Fin 2 → Fin 2) (I : Fin 2 → ℝ)
    (hsub : ∀ (N : ℕ) (Q : ℝ) (b : ℕ), 1 < Q / (b : ℝ) → ∀ i, P N Q b i ⊆ seedPairPrimes N Q b (tag i))
    (epsilon : ℝ)
    (hharm : ∀ i : Fin 2, ∃ T : ℝ, 1 < T ∧ ∀ (N : ℕ) (Q : ℝ) (b : ℕ), T ≤ Q / (b : ℝ) →
      ∑ q ∈ P N Q b i, ordinaryPairWeight (Q / b) q ≤ I i + epsilon / 2) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop,
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      seedPairTheta P N Q D ≤
        ((∑ i : Fin 2, I i) + epsilon) * Theta N Q D (fun _ => 1) := by
  intro B p level hshort
  have hprofile := (cell_level_bounds heta j hordinary).1
  choose T hT harm using hharm
  have hUa : Tendsto (fun N : ℕ => (N : ℝ) ^ (417 / 5000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hEta : Tendsto (fun N : ℕ => (N : ℝ) ^ (a / (227 / 50))) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [a])).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, hUa.eventually (eventually_ge_atTop (max (T 0) (T 1))),
    hEta.eventually (eventually_ge_atTop (3 : ℝ))] with N hN hNa hNeta
  intro Q S D
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  have hli : 0 ≤ logarithmicIntegral N :=
    (by positivity : (0 : ℝ) ≤ N / (2 * Real.log (N : ℝ))).trans (box_trueLi_lower hN)
  have hsum : Theta N Q D (fun _ => 1) = ∑ b ∈ D, Theta N Q {b} (fun _ => 1) := by
    simp only [Theta, Finset.sum_singleton, one_mul, Finset.mul_sum]
  rw [hsum, Finset.mul_sum]
  unfold seedPairTheta
  apply Finset.sum_le_sum
  intro b hb
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
  let b := fullPrefix t
  let U := Q / (b : ℝ)
  let theta := Theta N Q {b} (fun _ => 1)
  have hUfloor := (cell_row_bounds hN1 E heta j ht hprofile hshort).1
  have hU : 1 < U := (Real.one_lt_rpow hNr (by norm_num)).trans_le hUfloor
  have hsel := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hbpos : 0 < b := Finset.prod_pos (fun l _ => (slots_prime hsel l).pos)
  have htheta : 0 ≤ theta := by
    have hC := (wuSingularSeries_pos _ (Nat.mul_pos hbpos (by omega : 0 < N))).le
    have hlog := (Real.log_pos hU).le
    simp only [theta, Theta, Finset.sum_singleton, one_mul]
    exact mul_nonneg (by positivity) (div_nonneg hC (mul_nonneg (Nat.cast_nonneg _) hlog))
  have hz := pairCutoff_floor hN1 hUfloor
  change (∑ i : Fin 2, ∑ q ∈ P N Q b i, Theta N Q {b * q.1 * q.2} (fun _ => 1)) ≤
    ((∑ i : Fin 2, I i) + epsilon) * theta
  calc
    _ ≤ ∑ i : Fin 2, theta * (I i + epsilon / 2) := by
      apply Finset.sum_le_sum
      intro i _
      let W := P N Q b i
      have hTU : T i ≤ U := by
        fin_cases i
        · exact ((le_max_left _ _).trans hNa).trans hUfloor
        · exact ((le_max_right _ _).trans hNa).trans hUfloor
      refine (show (∑ q ∈ W, Theta N Q {b * q.1 * q.2} (fun _ => 1)) ≤
        theta * ∑ q ∈ W, ordinaryPairWeight U q from ?_).trans
        (mul_le_mul_of_nonneg_left (harm i N Q b hTU) htheta)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q hq
      have hq' := Finset.mem_filter.mp (hsub N Q b hU i hq)
      obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq'.1
      have hs := mem_primeWindow.mp hq₁
      have ht := mem_primeWindow.mp hq₂
      have hc : (b * q.1 * q.2).Coprime N :=
        ((subproduct_coprime_target hsel Finset.univ).mul_left hs.2.1).mul_left ht.2.1
      have hp₁ : (2 : ℝ) < q.1 := (by norm_num : (2 : ℝ) < 3).trans_le (hNeta.trans (hz.trans hs.2.2.1))
      have hp₂ : (2 : ℝ) < q.2 := hp₁.trans (by exact_mod_cast hq'.2)
      have hlarge : (q.2 : ℝ) ≤ U ^ (25 / 61 : ℝ) := by
        have hh := ht.2.2.2.le
        have hj : tag i = 0 ∨ tag i = 1 := by omega
        rcases hj with hj | hj
        · rw [hj] at hh
          exact hh.trans (Real.rpow_le_rpow_of_exponent_le hU.le
            (show (1 / (29 / 10 : ℝ)) ≤ 25 / 61 by norm_num))
        · rw [hj] at hh
          change (q.2 : ℝ) ≤ U ^ (1 / (61 / 25 : ℝ)) at hh
          simpa only [show (1 / (61 / 25 : ℝ)) = 25 / 61 by norm_num] using hh
      have hlog := Real.log_pos hU
      have htop : pairPointAt U q 1 ≤ 25 / 61 := by
        have hh := Real.log_le_log (Nat.cast_pos.mpr ht.1.pos) hlarge
        rw [Real.log_rpow (zero_lt_one.trans hU)] at hh
        exact (div_le_iff₀ hlog).mpr hh
      have hord : pairPointAt U q 0 ≤ pairPointAt U q 1 :=
        div_le_div_of_nonneg_right
          (Real.log_le_log (Nat.cast_pos.mpr hs.1.pos) (by exact_mod_cast hq'.2.le)) hlog.le
      exact ordinaryPairTheta_le hN hbpos hU hs.1 ht.1 (by exact_mod_cast hp₁) (by exact_mod_cast hp₂) hc
        (by linarith only [htop, hord])
    _ = _ := by simp only [Fin.sum_univ_two]; ring

/-- The ordinary Γ5 and Γ6 child main terms are bounded by their original
open-domain integrals against the actual common-level parent main term. -/
theorem eventually_cell_gammaFiveSixTheta_upper {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop,
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      let D := S.image fullPrefix
      gammaFiveSixTheta N Q D ≤
        ((∑ i : Fin 2, manuscriptWSeedOrdinaryPairIntegral i) + epsilon) * Theta N Q D (fun _ => 1) := by
  apply eventually_cell_seedPairTheta_upper E heta j hordinary
    seedOrdinaryPairPrimes id manuscriptWSeedOrdinaryPairIntegral
    (fun _ _ _ _ _ => Finset.filter_subset _ _) epsilon
  intro i
  obtain ⟨T, hT, h⟩ := exists_ordinaryPairHarmonic_upper i (epsilon / 2) (half_pos hepsilon)
  refine ⟨T, hT, fun N Q b hU => h (Q / b) hU _ ?_⟩
  intro q hq
  have hp := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  exact ⟨(mem_primeWindow.mp hp.1).1, (mem_primeWindow.mp hp.2).1,
    seedOrdinaryPairPrimes_coordinates (hT.trans_le hU) hq⟩

/-- The actual four-prefix short-seed count after paying the short moduli
of the first four terms and the two ordinary positive pair windows. -/
theorem exists_cell_short_seed_with_ordinary_pairs {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon reserve : ℝ) (hepsilon : 0 < epsilon) (hreserve : 0 < reserve) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ level + beta < 153 / 256 ∧
      beta ^ 2 ≤ (417 / 5000 : ℝ) / (227 / 50) ∧
      ∃ X₁ X₂ X₃ : ℝ, 0 < X₁ ∧ 0 < X₂ ∧ 0 < X₃ ∧ ∀ᶠ N : ℕ in atTop, Even N →
        let Q := (N : ℝ) ^ level
        let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
        let D := S.image fullPrefix
        5 * (∑ t ∈ S, U11Adaptive.weight N t) ≤
          (4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) -
            (∑ i : Fin 3, P2EnhancedSingletonBaseIntegral.singletonBase (227 / 50) (singletonArgs i)) +
            epsilon + (1 + epsilon) * ((∑ i : Fin 2, manuscriptWSeedOrdinaryPairIntegral i) + epsilon)) *
              Theta N Q D (fun _ => 1) + gammaFiveCorner N Q D + gammaSevenTwentyOne N Q D +
          (gammaOneLongAP N Q D X₁ - gammaTwoFourLongAP N Q D beta X₂ + gammaFiveSixLongAP N Q D X₃) +
          reserve * singularNormalization N := by
  intro B p level hshort
  obtain ⟨beta, hβ, hβ8, hβlevel, hβfloor, X₁, X₂, hX₁, hX₂, hfirst⟩ :=
    exists_cell_short_seed_with_first_four E heta j hordinary epsilon (reserve / 2) hepsilon
      (half_pos hreserve) hshort
  obtain ⟨X₃, hX₃, hpairs⟩ :=
    exists_cell_gammaFiveSix_long E heta j hordinary epsilon (reserve / 2) hepsilon
      (half_pos hreserve) hshort
  refine ⟨beta, hβ, hβ8, hβlevel, hβfloor, X₁, X₂, X₃, hX₁, hX₂, hX₃, ?_⟩
  have hmean := eventually_cell_gammaFiveSixTheta_upper E heta j hordinary epsilon hepsilon hshort
  filter_upwards [hfirst, hpairs, hmean] with N hf hp hm
  intro he
  have hf' := hf he
  have hp' := hp he
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1 + epsilon by positivity)
  dsimp only at hf' hp' hm' ⊢
  linarith only [hf', hp', hm']

end

end ImbalancedChen.P5Z.U1011OriginalSameQSeed
