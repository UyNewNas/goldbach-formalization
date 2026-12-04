import ImbalancedChen.P5ZU1011OriginalSameQSeedCorner
import ImbalancedChen.P5U6ManuscriptMovingPairs

/-! The two moving-cutoff pair counts of the original 21-term seed. -/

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
open P2EnhancedPrefixMaskDefect (quotientCarrier)
open P2EnhancedTwentyOneQuotientFinite (quotientPrefixTerm quotientSwitched)
open P5U6CausalLevelGeometry (a seed_pair_geometry nativeUpperRemainder manuscriptNativePairAPPart_all
  pairPointAt movingPairClosed movingPairClosed_iff exists_movingPairHarmonic_upper
  manuscriptWSeedMovingPairIntegral manuscriptWSeedMovingPairIntegral_eq_frozen
  manuscriptWSeedOrdinaryPairIntegral)
open P5OriginalCoefficientArithmetic (K0)
open P2SeedOmegaLiteralFibre (omegaCap ordinaryTriangle ordinaryRectangle a1 a2)
open P2SeedOmegaLiteralFunctional (badMassLog)
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

/-- Γ7 stays in the first band. Γ8 joins the first and second bands. -/
def seedMovingPairPrimes (N : ℕ) (Q : ℝ) (b : ℕ) (i : Fin 2) : Finset (ℕ × ℕ) :=
  let z := cutoff Q b
  let P := primeWindow N (z (227 / 50)) (z (353 / 100))
  let R := if i = 0 then P else primeWindow N (z (353 / 100)) (z (29 / 10))
  (P ×ˢ R).filter (fun p => p.1 < p.2)

private def pairWord : (ℕ × ℕ) ↪ List ℕ :=
  ⟨fun p => [p.1, p.2], fun p q h => by
    simp only [List.cons.injEq, and_true] at h
    exact Prod.ext h.1 h.2⟩

private theorem seed_cutoff_mono {Q : ℝ} {b : ℕ} (hU : 1 ≤ Q / (b : ℝ)) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) : cutoff Q b t ≤ cutoff Q b s :=
  Real.rpow_le_rpow_of_exponent_le hU (one_div_le_one_div_of_le hs hst)

theorem seedMovingPairPrimes_subset {N b : ℕ} {Q : ℝ} (hU : 1 ≤ Q / (b : ℝ)) (i : Fin 2) :
    seedMovingPairPrimes N Q b i ⊆ seedPairPrimes N Q b 0 := by
  let z := cutoff Q b
  have hab : z (227 / 50) ≤ z (353 / 100) := seed_cutoff_mono hU (by norm_num) (by norm_num)
  have hbc : z (353 / 100) ≤ z (29 / 10) := seed_cutoff_mono hU (by norm_num) (by norm_num)
  intro p hp
  obtain ⟨hp, hord⟩ := Finset.mem_filter.mp hp
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
  obtain ⟨hp₁, hc₁, hlo₁, hhi₁⟩ := mem_primeWindow.mp h₁
  have h₂' : p.2 ∈ primeWindow N (z (227 / 50)) (z (29 / 10)) := by
    fin_cases i
    · obtain ⟨hp₂, hc₂, hlo₂, hhi₂⟩ := mem_primeWindow.mp (show p.2 ∈ primeWindow N
        (z (227 / 50)) (z (353 / 100)) from h₂)
      exact mem_primeWindow.mpr ⟨hp₂, hc₂, hlo₂, hhi₂.trans_le hbc⟩
    · obtain ⟨hp₂, hc₂, hlo₂, hhi₂⟩ := mem_primeWindow.mp (show p.2 ∈ primeWindow N
        (z (353 / 100)) (z (29 / 10)) from h₂)
      exact mem_primeWindow.mpr ⟨hp₂, hc₂, hab.trans hlo₂, hhi₂⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨mem_primeWindow.mpr ⟨hp₁, hc₁, hlo₁, hhi₁.trans_le hbc⟩, h₂'⟩, hord⟩

private theorem moving_words_eq (N b : ℕ) (Q : ℝ) (hU : 1 ≤ Q / (b : ℝ)) (i : Fin 2) :
    let z := cutoff Q b
    let colour := secondFunctionalMotherColour (z (353 / 100)) (z (29 / 10)) (z (61 / 25))
    (secondFunctionalMotherTuples (primeWindow N (z (227 / 50)) (z (11 / 5))) 2).filter
      (fun w => w.map colour = [0, i.val]) = (seedMovingPairPrimes N Q b i).map pairWord := by
  intro z colour
  have hab : z (227 / 50) ≤ z (353 / 100) := seed_cutoff_mono hU (by norm_num) (by norm_num)
  have hbf : z (353 / 100) ≤ z (11 / 5) := seed_cutoff_mono hU (by norm_num) (by norm_num)
  have hcf : z (29 / 10) ≤ z (11 / 5) := seed_cutoff_mono hU (by norm_num) (by norm_num)
  have h0 (p : ℕ) : colour p = 0 ↔ (p : ℝ) < z (353 / 100) := by
    unfold colour secondFunctionalMotherColour
    split_ifs <;> simp_all
  have h1 (p : ℕ) : colour p = 1 ↔ z (353 / 100) ≤ (p : ℝ) ∧ (p : ℝ) < z (29 / 10) := by
    unfold colour secondFunctionalMotherColour
    split_ifs <;> simp_all [not_lt]
  have hlast (p : ℕ) : p ∈ (if i = 0 then primeWindow N (z (227 / 50)) (z (353 / 100))
        else primeWindow N (z (353 / 100)) (z (29 / 10))) ↔
      p ∈ primeWindow N (z (227 / 50)) (z (11 / 5)) ∧ colour p = i.val := by
    fin_cases i
    · change p ∈ primeWindow N (z (227 / 50)) (z (353 / 100)) ↔
        p ∈ primeWindow N (z (227 / 50)) (z (11 / 5)) ∧ colour p = 0
      simp only [h0, mem_primeWindow]
      exact ⟨fun ⟨hp, hc, hlo, hhi⟩ => ⟨⟨hp, hc, hlo, hhi.trans_le hbf⟩, hhi⟩,
        fun ⟨⟨hp, hc, hlo, _⟩, hhi⟩ => ⟨hp, hc, hlo, hhi⟩⟩
    · change p ∈ primeWindow N (z (353 / 100)) (z (29 / 10)) ↔
        p ∈ primeWindow N (z (227 / 50)) (z (11 / 5)) ∧ colour p = 1
      simp only [h1, mem_primeWindow]
      exact ⟨fun ⟨hp, hc, hlo, hhi⟩ => ⟨⟨hp, hc, hab.trans hlo, hhi.trans_le hcf⟩, hlo, hhi⟩,
        fun ⟨⟨hp, hc, _, _⟩, hlo, hhi⟩ => ⟨hp, hc, hlo, hhi⟩⟩
  have hfirst (p : ℕ) : p ∈ primeWindow N (z (227 / 50)) (z (353 / 100)) ↔
      p ∈ primeWindow N (z (227 / 50)) (z (11 / 5)) ∧ colour p = 0 := by
    simp only [h0, mem_primeWindow]
    exact ⟨fun ⟨hp, hc, hlo, hhi⟩ => ⟨⟨hp, hc, hlo, hhi.trans_le hbf⟩, hhi⟩,
      fun ⟨⟨hp, hc, hlo, _⟩, hhi⟩ => ⟨hp, hc, hlo, hhi⟩⟩
  ext w
  constructor
  · intro hw
    obtain ⟨ht, hc⟩ := Finset.mem_filter.mp hw
    obtain ⟨hlen, horder, hwins⟩ := (secondFunctionalMother_tuple_mem _ _ _).mp ht
    obtain ⟨p, r, rfl⟩ := List.length_eq_two.mp hlen
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hc
    exact Finset.mem_map.mpr ⟨(p, r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(hfirst p).mpr ⟨hwins p (by simp), hc.1⟩, (hlast r).mpr ⟨hwins r (by simp), hc.2⟩⟩,
      List.pairwise_pair.mp horder⟩, rfl⟩
  · intro hw
    obtain ⟨⟨p, r⟩, hp, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨hp, hord⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp, hr⟩ := Finset.mem_product.mp hp
    obtain ⟨hpw, hpc⟩ := (hfirst p).mp hp
    obtain ⟨hrw, hrc⟩ := (hlast r).mp hr
    change [p, r] ∈ _
    exact Finset.mem_filter.mpr ⟨(secondFunctionalMother_tuple_mem _ _ _).mpr
      ⟨rfl, List.pairwise_pair.mpr hord, by simp [hpw, hrw]⟩, by simp [hpc, hrc]⟩

private def movingPairCount (N b : ℕ) (p : ℕ × ℕ) : ℝ :=
  sieveCount N (b * p.1 * p.2) (b * N) p.1

/-- The quotient occurrences Γ9 through Γ21 preserve the original word dictionary. -/
def gammaNineTwentyOne (N : ℕ) (Q : ℝ) (D : Finset ℕ) : ℝ :=
  ∑ b ∈ D,
    let z := cutoff Q b
    ((secondFunctionalMotherPrefixIndices.drop 2).map fun i =>
      ((secondFunctionalMotherGammaWords i).map
        (quotientPrefixTerm N b N (z (227 / 50)) (z (353 / 100)) (z (29 / 10))
          (z (61 / 25)) (z (11 / 5)))).sum).sum

private theorem moving_quotientTerm_eq (N b : ℕ) (Q : ℝ) (hU : 1 ≤ Q / (b : ℝ)) (i : Fin 2) :
    let z := cutoff Q b
    quotientPrefixTerm N b N (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5))
      [0, i.val] = ∑ p ∈ seedMovingPairPrimes N Q b i, movingPairCount N b p := by
  intro z
  unfold quotientPrefixTerm
  rw [← Finset.sum_filter]
  change ∑ w ∈ (secondFunctionalMotherTuples (primeWindow N (z (227 / 50)) (z (11 / 5))) 2).filter
      (fun w => w.map (secondFunctionalMotherColour (z (353 / 100)) (z (29 / 10)) (z (61 / 25))) =
        [0, i.val]), ((quotientCarrier N b w).card : ℝ) = _
  rw [moving_words_eq N b Q hU i, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p _
  change ((sieveCarrier N (b * [p.1, p.2].prod) (b * N) p.1).card : ℝ) = movingPairCount N b p
  simp only [movingPairCount, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, sieveCount, Int.cast_natCast]

/-- The exact finite quotient split at Γ8, including the moving cutoff p. -/
theorem gammaSevenTwentyOne_split (N : ℕ) (Q : ℝ) (D : Finset ℕ)
    (hU : ∀ b ∈ D, 1 ≤ Q / (b : ℝ)) :
    gammaSevenTwentyOne N Q D =
      (∑ b ∈ D, ∑ i : Fin 2, ∑ p ∈ seedMovingPairPrimes N Q b i, movingPairCount N b p) +
        gammaNineTwentyOne N Q D := by
  simp only [gammaSevenTwentyOne, gammaNineTwentyOne, ← Finset.sum_add_distrib, Fin.sum_univ_two]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← moving_quotientTerm_eq N b Q (hU b hb) 0, ← moving_quotientTerm_eq N b Q (hU b hb) 1]
  unfold quotientSwitched
  have hidx : secondFunctionalMotherPrefixIndices = [7, 8] ++ secondFunctionalMotherPrefixIndices.drop 2 := rfl
  conv_lhs => rw [hidx, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, secondFunctionalMotherGammaWords, add_zero]
  rfl

private def movingChildCutoff (Q : ℝ) (b : ℕ) (p : ℕ × ℕ) : ℝ :=
  min (p.1 : ℝ) ((Q / ((b * p.1 * p.2 : ℕ) : ℝ)) ^ (1 / 2 : ℝ))

private theorem movingPair_child_geometry {N b : ℕ} {Q : ℝ} (hN : 1 < N) (hb : 0 < b)
    (hQN : Q ≤ N) (hUfloor : (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / (b : ℝ))
    {p : ℕ × ℕ} (hp : p ∈ seedPairPrimes N Q b 0) :
    let m := b * p.1 * p.2
    let R := Q / (m : ℝ)
    let y := movingChildCutoff Q b p
    0 < m ∧ m ≤ N ∧ 1 < R ∧ R ≤ N ∧ (N : ℝ) ^ (a / 20) ≤ y ∧ y ≤ (N : ℝ) ∧ y ≤ R ∧
      2 ≤ Real.log R / Real.log y ∧ Real.log R / Real.log y ≤ 3 := by
  intro m R y
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hU : 1 < Q / (b : ℝ) := (Real.one_lt_rpow hNr (by norm_num)).trans_le hUfloor
  obtain ⟨hw, hord⟩ := Finset.mem_filter.mp hp
  have h₁ := mem_primeWindow.mp (Finset.mem_product.mp hw).1
  have h₂ := mem_primeWindow.mp (Finset.mem_product.mp hw).2
  have hp₁z : cutoff Q b (227 / 50) ≤ (p.1 : ℝ) := h₁.2.2.1
  have hpr : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast hord.le
  have htop : (p.2 : ℝ) ≤ (Q / (b : ℝ)) ^ (25 / 61 : ℝ) :=
    h₂.2.2.2.le.trans (Real.rpow_le_rpow_of_exponent_le hU.le
      (show (1 / (29 / 10 : ℝ)) ≤ 25 / 61 by norm_num))
  obtain ⟨hm, hmN, hR, hRN, hyfloor, _, _, _, hshi⟩ :=
    seed_pair_geometry (p := p) hN hb hU hQN (pairCutoff_floor hN hUfloor) h₁.1 h₂.1 hp₁z hpr htop
  let y₀ := min (cutoff Q b (227 / 50)) (R ^ (1 / 2 : ℝ))
  have hyy : y₀ ≤ y := min_le_min hp₁z le_rfl
  have hyfloor' := hyfloor.trans hyy
  have hy₀ : 1 < y₀ := (Real.one_lt_rpow hNr (by norm_num [a])).trans_le hyfloor
  have hy := hy₀.trans_le hyy
  have hycap : y ≤ (N : ℝ) :=
    (show y ≤ p.1 from min_le_left _ _).trans (by
      have hpm : p.1 ≤ m := (Nat.le_mul_of_pos_left _ hb).trans (Nat.le_mul_of_pos_right _ h₂.1.pos)
      exact_mod_cast hpm.trans hmN)
  have hyhalf : y ≤ R ^ (1 / 2 : ℝ) := min_le_right _ _
  refine ⟨hm, hmN, hR, hRN, hyfloor', hycap,
    hyhalf.trans (Real.rpow_le_self_of_one_le hR.le (by norm_num)), ?_, ?_⟩
  · have h := Real.log_le_log (zero_lt_one.trans hy) hyhalf
    rw [Real.log_rpow (zero_lt_one.trans hR)] at h
    exact (le_div_iff₀ (Real.log_pos hy)).mpr (by linarith only [h])
  · have hlog := Real.log_le_log (zero_lt_one.trans hy₀) hyy
    exact (div_le_iff₀ (Real.log_pos hy)).mpr (by
      have h := (div_le_iff₀ (Real.log_pos hy₀)).mp hshi
      linarith only [h, hlog])

private theorem movingPairCount_le_sieve (N b : ℕ) (p : ℕ × ℕ) {y : ℝ} (hy : y ≤ (p.1 : ℝ)) :
    movingPairCount N b p ≤ (sieveCount N (b * p.1 * p.2) ((b * p.1 * p.2) * N) y : ℝ) := by
  let m := b * p.1 * p.2
  have hbm : b ∣ m := (dvd_mul_right b p.1).trans (dvd_mul_right (b * p.1) p.2)
  have hsub : sieveCarrier N m (b * N) p.1 ⊆ sieveCarrier N m (m * N) y := by
    intro P hP
    obtain ⟨hPN, hp, hd, hs⟩ := Finset.mem_filter.mp hP
    exact Finset.mem_filter.mpr ⟨hPN, hp, hd, fun q hq hcop hqy =>
      hs q hq (hcop.of_dvd_right (Nat.mul_dvd_mul_right hbm N)) (hqy.trans_le hy)⟩
  unfold movingPairCount sieveCount
  exact_mod_cast Finset.card_le_card hsub

private theorem eventually_movingPair_upper (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (Q : ℝ) (b : ℕ), 0 < b → Q ≤ N →
      (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q / b → ∀ (i : Fin 2) (p : ℕ × ℕ),
      p ∈ seedMovingPairPrimes N Q b i →
      movingPairCount N b p ≤
        (1 + epsilon) * Theta N Q {b * p.1 * p.2} (fun _ => 1) +
          nativeUpperRemainder N (b * p.1 * p.2) N
            (movingChildCutoff Q b p) (Q / ((b * p.1 * p.2 : ℕ) : ℝ)) := by
  filter_upwards [eventually_ge_atTop 2, eventually_seedPair_native_upper epsilon hepsilon] with N hN2 hu
  intro hEven Q b hb hQN hUfloor i p hp
  have hN : 1 < N := by omega
  have hU : 1 < Q / (b : ℝ) := (Real.one_lt_rpow (by exact_mod_cast hN) (by norm_num)).trans_le hUfloor
  obtain ⟨hm, hmN, hR, hRN, hyfloor, hycap, hyR, hslo, hshi⟩ :=
    movingPair_child_geometry hN hb hQN hUfloor (seedMovingPairPrimes_subset hU.le i hp)
  exact (movingPairCount_le_sieve N b p (min_le_left _ _)).trans
    (hu hEven Q (b * p.1 * p.2) N (movingChildCutoff Q b p) hm hmN hR hRN hyfloor hycap hyR hslo hshi)

/-- The Γ7 and Γ8 child main terms at the same physical level. -/
def gammaSevenEightTheta (N : ℕ) (Q : ℝ) (D : Finset ℕ) : ℝ :=
  seedPairTheta seedMovingPairPrimes N Q D

private def movingAPPart (N : ℕ) (Q : ℝ) (D : Finset ℕ) (keep : ℕ → Prop) [DecidablePred keep] : ℝ :=
  seedPairAPPart seedMovingPairPrimes (fun N _ _ => N) movingChildCutoff N Q D keep

/-- The signed native remainder on complete long moduli of Γ7 and Γ8. -/
def gammaSevenEightLongAP (N : ℕ) (Q : ℝ) (D : Finset ℕ) (X : ℝ) : ℝ :=
  movingAPPart N Q D (fun m => panModulusCutoff N X < m)

/-- BV pays the short moduli of the original moving-cutoff pair windows. -/
theorem exists_cell_gammaSevenEight_long {n : ℕ} (E : ℕ × ℕ → Prop)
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
      gammaSevenTwentyOne N Q D ≤
        (1 + epsilon) * gammaSevenEightTheta N Q D + gammaSevenEightLongAP N Q D X +
          gammaNineTwentyOne N Q D + reserve * singularNormalization N := by
  intro B p level hshort
  obtain ⟨hprofile, hlevel⟩ := cell_level_bounds heta j hordinary
  obtain ⟨X, hX, hpaid⟩ := exists_cell_seedPair_short_paid E heta j hordinary
    seedMovingPairPrimes (fun N _ _ => N) movingChildCutoff (fun _ => 0)
    (fun _ _ _ hU => seedMovingPairPrimes_subset hU.le) reserve hreserve hshort
  refine ⟨X, hX, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_movingPair_upper epsilon hepsilon, hpaid]
    with N hN2 hu hpay
  intro hEven Q S D
  have hN : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hQN : Q ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hNr.le (hlevel.le.trans (by norm_num))).trans_eq (Real.rpow_one _)
  have hfloor (t : Four) (ht : t ∈ S) := (cell_row_bounds hN E heta j ht hprofile hshort).1
  have hU (t : Four) (ht : t ∈ S) : 1 < Q / (fullPrefix t : ℝ) :=
    (Real.one_lt_rpow hNr (by norm_num)).trans_le (hfloor t ht)
  have hD (b : ℕ) (hb : b ∈ D) : 1 ≤ Q / (b : ℝ) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    exact (hU t ht).le
  have hsum : (∑ b ∈ D, ∑ i : Fin 2, ∑ p ∈ seedMovingPairPrimes N Q b i, movingPairCount N b p) ≤
      (1 + epsilon) * gammaSevenEightTheta N Q D + movingAPPart N Q D (fun _ => True) := by
    simp only [gammaSevenEightTheta, seedPairTheta, movingAPPart, seedPairAPPart, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    have ht' := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    have hbpos : 0 < fullPrefix t := Finset.prod_pos (fun i _ => (slots_prime ht' i).pos)
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro p hp
    have hpair := seedMovingPairPrimes_subset (hU t ht).le i hp
    have hq := Finset.mem_product.mp (Finset.mem_filter.mp hpair).1
    have hc : (fullPrefix t * p.1 * p.2).Coprime N :=
      ((subproduct_coprime_target ht' Finset.univ).mul_left (mem_primeWindow.mp hq.1).2.1).mul_left
        (mem_primeWindow.mp hq.2).2.1
    rw [manuscriptNativePairAPPart_all, if_pos hc]
    exact hu hEven Q (fullPrefix t) hbpos hQN (hfloor t ht) i p hp
  have hsplit : movingAPPart N Q D (fun _ => True) =
      movingAPPart N Q D (fun m => m ≤ panModulusCutoff N X) +
        gammaSevenEightLongAP N Q D X := seedPairAPPart_split _ _ _ _ _ _ _
  rw [gammaSevenTwentyOne_split N Q D hD]
  rw [hsplit] at hsum
  change |movingAPPart N Q D (fun m => m ≤ panModulusCutoff N X)| ≤ reserve * singularNormalization N at hpay
  linarith only [hsum, (abs_le.mp hpay).2]

/-- All active long atoms stay squarefree, target-coprime and strictly
inside the original full-modulus cap. -/
theorem cell_gammaSevenEight_native_scope {n N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    {t : Four} (ht : t ∈ (ordinaryTuples n N E).filter (fun u => coordinates N u ∈ cell n j))
    (i : Fin 2) {q : ℕ × ℕ} {k : ℕ} :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    let Q := (N : ℝ) ^ level
    let b := fullPrefix t
    let m := b * q.1 * q.2
    let rho := actualSmallRosserPlus (m * N) N (movingChildCutoff Q b q) (Q / m)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    q ∈ seedMovingPairPrimes N Q b i → rho k ≠ 0 →
    Squarefree (m * k) ∧ (m * k).Coprime N ∧
      ((m * k : ℕ) : ℝ) < (N : ℝ) ^ (153 / 256 : ℝ) ∧ |rho k| ≤ 1 := by
  intro B p level Q b m rho hshort hq hk
  have hprofile := (cell_level_bounds heta j hordinary).1
  have hUfloor := (cell_row_bounds hN E heta j ht hprofile hshort).1
  have hU : 1 < Q / (b : ℝ) := (Real.one_lt_rpow (by exact_mod_cast hN) (by norm_num)).trans_le hUfloor
  exact cell_seedPair_native_scope hN heta j hordinary ht 0 hshort
    (seedMovingPairPrimes_subset hU.le i hq) hk

private theorem movingPair_mem_closed {N b : ℕ} {Q : ℝ} (hU : 1 < Q / (b : ℝ))
    {i : Fin 2} {p : ℕ × ℕ} (hp : p ∈ seedMovingPairPrimes N Q b i) :
    p.1.Prime ∧ p.2.Prime ∧ movingPairClosed i (pairPointAt (Q / b) p) := by
  let U := Q / (b : ℝ)
  let x := pairPointAt U p
  have hU0 := zero_lt_one.trans hU
  have hlog := Real.log_pos hU
  obtain ⟨hw, hord⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hw
  have h₁ := mem_primeWindow.mp hp₁
  have h₂ := mem_primeWindow.mp (Finset.mem_product.mp
    (Finset.mem_filter.mp (seedMovingPairPrimes_subset hU.le i hp)).1).2
  have hbelow {s : ℝ} {q : ℕ} (h : cutoff Q b s ≤ (q : ℝ)) :
      1 / s ≤ Real.log (q : ℝ) / Real.log U := by
    apply (le_div_iff₀ hlog).mpr
    change U ^ (1 / s) ≤ (q : ℝ) at h
    have h' := Real.log_le_log (Real.rpow_pos_of_pos hU0 _) h
    rwa [Real.log_rpow hU0] at h'
  have habove {s : ℝ} {q : ℕ} (hq : q.Prime) (h : (q : ℝ) < cutoff Q b s) :
      Real.log (q : ℝ) / Real.log U < 1 / s := by
    apply (div_lt_iff₀ hlog).mpr
    change (q : ℝ) < U ^ (1 / s) at h
    have h' := Real.log_lt_log (Nat.cast_pos.mpr hq.pos) h
    rwa [Real.log_rpow hU0] at h'
  have hlow : 50 / 227 ≤ x 0 := by
    change 50 / 227 ≤ Real.log (p.1 : ℝ) / Real.log U
    simpa only [show (1 / (227 / 50 : ℝ)) = 50 / 227 by norm_num] using
      hbelow (s := 227 / 50) h₁.2.2.1
  refine ⟨h₁.1, h₂.1, (movingPairClosed_iff i x).mpr ?_⟩
  fin_cases i
  · have h₂ := mem_primeWindow.mp (show p.2 ∈ primeWindow N (cutoff Q b (227 / 50))
        (cutoff Q b (353 / 100)) from hp₂)
    have htop : x 1 < 100 / 353 := by
      change Real.log (p.2 : ℝ) / Real.log U < 100 / 353
      simpa only [show (1 / (353 / 100 : ℝ)) = 100 / 353 by norm_num] using
        habove (s := 353 / 100) h₂.1 h₂.2.2.2
    have horder : x 0 ≤ x 1 := div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr h₁.1.pos) (by exact_mod_cast hord.le)) hlog.le
    exact ⟨hlow, horder, htop.le⟩
  · have h₂ := mem_primeWindow.mp (show p.2 ∈ primeWindow N (cutoff Q b (353 / 100))
        (cutoff Q b (29 / 10)) from hp₂)
    have hx₀ : x 0 < 100 / 353 := by
      change Real.log (p.1 : ℝ) / Real.log U < 100 / 353
      simpa only [show (1 / (353 / 100 : ℝ)) = 100 / 353 by norm_num] using
        habove (s := 353 / 100) h₁.1 h₁.2.2.2
    have hx₁ : 100 / 353 ≤ x 1 := by
      change 100 / 353 ≤ Real.log (p.2 : ℝ) / Real.log U
      simpa only [show (1 / (353 / 100 : ℝ)) = 100 / 353 by norm_num] using
        hbelow (s := 353 / 100) h₂.2.2.1
    have htop : x 1 < 10 / 29 := by
      change Real.log (p.2 : ℝ) / Real.log U < 10 / 29
      simpa only [show (1 / (29 / 10 : ℝ)) = 10 / 29 by norm_num] using
        habove (s := 29 / 10) h₂.1 h₂.2.2.2
    exact ⟨hlow, hx₀.le, hx₁, htop.le⟩

/-- The two moving-cutoff main terms in units of the same parent Theta. -/
theorem eventually_cell_gammaSevenEightTheta_upper {n : ℕ} (E : ℕ × ℕ → Prop)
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
      gammaSevenEightTheta N Q D ≤
        ((∑ i : Fin 2, manuscriptWSeedMovingPairIntegral i) + epsilon) * Theta N Q D (fun _ => 1) := by
  apply eventually_cell_seedPairTheta_upper E heta j hordinary seedMovingPairPrimes (fun _ => 0)
    manuscriptWSeedMovingPairIntegral (fun _ _ _ hU => seedMovingPairPrimes_subset hU.le) epsilon
  intro i
  obtain ⟨T, hT, h⟩ := exists_movingPairHarmonic_upper i (epsilon / 2) (half_pos hepsilon)
  exact ⟨T, hT, fun _ Q b hU => h (Q / b) hU _ (fun _ hp =>
    movingPair_mem_closed (hT.trans_le hU) hp)⟩

/-- The actual short-seed upper bound after Γ1 through Γ8. The corner
consumes the common A-line K0 density, and each AP remainder keeps its sign. -/
theorem exists_cell_short_seed_with_gammaSevenEight {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    {e h precision : ℝ} {m : ℕ} (he : e ≤ 1 / 384) (hp : 0 < precision) (hreserve : precision ≤ 2 * e)
    (epsilon reserve : ℝ) (hepsilon : 0 < epsilon) (hreserve' : 0 < reserve) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let M := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    (∀ᶠ N : ℕ in atTop, Even N →
      physicalDensitySum (M N) (rho N) ≤ K0 * (singularSeries N / Real.log N)) →
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ level + beta < 153 / 256 ∧
      beta ^ 2 ≤ (417 / 5000 : ℝ) / (227 / 50) ∧
      ∃ X₁ X₂ X₃ X₄ : ℝ, 0 < X₁ ∧ 0 < X₂ ∧ 0 < X₃ ∧ 0 < X₄ ∧ ∀ᶠ N : ℕ in atTop, Even N →
        let Q := (N : ℝ) ^ level
        let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
        let D := S.image fullPrefix
        5 * (∑ t ∈ S, U11Adaptive.weight N t) ≤
          (4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) -
            (∑ i : Fin 3, P2EnhancedSingletonBaseIntegral.singletonBase (227 / 50) (singletonArgs i)) +
            2 * epsilon + (1 + epsilon) * ((∑ i : Fin 2, manuscriptWSeedOrdinaryPairIntegral i) +
              ordinaryTriangle a1 + ordinaryRectangle a1 a2 + 2 * epsilon) +
            K0 * omegaCap * (227 / 50) / 4 * badMassLog) * Theta N Q D (fun _ => 1) +
          gammaNineTwentyOne N Q D +
          (gammaOneLongAP N Q D X₁ - gammaTwoFourLongAP N Q D beta X₂ + gammaFiveSixLongAP N Q D X₃ +
            gammaFiveCornerSignedAP N Q S (M N) (rho N) + gammaSevenEightLongAP N Q D X₄) +
          reserve * singularNormalization N := by
  intro B p level policy M rho hshort hA
  obtain ⟨beta, hβ, hβ8, hβlevel, hβfloor, X₁, X₂, X₃, hX₁, hX₂, hX₃, hc⟩ :=
    exists_cell_short_seed_with_gammaFiveCorner E heta j hordinary he hp hreserve
      epsilon (reserve / 2) hepsilon (half_pos hreserve') hshort hA
  obtain ⟨X₄, hX₄, hlong⟩ := exists_cell_gammaSevenEight_long E heta j hordinary
    epsilon (reserve / 2) hepsilon (half_pos hreserve') hshort
  have hmean := eventually_cell_gammaSevenEightTheta_upper E heta j hordinary epsilon hepsilon hshort
  have hI : (∑ i : Fin 2, manuscriptWSeedMovingPairIntegral i) =
      ordinaryTriangle a1 + ordinaryRectangle a1 a2 := by
    rw [Fin.sum_univ_two, manuscriptWSeedMovingPairIntegral_eq_frozen, manuscriptWSeedMovingPairIntegral_eq_frozen]
    rfl
  refine ⟨beta, hβ, hβ8, hβlevel, hβfloor, X₁, X₂, X₃, X₄, hX₁, hX₂, hX₃, hX₄, ?_⟩
  filter_upwards [hc, hlong, hmean] with N hc hlong hmean
  intro heven
  have hc' := hc heven
  have hl := hlong heven
  have hm := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 1 + epsilon by positivity)
  rw [hI] at hm
  dsimp only at hc' hl hm ⊢
  linarith only [hc', hl, hm]

end

end ImbalancedChen.P5Z.U1011OriginalSameQSeed
