import ImbalancedChen.P5ZU1011OriginalSameQSeedMovingPairs
import ImbalancedChen.P5U6ManuscriptFeedbackQuadrature

/-! The seven W2 feedback windows on the original F086 four-prefix rows. -/

namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed

noncomputable section
open Finset Filter U11Integral Wu2008DoubleSieve
open scoped Classical BigOperators
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenStaticCellWinner (chosenTag)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy)
open U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalSixteenJointNearCapCompiler (ordinaryTuples rowZ)
open P2EnhancedTwentyOneSameQWeighted (cutoff Theta)
open P2EnhancedLowerPrimeChildCarriers (physicalPrime)
open P2EnhancedSeedActualFeedbackAssembly (supportedPair pairCoefficient singletonCoefficient)
open P2EnhancedSeedSingletonPrimitive (a0 cap profile s0)
open P5U6CausalLevelGeometry (a pairPointAt seed_pair_wall_iff eventually_pair_feedback_mass_ge_of_carrier
  eventually_singleton_feedback_mass_ge_of_carrier)

def seedFeedbackPairs (N : ℕ) (Q : ℝ) (b : ℕ) (j : Fin 4) :
    Finset (Fin (N + 1) × Fin (N + 1)) :=
  Finset.univ.filter fun r =>
    (r.1.val.Prime ∧ r.1.val.Coprime (N * b)) ∧
    (r.2.val.Prime ∧ r.2.val.Coprime (N * b)) ∧
    pairPointAt (Q / b) (r.1.val, r.2.val) ∈ supportedPair j

/-- Each supported pair belongs to its actual original ordinary or moving window. -/
theorem seedFeedbackPairs_mem_window {N b : ℕ} {Q : ℝ} (hU : 1 < Q / (b : ℝ))
    (j : Fin 4) {r : Fin (N + 1) × Fin (N + 1)}
    (hr : r ∈ seedFeedbackPairs N Q b j) :
    (r.1.val, r.2.val) ∈
      (![seedOrdinaryPairPrimes N Q b 0, seedOrdinaryPairPrimes N Q b 1,
        seedMovingPairPrimes N Q b 0, seedMovingPairPrimes N Q b 1] :
          Fin 4 → Finset (ℕ × ℕ)) j := by
  have h := (Finset.mem_filter.mp hr).2
  obtain ⟨⟨hp, hpc⟩, ⟨hq, hqc⟩, hx⟩ := h
  have hpcN := (Nat.coprime_mul_iff_right.mp hpc).1
  have hqcN := (Nat.coprime_mul_iff_right.mp hqc).1
  have hl := Real.log_pos hU
  have hU0 := zero_lt_one.trans hU
  have hpp : (0 : ℝ) < r.1.val := Nat.cast_pos.mpr hp.pos
  have hqp : (0 : ℝ) < r.2.val := Nat.cast_pos.mpr hq.pos
  let x := pairPointAt (Q / b) (r.1.val, r.2.val)
  have hg := P5OriginalFeedbackDomains.W2PairDomain_gates
    P2EnhancedSeedSingletonPrimitive.parameters_geometry j hx.1
  have ho : x 0 < x 1 := hg.2.1
  change Real.log (r.1.val : ℝ) / Real.log (Q / b) <
    Real.log (r.2.val : ℝ) / Real.log (Q / b) at ho
  have hord : r.1.val < r.2.val := by
    exact_mod_cast (Real.log_lt_log_iff hpp hqp).mp
      ((div_lt_div_iff_of_pos_right hl).mp ho)
  have hwall : (r.1.val : ℝ)^2 * r.2.val < Q / b :=
    (seed_pair_wall_iff hp.pos hq.pos hU).mpr hg.2.2.2
  have hpwin (s t : ℝ) (hlo : 1/s < x 0) (hhi : x 0 < 1/t) :
      r.1.val ∈ primeWindow N (cutoff Q b s) (cutoff Q b t) := by
    refine mem_primeWindow.mpr ⟨hp, hpcN, ?_, ?_⟩
    · apply le_of_lt
      apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hU0 _) hpp).mp
      rw [Real.log_rpow hU0]
      exact (lt_div_iff₀ hl).mp hlo
    · apply (Real.log_lt_log_iff hpp (Real.rpow_pos_of_pos hU0 _)).mp
      rw [Real.log_rpow hU0]
      exact (div_lt_iff₀ hl).mp hhi
  have hqwin (s t : ℝ) (hlo : 1/s < x 1) (hhi : x 1 < 1/t) :
      r.2.val ∈ primeWindow N (cutoff Q b s) (cutoff Q b t) := by
    refine mem_primeWindow.mpr ⟨hq, hqcN, ?_, ?_⟩
    · apply le_of_lt
      apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hU0 _) hqp).mp
      rw [Real.log_rpow hU0]
      exact (lt_div_iff₀ hl).mp hlo
    · apply (Real.log_lt_log_iff hqp (Real.rpow_pos_of_pos hU0 _)).mp
      rw [Real.log_rpow hU0]
      exact (div_lt_iff₀ hl).mp hhi
  have hd : x ∈ P5OriginalActionMassBound.W2PairDomain
    P2EnhancedSeedSingletonPrimitive.parameters j := hx.1
  fin_cases j
  · change 1/(227/50 : ℝ) < x 0 ∧ x 0 < x 1 ∧ x 1 < 1/(29/10 : ℝ) ∧
      x 1 + 2*x 0 < 1 at hd
    change (r.1.val, r.2.val) ∈ seedOrdinaryPairPrimes N Q b 0
    refine Finset.mem_filter.mpr ⟨?_, Or.inr hwall⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hpwin _ _ hd.1 (hd.2.1.trans hd.2.2.1),
        hqwin _ _ (hd.1.trans hd.2.1) hd.2.2.1⟩, hord⟩
  · change 1/(227/50 : ℝ) < x 0 ∧ x 0 < 1/(353/100 : ℝ) ∧
      1/(29/10 : ℝ) < x 1 ∧ x 1 < 1/(61/25 : ℝ) at hd
    change (r.1.val, r.2.val) ∈ seedOrdinaryPairPrimes N Q b 1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hpwin _ _ hd.1 hd.2.1, hqwin _ _ hd.2.2.1 hd.2.2.2⟩, hord⟩, Or.inl (by decide)⟩
  · change 1/(227/50 : ℝ) < x 0 ∧ x 0 < x 1 ∧ x 1 < 1/(353/100 : ℝ) at hd
    change (r.1.val, r.2.val) ∈ seedMovingPairPrimes N Q b 0
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hpwin _ _ hd.1 (hd.2.1.trans hd.2.2),
        hqwin _ _ (hd.1.trans hd.2.1) hd.2.2⟩, hord⟩
  · change 1/(227/50 : ℝ) < x 0 ∧ x 0 < 1/(353/100 : ℝ) ∧
      1/(353/100 : ℝ) < x 1 ∧ x 1 < 1/(29/10 : ℝ) at hd
    change (r.1.val, r.2.val) ∈ seedMovingPairPrimes N Q b 1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hpwin _ _ hd.1 hd.2.1, hqwin _ _ hd.2.2.1 hd.2.2.2⟩, hord⟩

/-- The common admitted cell supplies exactly the physical hypotheses of
the original seven-window quadrature. -/
private theorem cell_feedback_parent_scope {n N : ℕ} (hN : 4 ≤ N)
    (E : ℕ × ℕ → Prop) {eta : ℚ} (heta : 0 < eta)
    (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0) {t : Four}
    (ht : t ∈ (ordinaryTuples n N E).filter (fun u => coordinates N u ∈ cell n j)) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    let Q := (N : ℝ) ^ level
    let b := fullPrefix t
    0 < b ∧ 1 < Q / (b : ℝ) ∧
      Real.log (Q / b) / Real.log (N : ℝ) ∈ Set.Icc a 1 ∧
      (∀ r : ℕ, r.Prime → r ∣ b →
        (Real.log (Q / b) / Real.log (N : ℝ)) / (11 / 5) ≤ physicalPrime N r) := by
  intro B p level hshort Q b
  obtain ⟨hprofile, hlevel⟩ := cell_level_bounds heta j hordinary
  have hN' : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN'
  have hlN := Real.log_pos hNr
  have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hb : 0 < b := Finset.prod_pos (fun i _ => (slots_prime hs i).pos)
  obtain ⟨hR, hZ, hcut⟩ := cell_row_bounds hN' E heta j ht hprofile hshort
  have hU : 1 < Q / (b : ℝ) :=
    (Real.one_lt_rpow hNr (by norm_num : (0 : ℝ) < 417/5000)).trans_le hR
  have hQN : Q ≤ N := by
    change (N : ℝ) ^ level ≤ N
    calc
      (N : ℝ) ^ level ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith only [hlevel])
      _ = N := Real.rpow_one _
  have hl : Real.log (Q / b) / Real.log (N : ℝ) ∈ Set.Icc a 1 := by
    constructor
    · apply (le_div_iff₀ hlN).mpr
      have hh := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _) hR
      rw [Real.log_rpow (zero_lt_one.trans hNr)] at hh
      simpa [a, mul_comm] using hh
    · have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have hQ0 : 0 ≤ Q := (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _).le
      have hqu := (div_le_self hQ0 hb').trans hQN
      exact (div_le_one hlN).mpr (Real.log_le_log (zero_lt_one.trans hU) hqu)
  have hfloor : ∀ r : ℕ, r.Prime → r ∣ b →
      (Real.log (Q / b) / Real.log (N : ℝ)) / (11 / 5) ≤ physicalPrime N r := by
    intro r hr hdiv
    change r ∣ ∏ i : Fin 4, slots t i at hdiv
    have hex : ∃ i : Fin 4, r ∣ slots t i := by
      simp only [Fin.prod_univ_four, hr.dvd_mul] at hdiv
      rcases hdiv with ((h0 | h1) | h2) | h3
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
    obtain ⟨i, hi⟩ := hex
    have heq := (Nat.dvd_prime (slots_prime hs i)).mp hi
    have her : r = slots t i := heq.resolve_left hr.ne_one
    have hmin : t.1.1 ≤ slots t i := by
      change slots t 3 ≤ slots t i
      exact (slots_strictAnti hs).antitone (by omega)
    have hc : cutoff Q b (11/5) ≤ (r : ℝ) := (hcut.trans hZ).trans
      (by exact_mod_cast (her ▸ hmin))
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hU) _) hc
    rw [Real.log_rpow (zero_lt_one.trans hU)] at hlog
    unfold physicalPrime
    rw [div_right_comm]
    exact (div_le_div_iff_of_pos_right hlN).mpr (by linarith only [hlog])
  exact ⟨hb, hU, hl, hfloor⟩

/-- Actual four-prefix rows supply the original four positive pair masses.
The level and cutoff are exactly those of the short-seed cell. -/
theorem eventually_cell_pair_feedback_mass_ge {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ t ∈ (ordinaryTuples n N E).filter (fun u => coordinates N u ∈ cell n j),
      ∀ k : Fin 4,
      let Q := (N : ℝ) ^ level
      let b := fullPrefix t
      (pairCoefficient k - epsilon) * Theta N Q {b} (fun _ => 1) ≤
        ∑ r ∈ seedFeedbackPairs N Q b k, Theta N Q {b * r.1.val * r.2.val} (fun _ => 1) := by
  intro B p level hshort
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_pair_feedback_mass_ge_of_carrier hepsilon]
    with N hN hmass
  intro he t ht k Q b
  obtain ⟨hb, hU, hl, hfloor⟩ := cell_feedback_parent_scope hN E heta j hordinary ht hshort
  exact hmass he b Q hb hU hl hfloor k _ (fun r => by simp [seedFeedbackPairs])

/-- The original negative singleton's nested Buchstab child, with the same
endpoints and coprimality convention as the F084 carrier. -/
def seedFeedbackSingles (N : ℕ) (Q : ℝ) (b : ℕ) (j : Fin 3) :
    Finset (Fin (N + 1) × Fin (N + 1)) :=
  Finset.univ.filter fun r =>
    (r.1.val.Prime ∧ r.1.val.Coprime (N * b)) ∧
    (r.2.val.Prime ∧ r.2.val.Coprime (N * (b * r.1.val))) ∧
    let x := pairPointAt (Q / b) (r.1.val, r.2.val)
    x 0 ∈ Set.Ioo a0 (cap j) ∧ (1 - x 0) / (16 / 5) ≤ x 1 ∧ x 1 < a0

/-- The three negative occurrences retain their original first prime window
and actual inner window; the moving lower endpoint is included. -/
theorem seedFeedbackSingles_mem_windows {N b : ℕ} {Q : ℝ} (hU : 1 < Q / (b : ℝ))
    (j : Fin 3) {r : Fin (N + 1) × Fin (N + 1)}
    (hr : r ∈ seedFeedbackSingles N Q b j) :
    r.1.val ∈ primeWindow (b * N) (cutoff Q b (227 / 50)) (cutoff Q b (singletonArgs j)) ∧
    r.2.val ∈ primeWindow 1 (cutoff Q (b * r.1.val) (16 / 5)) (cutoff Q b (227 / 50)) ∧
    profile (pairPointAt (Q / b) (r.1.val, r.2.val) 0) ≤ 16 / 5 := by
  have hm := (Finset.mem_filter.mp hr).2
  let U := Q / (b : ℝ)
  let x := pairPointAt U (r.1.val, r.2.val)
  let u := x 0
  let v := x 1
  have hU0 := zero_lt_one.trans hU
  have hl := Real.log_pos hU
  have hp : (0 : ℝ) < r.1.val := Nat.cast_pos.mpr hm.1.1.pos
  have hs : (0 : ℝ) < r.2.val := Nat.cast_pos.mpr hm.2.1.1.pos
  have hu : u ∈ Set.Ioo a0 (cap j) := hm.2.2.1
  have hlo : (1 - u) / (16 / 5) ≤ v := hm.2.2.2.1
  have hhi : v < a0 := hm.2.2.2.2
  have huLog : u * Real.log U = Real.log (r.1.val : ℝ) := div_mul_cancel₀ _ hl.ne'
  have hvLog : v * Real.log U = Real.log (r.2.val : ℝ) := div_mul_cancel₀ _ hl.ne'
  have hcap : cap j = 1 / singletonArgs j := by
    fin_cases j <;> norm_num [P2EnhancedSeedSingletonPrimitive.cap, singletonArgs]
  refine ⟨mem_primeWindow.mpr ⟨hm.1.1, by simpa only [Nat.mul_comm N b] using hm.1.2, ?_, ?_⟩,
    mem_primeWindow.mpr ⟨hm.2.1.1, Nat.coprime_one_right _, ?_, ?_⟩, ?_⟩
  · change U ^ (1 / (227 / 50 : ℝ)) ≤ (r.1.val : ℝ)
    apply le_of_lt
    apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hU0 _) hp).mp
    rw [Real.log_rpow hU0]
    have h := (lt_div_iff₀ hl).mp (show a0 < Real.log (r.1.val : ℝ) / Real.log U from hu.1)
    simpa only [a0, show (1 / (227 / 50 : ℝ)) = 50 / 227 by norm_num] using h
  · change (r.1.val : ℝ) < U ^ (1 / singletonArgs j)
    apply (Real.log_lt_log_iff hp (Real.rpow_pos_of_pos hU0 _)).mp
    rw [Real.log_rpow hU0]
    exact (div_lt_iff₀ hl).mp (hcap ▸ hu.2)
  · change (Q / ((b * r.1.val : ℕ) : ℝ)) ^ (1 / (16 / 5 : ℝ)) ≤ (r.2.val : ℝ)
    rw [show Q / ((b * r.1.val : ℕ) : ℝ) = U / (r.1.val : ℝ) by
      simp only [U, Nat.cast_mul, div_div]]
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (div_pos hU0 hp) _) hs).mp
    rw [Real.log_rpow (div_pos hU0 hp), Real.log_div hU0.ne' hp.ne']
    have hh := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by norm_num : (0 : ℝ) < 16 / 5)).mp hlo) hl.le
    nlinarith only [hh, huLog, hvLog]
  · change (r.2.val : ℝ) < U ^ (1 / (227 / 50 : ℝ))
    apply (Real.log_lt_log_iff hs (Real.rpow_pos_of_pos hU0 _)).mp
    rw [Real.log_rpow hU0]
    have h := (div_lt_iff₀ hl).mp (show Real.log (r.2.val : ℝ) / Real.log U < a0 from hhi)
    simpa only [a0, show (1 / (227 / 50 : ℝ)) = 50 / 227 by norm_num] using h
  · change profile u ≤ 16 / 5
    dsimp only [profile, s0]
    have hc := (div_le_iff₀ (by norm_num : (0 : ℝ) < 16 / 5)).mp hlo
    change v < (50 / 227 : ℝ) at hhi
    linarith only [hc, hhi]

/-- The three actual nested singleton masses on the same F086 cell. -/
theorem eventually_cell_singleton_feedback_mass_ge {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ t ∈ (ordinaryTuples n N E).filter (fun u => coordinates N u ∈ cell n j),
      ∀ k : Fin 3,
      let Q := (N : ℝ) ^ level
      let b := fullPrefix t
      (singletonCoefficient k - epsilon) * Theta N Q {b} (fun _ => 1) ≤
        ∑ r ∈ seedFeedbackSingles N Q b k, Theta N Q {b * r.1.val * r.2.val} (fun _ => 1) := by
  intro B p level hshort
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_singleton_feedback_mass_ge_of_carrier hepsilon]
    with N hN hmass
  intro he t ht k Q b
  obtain ⟨hb, hU, hl, hfloor⟩ := cell_feedback_parent_scope hN E heta j hordinary ht hshort
  exact hmass he b Q hb hU hl hfloor k _ (fun r => by simp [seedFeedbackSingles])

/-- All seven actual tagged W2 feedback masses on the four-prefix cell.
Only the original factor 1/5 is paid, and the strict lambda certificate is reused. -/
theorem eventually_seed_feedback_mass_ge_of_residual_floor {amin : ℝ}
    (hmin : 0 < amin) (hmax : amin ≤ 1) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (b : ℕ) (Q : ℝ), 0 < b →
      1 < Q / (b : ℝ) → Real.log (Q / b) / Real.log (N : ℝ) ∈ Set.Icc amin 1 →
      (∀ r : ℕ, r.Prime → r ∣ b →
        (Real.log (Q / b) / Real.log (N : ℝ)) / (11 / 5) ≤ physicalPrime N r) →
      (13 / 100 : ℝ) * Theta N Q {b} (fun _ => 1) ≤
        ((∑ k : Fin 3, ∑ r ∈ seedFeedbackSingles N Q b k,
          Theta N Q {b * r.1.val * r.2.val} (fun _ => 1)) +
         (∑ k : Fin 4, ∑ r ∈ seedFeedbackPairs N Q b k,
          Theta N Q {b * r.1.val * r.2.val} (fun _ => 1))) / 5 := by
  let L := P2EnhancedSeedActualFeedbackAssembly.lambda
  have hL : (13 / 100 : ℝ) < L := P2SeedFeedbackOriginalNumerical.actual_lambda_gt_thirteen_hundredths
  let epsilon := (L - 13 / 100) / 2
  have heps : 0 < epsilon := half_pos (sub_pos.mpr hL)
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    P5U6CausalLevelGeometry.eventually_singleton_feedback_mass_ge_of_residual_floor hmin hmax heps,
    P5U6CausalLevelGeometry.eventually_pair_feedback_mass_ge_of_residual_floor hmin hmax heps]
    with N hN hs hp
  intro he b Q hb hU hl hfloor
  let theta := Theta N Q {b} (fun _ => 1)
  have htheta : 0 ≤ theta :=
    (P2EnhancedTwentyOneSameQWeighted.Theta_pos hN Q {b} (fun _ => 1)
      (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hb)
      (fun _ _ => zero_le_one) (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hU)
      ⟨b, Finset.mem_singleton_self b, zero_lt_one⟩).le
  have hpay : (13 / 100 : ℝ) ≤ L - (7 / 5) * epsilon := by
    dsimp only [epsilon]
    linarith only [hL]
  change (13 / 100 : ℝ) * theta ≤ _
  calc
    _ ≤ (L - (7 / 5) * epsilon) * theta := mul_le_mul_of_nonneg_right hpay htheta
    _ = ((∑ k : Fin 3, (singletonCoefficient k - epsilon) * theta) +
        (∑ k : Fin 4, (pairCoefficient k - epsilon) * theta)) / 5 := by
      rw [Fin.sum_univ_three, Fin.sum_univ_four]
      dsimp only [L, P2EnhancedSeedActualFeedbackAssembly.lambda]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (add_le_add (Finset.sum_le_sum fun k _ => hs he b Q hb hU hl hfloor k _ (fun r => by simp [seedFeedbackSingles]))
        (Finset.sum_le_sum fun k _ => hp he b Q hb hU hl hfloor k _ (fun r => by simp [seedFeedbackPairs]))) (by norm_num)

/-- The actual four-prefix initial cell instance of the same seven-window mean. -/
theorem eventually_cell_feedback_mass_ge {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ t ∈ (ordinaryTuples n N E).filter (fun u => coordinates N u ∈ cell n j),
      let Q := (N : ℝ) ^ level
      let b := fullPrefix t
      (13 / 100 : ℝ) * Theta N Q {b} (fun _ => 1) ≤
        ((∑ k : Fin 3, ∑ r ∈ seedFeedbackSingles N Q b k,
          Theta N Q {b * r.1.val * r.2.val} (fun _ => 1)) +
         (∑ k : Fin 4, ∑ r ∈ seedFeedbackPairs N Q b k,
          Theta N Q {b * r.1.val * r.2.val} (fun _ => 1))) / 5 := by
  intro B p level hshort
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    eventually_seed_feedback_mass_ge_of_residual_floor (amin := a) (by norm_num [a]) (by norm_num [a])]
    with N hN hmass
  intro he t ht Q b
  obtain ⟨hb,hU,hl,hfloor⟩ := cell_feedback_parent_scope hN E heta j hordinary ht hshort
  exact hmass he b Q hb hU hl hfloor

end
end ImbalancedChen.P5Z.U1011OriginalSameQSeed
