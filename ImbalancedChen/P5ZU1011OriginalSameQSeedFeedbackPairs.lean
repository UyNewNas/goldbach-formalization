import ImbalancedChen.P5ZU1011OriginalSameQSeedMovingPairs
import ImbalancedChen.P5U6ManuscriptFeedbackQuadrature

/-! The four positive W2 feedback windows on the original F086 four-prefix rows. -/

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
open P2EnhancedSeedActualFeedbackAssembly (supportedPair pairCoefficient)
open P5U6CausalLevelGeometry (a pairPointAt seed_pair_wall_iff eventually_pair_feedback_mass_ge_of_carrier)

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
  obtain ⟨hprofile, hlevel⟩ := cell_level_bounds heta j hordinary
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_pair_feedback_mass_ge_of_carrier hepsilon]
    with N hN hmass
  intro he t ht k Q b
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
  exact hmass he b Q hb hU hl hfloor k _ (fun r => by simp [seedFeedbackPairs])

end
end ImbalancedChen.P5Z.U1011OriginalSameQSeed
