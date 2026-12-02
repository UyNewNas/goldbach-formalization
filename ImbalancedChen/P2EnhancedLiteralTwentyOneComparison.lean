import ImbalancedChen.P2EnhancedLiteralTwentyOneTerms

/-!
The original signed mother sum with literal rough cofactors and every
appended prime in its original half-open band. The two unit surfaces
are included at the same cutoff as all the other cofactors.
-/

namespace ImbalancedChen.P2EnhancedLiteralTwentyOneComparison

noncomputable section

open Finset Filter Wu2008DoubleSieve
open P2EnhancedLiteralSieveError P2EnhancedLiteralTwentyOneTerms
open P2EnhancedOrderedReciprocalBudget P2EnhancedTwentyOneQuotientFinite
open P2EnhancedTwentyOneSameQWeighted P2EnhancedThetaReciprocalMass
open P2EnhancedCollisionThetaPayment P2EnhancedTwentyOneSourceComparison
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418 (logarithmicIntegral)
open MathlibNt.SieveTheory.SingularSeries
open scoped Classical Topology

def literalSwitched (N d : ℕ) (a b c e f : ℝ) : ℝ :=
  (secondFunctionalMotherPrefixIndices.map fun i =>
    ((secondFunctionalMotherGammaWords i).map (literalWord N d a b c e f)).sum).sum

/-- Gamma1 minus Gamma2, Gamma3 and Gamma4, plus Gamma5 through Gamma21.
Gamma5 includes the full ordered pair region. -/
def literalLocal (N d : ℕ) (a b c e f : ℝ) : ℝ :=
  4 * literalCount N d a + literalCount N d b -
    literalSingle N d a f - literalSingle N d a c - literalSingle N d a e +
    literalPair N d a c a c + literalPair N d a b c e + literalSwitched N d a b c e f

def literalLocalAtQ (N : ℕ) (Q : ℝ) (d : ℕ) : ℝ :=
  literalLocal N d (cutoff Q d (227/50)) (cutoff Q d (353/100))
    (cutoff Q d (29/10)) (cutoff Q d (61/25)) (cutoff Q d (11/5))

private theorem switched_le_literal_add {N d : ℕ} {eta a b c e f : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta)
    (hcut : (N : ℝ) ^ eta ≤ a) :
    quotientSwitched N d N a b c e f ≤
      literalSwitched N d a b c e f + wordBudget (1 / eta) * (exceptionalOutputs N d).card := by
  let T := (exceptionalOutputs N d).card
  have hw (cs : List ℕ) :
      quotientPrefixTerm N d N a b c e f cs ≤
        literalWord N d a b c e f cs + (1 / eta) ^ cs.length * T := by
    have hh := (abs_le.mp (literal_word_difference (b := b) (c := c) (e := e) (f := f)
      cs hN he hd heta hcut)).2
    dsimp only [T]
    linarith
  have hi (i : ℕ) :=
    secondFunctionalMother_list_sum_mono (secondFunctionalMotherGammaWords i) _ _
      (fun cs _ => hw cs)
  have h := secondFunctionalMother_list_sum_mono secondFunctionalMotherPrefixIndices _ _
    (fun i _ => hi i)
  simpa only [quotientSwitched, literalSwitched, wordBudget, List.sum_map_add,
    List.sum_map_mul_right] using h

/-- The absolute costs for the positive rows and the reversed costs for
the three negative rows belong to the same set of exceptional outputs. -/
theorem masked_local_le_literal_add {N d : ℕ} {eta a b c e f : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hd : 0 < d) (heta : 0 < eta)
    (hac : a ≤ c) (hcut : (N : ℝ) ^ eta ≤ a) :
    quotientLocal N d N a b c e f ≤
      literalLocal N d a b c e f +
        32 * (max 1 (1 / eta)) ^ 6 * (exceptionalOutputs N d).card := by
  let H : ℝ := max 1 (1 / eta)
  let T : ℝ := (exceptionalOutputs N d).card
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hH : 1 ≤ H := le_max_left _ _
  have hdiv : (1 / eta) ≤ H := le_max_right _ _
  have hmono (r : ℕ) (hr : r ≤ 6) : (1 / eta) ^ r ≤ H ^ 6 :=
    (pow_le_pow_left₀ (by positivity) hdiv r).trans (pow_le_pow_right₀ hH hr)
  have h0 : 1 ≤ H ^ 6 := by simpa only [pow_zero] using hmono 0 (by decide)
  have h1 : 1 / eta ≤ H ^ 6 := by simpa only [pow_one] using hmono 1 (by decide)
  have h2 := hmono 2 (by decide)
  have hwords : wordBudget (1 / eta) ≤ 22 * H ^ 6 := by
    apply le_trans _ (wordBudget_le_sixth hH)
    apply secondFunctionalMother_list_sum_mono
    intro i _
    apply secondFunctionalMother_list_sum_mono
    intro cs _
    exact pow_le_pow_left₀ (by positivity) hdiv _
  have ha := (abs_le.mp (literal_base_difference (z := a) hN he hd heta)).2
  have hb := (abs_le.mp (literal_base_difference (z := b) hN he hd heta)).2
  have hf := (abs_le.mp (literal_single_difference (u := f) hN he hd heta hcut)).1
  have hc := (abs_le.mp (literal_single_difference (u := c) hN he hd heta hcut)).1
  have hg := (abs_le.mp (literal_single_difference (u := e) hN he hd heta hcut)).1
  have h5 := (abs_le.mp (literal_pair_difference (u := c) (w := c)
    hN he hd heta hcut le_rfl)).2
  have h6 := (abs_le.mp (literal_pair_difference (u := b) (w := e)
    hN he hd heta hcut hac)).2
  have hs := switched_le_literal_add (N := N) (d := d) (b := b) (c := c) (e := e) (f := f)
    hN he hd heta hcut
  have hh0 := mul_le_mul_of_nonneg_right h0 hT
  have hh1 := mul_le_mul_of_nonneg_right h1 hT
  have hh2 := mul_le_mul_of_nonneg_right h2 hT
  have hhw := mul_le_mul_of_nonneg_right hwords hT
  change _ ≤ literalLocal N d a b c e f + 32 * H ^ 6 * T
  unfold quotientLocal literalLocal
  dsimp only [T] at hh0 hh1 hh2 hhw ⊢
  linarith

private theorem mask_error_coefficient_le {N d : ℕ} {Q eta : ℝ}
    (hN : 4 ≤ N) (hd : 0 < d) (heta : 0 < eta)
    (hQN : Q ≤ (N : ℝ)) (hR : 1 < Q / (d : ℝ))
    (hold : ∀ q ∈ d.primeFactors, (N : ℝ) ^ eta ≤ (q : ℝ))
    (hcut : (N : ℝ) ^ eta ≤ cutoff Q d (227/50))
    (hlog : 1 ≤ Real.log (N : ℝ)) :
    (32 * (max 1 (1 / eta)) ^ 6 * (exceptionalOutputs N d).card : ℝ) ≤
      (32 * (max 1 (1 / eta)) ^ 6 * (1 / eta + 1 / Real.log 2)) *
        N * Real.log N / (N : ℝ) ^ eta * (1 / (d : ℝ)) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdQ : (d : ℝ) ≤ Q := by
    simpa only [one_mul] using ((lt_div_iff₀ hd').mp hR).le
  have hdN : d ≤ N := by exact_mod_cast hdQ.trans hQN
  have hsize : (d : ℝ) * (N : ℝ) ^ eta ≤ N := by
    have hc : cutoff Q d (227/50) ≤ Q / (d : ℝ) :=
      Real.rpow_le_self_of_one_le hR.le (by norm_num)
    rw [mul_comm]
    exact ((le_div_iff₀ hd').mp (hcut.trans hc)).trans hQN
  have hfactor : 1 / eta + Real.log N / Real.log 2 ≤
      (1 / eta + 1 / Real.log 2) * Real.log N := by
    have hh := le_mul_of_one_le_right (show 0 ≤ (1 / eta : ℝ) by positivity) hlog
    rw [add_mul]
    exact add_le_add hh (le_of_eq (by ring))
  let C : ℝ := 32 * (max 1 (1 / eta)) ^ 6
  let Y : ℝ := (N : ℝ) / ((d : ℝ) * (N : ℝ) ^ eta)
  calc
    _ ≤ C * ((1 / eta + Real.log N / Real.log 2) * Y) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Y, mul_div_assoc] using
        (exceptionalOutputs_card_le (show 1 < N by omega) hd hdN heta hold hsize)
    _ ≤ C * (((1 / eta + 1 / Real.log 2) * Real.log N) * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfactor (by dsimp [Y]; positivity))
        (by dsimp [C]; positivity)
    _ = _ := by dsimp [C, Y]; ring

/-- The original literal weighted sum at the fixed seed parameters, with
one threshold uniform in all marked families at the same level Q. -/
theorem twentyOne_literal_comparison_on_labels {ι : Type*} {eta epsilon : ℝ}
    (heta : 0 < eta) (hepsilon : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (Q : ℝ) (E : Finset ι) (B : ι → ℕ) (weight : ι → ℝ), Q ≤ (N : ℝ) →
      (∀ j ∈ E, 0 < B j) → (∀ j ∈ E, 0 ≤ weight j) →
      (∀ j ∈ E, 1 < Q / (B j : ℝ)) →
      (∀ j ∈ E, ∀ p ∈ (B j).primeFactors, (N : ℝ) ^ eta ≤ (p : ℝ)) →
      (∀ j ∈ E, (N : ℝ) ^ eta ≤ cutoff Q (B j) (227/50)) →
      5 * (∑ j ∈ E, weight j * literalCount N (B j) (cutoff Q (B j) (11/5))) ≤
        (∑ j ∈ E, weight j * literalLocalAtQ N Q (B j)) +
          epsilon * (4 * logarithmicIntegral N *
            ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
              ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) := by
  have he2 := half_pos hepsilon
  obtain ⟨T1, hT1, hmasked⟩ := twentyOne_source_comparison_on_labels (ι := ι) heta he2
  let C : ℝ := 32 * (max 1 (1 / eta)) ^ 6 * (1 / eta + 1 / Real.log 2)
  have hU := liuUniversalProduct_pos
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨T2, _, hpay⟩ := power_log_error_budget 1
    (C := C) (α := eta) (ε := 2 * liuUniversalProduct * (epsilon / 2))
    (by dsimp [C]; positivity) heta (by positivity)
  have hlogTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T3, hlogT⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max T1 (max T2 T3), by omega, ?_⟩
  intro N hNT he Q E B weight hQN hB hw hR hp hcut
  have hN4 : 4 ≤ N := by omega
  have hlog := hlogT N (by omega)
  have hlocal (j : ι) (hj : j ∈ E) :
      localQuotient N Q (B j) ≤ literalLocalAtQ N Q (B j) +
        (epsilon / 2) * (4 * logarithmicIntegral N *
          (wuSingularSeries (B j * N) /
            ((Nat.totient (B j) : ℝ) * Real.log (Q / B j)))) := by
    obtain ⟨h01, h12, _, _⟩ := cutoff_order Q (B j) (hR j hj).le
    have hc := masked_local_le_literal_add (N := N) (d := B j)
      (b := cutoff Q (B j) (353/100)) (e := cutoff Q (B j) (61/25)) (f := cutoff Q (B j) (11/5))
      hN4 he (hB j hj) heta (h01.trans h12) (hcut j hj)
    have hb := mask_error_coefficient_le hN4 (hB j hj) heta hQN (hR j hj)
      (hp j hj) (hcut j hj) hlog
    have htheta := Theta_lower hN4 Q {B j} (fun _ => (1 : ℝ))
      (fun d hd => (mem_singleton.mp hd).symm ▸ hB j hj)
      (fun _ _ => zero_le_one)
      (fun d hd => (mem_singleton.mp hd).symm ▸ ⟨hR j hj, residual_level_le_N (hB j hj) hQN⟩)
    simp only [Theta, sum_singleton, one_mul] at htheta
    have hrest := mul_le_mul_of_nonneg_right (hpay N (by omega : T2 ≤ N))
      (by positivity : 0 ≤ (1 / (B j : ℝ)))
    have hmean := mul_le_mul_of_nonneg_left htheta he2.le
    rw [pow_one] at hrest
    unfold localQuotient literalLocalAtQ
    dsimp only [C] at hrest
    apply hc.trans (add_le_add le_rfl (hb.trans (hrest.trans _)))
    convert hmean using 1
    ring
  have htransfer := sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hlocal j hj) (hw j hj))
  have hleft : (∑ j ∈ E, weight j * literalCount N (B j) (cutoff Q (B j) (11/5))) ≤
      ∑ j ∈ E, weight j *
        (sieveCount N (B j) (B j * N) (cutoff Q (B j) (11/5)) : ℝ) := by
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (hw j hj)
    unfold literalCount literalCarrier sieveCount
    rw [Int.cast_natCast]
    exact_mod_cast (card_le_card (by
      intro p hpm
      obtain ⟨hr, hprime, hdiv, hs⟩ := mem_filter.mp hpm
      exact mem_filter.mpr ⟨hr, hprime, hdiv,
        fun q hq _ hz => hs q hq (Nat.coprime_one_right q) hz⟩))
  have hcombine :
      (∑ j ∈ E, weight j * (literalLocalAtQ N Q (B j) +
        (epsilon / 2) * (4 * logarithmicIntegral N *
          (wuSingularSeries (B j * N) /
            ((Nat.totient (B j) : ℝ) * Real.log (Q / B j)))))) =
        (∑ j ∈ E, weight j * literalLocalAtQ N Q (B j)) +
          (epsilon / 2) * (4 * logarithmicIntegral N *
            ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
              ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) := by
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  rw [hcombine] at htransfer
  have hm := hmasked N (by omega) he Q E B weight hQN hB hw hR hp hcut
  linarith

end

end ImbalancedChen.P2EnhancedLiteralTwentyOneComparison
