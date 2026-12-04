import ImbalancedChen.P5U6ManuscriptSwitchedProduct
import ImbalancedChen.P5U6ManuscriptCornerPositive

/-! Elementary finite costs for the original switched prime products,
on the first-stage compact upper coefficient. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve
open scoped Classical BigOperators
open P2EnhancedTwentyOneManuscriptWords (manuscriptGamma)
open P2EnhancedTwentyOneSameQWeighted (cutoff)

/-- The elementary prime-output and coprimality costs for the actual
positive marked weights used with the compact upper sieve. -/
theorem eventually_marked_switch_auxiliary_costs (k : ℕ)
    (W : (N : ℕ) → (Fin k → Fin (N + 1)) → ℝ) (eta epsilon : ℝ)
    (heta : 0 < eta) (heps : 0 < epsilon)
    (hW : ∀ N u, 0 ≤ W N u ∧ W N u ≤ 1)
    (hSupport : ∀ N : ℕ, 1 < N → ∀ u : Fin k → Fin (N + 1), W N u ≠ 0 →
      Part3.labelledProduct u < N ∧ ∀ j, (u j).val.Prime ∧ (N : ℝ) ^ eta ≤ ((u j).val : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ Q : Finset ℕ, ∀ rho : ℕ → ℝ,
      Q ⊆ Finset.Icc 1 N → (∀ q ∈ Q, |rho q| ≤ 1) →
      let T := Part3.labelledPrimeTuples k N
      |p5z_labelledCoprimeCorrection T Part3.labelledProduct (W N) Q rho| +
        p5z_labelledSmallPrimeMass T Part3.labelledProduct (W N) N ⌈(N : ℝ) ^ thirdPrefixRho⌉₊ ≤
        epsilon * singularNormalization N := by
  let T := Part3.labelledPrimeTuples k
  let S (N : ℕ) := (T N).filter (fun w => W N w ≠ 0)
  let A (N : ℕ) := (T N).filter (fun w => Part3.labelledProduct w ≤ N)
  have hsupp (N : ℕ) (hN : 1 < N) (w : Fin k → Fin (N + 1)) (hw : w ∈ S N) :=
    hSupport N hN w (Finset.mem_filter.mp hw).2
  have hsmall := p5z_eventually_marked_smallPrimeMass_le_ceil A W
    (fun _ => Finset.filter_subset _ _) 1 zero_le_one
    (fun N w _ => (hW N w).2)
    (fun N w hw => (Finset.mem_filter.mp hw).2) thirdPrefixRho
    (by norm_num [thirdPrefixRho]) (epsilon / 2) (half_pos heps)
  let C : ℝ := 16 * (k : ℝ) * (k ^ k : ℕ)
  have hpower := eventually_powerLog_le_singularNormalization C (1 - eta) 1 (by linarith)
    (epsilon / 2) (half_pos heps)
  have hlog : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [hsmall, hpower, hlog, eventually_ge_atTop (2 : ℕ)] with N hsmallN hpowerN hlogN hN
  intro Q rho hQ hrho
  dsimp only
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  have hNpos := zero_lt_one.trans hNr
  have hrough (w) (hw : w ∈ S N) (j : Fin k) :=
    ((hsupp N hN1 w hw).2 j).2
  have hcard : (S N).card ≤ N * k ^ k := by
    have hmaps (w) (hw : w ∈ S N) : Part3.labelledProduct w ∈ Finset.Icc 1 N :=
      Finset.mem_Icc.mpr ⟨Finset.prod_pos (fun j _ => ((hsupp N hN1 w hw).2 j).1.pos),
        (hsupp N hN1 w hw).1.le⟩
    simpa using manuscriptCorner_labelled_card_le_of_product_mem (S N)
      (Finset.filter_subset _ _) _ hmaps
  have hmass : p5z_labelledMass (S N) (W N) ≤ (N : ℝ) * (k ^ k : ℕ) := by
    unfold p5z_labelledMass
    calc
      _ ≤ ∑ _w ∈ S N, (1 : ℝ) := Finset.sum_le_sum (fun w _ => (hW N w).2)
      _ = ((S N).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hcard
  have hcop := p5z_marked_abs_correction_le_mass (S N) (Finset.filter_subset _ _) (W N)
    (fun w _ => (hW N w).1)
    ((N : ℝ) ^ eta) (Real.rpow_pos_of_pos hNpos _) hrough Q N hQ rho 1 zero_le_one hrho
  rw [one_mul, max_eq_right hNr.le] at hcop
  have hcost : |p5z_labelledCoprimeCorrection (S N) Part3.labelledProduct (W N) Q rho| ≤
      (epsilon / 2) * singularNormalization N := by
    have hB : 0 ≤ 8 * (k : ℝ) / (N : ℝ) ^ eta * (1 + Real.log (N : ℝ)) := by positivity
    calc
      _ ≤ _ := hcop
      _ ≤ (8 * (k : ℝ) / (N : ℝ) ^ eta * (1 + Real.log (N : ℝ))) * ((N : ℝ) * (k ^ k : ℕ)) :=
        mul_le_mul_of_nonneg_left hmass hB
      _ ≤ (8 * (k : ℝ) / (N : ℝ) ^ eta * (2 * Real.log (N : ℝ))) * ((N : ℝ) * (k ^ k : ℕ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hlogN]) (by positivity)) (by positivity)
      _ = C * (N : ℝ) ^ (1 - eta) * Real.log (N : ℝ) ^ 1 := by
        rw [Real.rpow_sub hNpos, Real.rpow_one, pow_one]
        dsimp only [C]
        ring
      _ ≤ _ := hpowerN
  have hmassEq : p5z_labelledMass (S N) (W N) = p5z_labelledMass (T N) (W N) := by
    unfold p5z_labelledMass
    dsimp only [S]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun w _ => by by_cases hz : W N w = 0 <;> simp [hz])
  have hcopEq (q : ℕ) : p5z_labelledCoprimeMass (S N) Part3.labelledProduct (W N) q =
      p5z_labelledCoprimeMass (T N) Part3.labelledProduct (W N) q := by
    unfold p5z_labelledCoprimeMass
    dsimp only [S]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun w _ => by by_cases hz : W N w = 0 <;> simp [hz])
  have hsmallEq : p5z_labelledSmallPrimeMass (A N) Part3.labelledProduct (W N) N
      ⌈(N : ℝ) ^ thirdPrefixRho⌉₊ =
      p5z_labelledSmallPrimeMass (T N) Part3.labelledProduct (W N) N ⌈(N : ℝ) ^ thirdPrefixRho⌉₊ := by
    unfold p5z_labelledSmallPrimeMass
    dsimp only [A]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : Part3.labelledProduct w ≤ N
    · rw [if_pos h]
    · rw [if_neg h, if_neg (fun hs => h hs.1.le)]
  unfold p5z_labelledCoprimeCorrection at hcost
  simp only [hmassEq, hcopEq] at hcost
  rw [hsmallEq] at hsmallN
  change |p5z_labelledCoprimeCorrection (T N) Part3.labelledProduct (W N) Q rho| ≤ _ at hcost
  linarith only [hcost, hsmallN]

/-- A finite collection of actual marked prime-product sums uses the same
compact upper coefficient, with the elementary costs paid uniformly. -/
theorem eventually_marked_products_le_compact_upper
    {e h precision : ℝ} {m : ℕ} (he : e ≤ 1 / 384) (hp : 0 < precision)
    (hreserve : precision ≤ 2 * e) (I R : Finset ℕ)
    (W : (N i k : ℕ) → (Fin k → Fin (N + 1)) → ℝ)
    (eta epsilon : ℝ) (heta : 0 < eta) (heps : 0 < epsilon)
    (hW : ∀ N i k u, 0 ≤ W N i k u ∧ W N i k u ≤ 1)
    (hSupport : ∀ i ∈ I, ∀ k ∈ R, ∀ N : ℕ, 1 < N → ∀ u, W N i k u ≠ 0 →
      Part3.labelledProduct u < N ∧ ∀ j, (u j).val.Prime ∧ (N : ℝ) ^ eta ≤ ((u j).val : ℝ)) :
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let Q := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ I, ∑ k ∈ R, ∑ u ∈ Part3.labelledPrimeTuples k N,
        W N i k u * (if (N - Part3.labelledProduct u).Prime then (1 : ℝ) else 0)) ≤
      (∑ i ∈ I, ∑ k ∈ R, p5z_labelledMass (Part3.labelledPrimeTuples k N) (W N i k)) *
        physicalDensitySum (Q N) (rho N) +
        (∑ i ∈ I, ∑ k ∈ R, Part3.primeProductSignedError k N N (Q N) (rho N) (W N i k)) +
          epsilon * singularNormalization N := by
  intro policy Q rho
  let d := epsilon / (((I.card : ℝ) + 1) * ((R.card : ℝ) + 1))
  have hd : 0 < d := by positivity
  have hdPay : (I.card : ℝ) * (R.card : ℝ) * d ≤ epsilon := by
    calc
      _ ≤ (((I.card : ℝ) + 1) * ((R.card : ℝ) + 1)) * d := by
        gcongr <;> linarith
      _ = epsilon := mul_div_cancel₀ _ (by positivity)
  have haux := (eventually_all_finset I).mpr (fun i hi =>
    (eventually_all_finset R).mpr (fun k hk =>
      eventually_marked_switch_auxiliary_costs k (fun N => W N i k) eta d heta hd
        (fun N u => hW N i k u) (hSupport i hi k hk)))
  filter_upwards [haux, eventually_ge_atTop (4 : ℕ)] with N hauxN hN
  let T (k : ℕ) := Part3.labelledPrimeTuples k N
  let V := W N
  let D := p5z_activeModuli (Q N) (rho N)
  let z := ⌈(N : ℝ) ^ thirdPrefixRho⌉₊
  obtain ⟨hD, hb, hmajor⟩ := manuscript_compactUpper_active_scope (h := h) (m := m) he hp hreserve hN
  have hnorm : 0 ≤ singularNormalization N := by
    unfold singularNormalization
    exact div_nonneg (mul_nonneg (singularSeries_pos N).le (Nat.cast_nonneg _)) (sq_nonneg _)
  let cop (i k : ℕ) :=
    p5z_labelledCoprimeCorrection (T k) Part3.labelledProduct (V i k) D (rho N)
  let small (i k : ℕ) := p5z_labelledSmallPrimeMass (T k) Part3.labelledProduct (V i k) N z
  have hpay : (∑ i ∈ I, ∑ k ∈ R, (cop i k + small i k)) ≤ epsilon * singularNormalization N := by
    calc
      _ ≤ ∑ _i ∈ I, ∑ _k ∈ R, d * singularNormalization N := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro k hk
        exact (add_le_add (le_abs_self _) le_rfl).trans (hauxN i hi k hk D (rho N) hD hb)
      _ = ((I.card : ℝ) * (R.card : ℝ) * d) * singularNormalization N := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdPay hnorm
  have hbound (i k : ℕ) : p5z_labelledPrimeMass (T k) Part3.labelledProduct (V i k) N ≤
      p5z_labelledMass (T k) (V i k) * physicalDensitySum (Q N) (rho N) +
        cop i k + Part3.primeProductSignedError k N N (Q N) (rho N) (V i k) + small i k := by
    have hf := p5z_labelledPrimeMass_le_distance_main_add_errors (T k) Part3.labelledProduct
      (V i k) N z D (rho N) (fun w _ => (hW N i k w).1) hmajor
    rw [p5z_active_physicalDensitySum, p5z_labelledDistributionError_eq_primeProductSignedError,
      p5z_active_primeProductSignedError] at hf
    exact hf
  have hcount (i k : ℕ) :
      p5z_labelledPrimeMass (T k) Part3.labelledProduct (V i k) N =
        ∑ w ∈ T k, V i k w * (if (N - Part3.labelledProduct w).Prime then (1 : ℝ) else 0) := by
    unfold p5z_labelledPrimeMass
    apply Finset.sum_congr rfl
    intro w _
    by_cases hprime : (N - Part3.labelledProduct w).Prime
    · simp [hprime, Nat.sub_pos_iff_lt.mp hprime.pos]
    · simp [hprime]
  change (∑ i ∈ I, ∑ k ∈ R, ∑ w ∈ T k,
    V i k w * (if (N - Part3.labelledProduct w).Prime then (1 : ℝ) else 0)) ≤ _
  simp_rw [← hcount]
  have htotal := Finset.sum_le_sum (s := I) (fun i _ => Finset.sum_le_sum (s := R) (fun k _ => hbound i k))
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at htotal hpay
  linarith only [htotal, hpay]

/-- The thirteen positive switched costs receive the same compact upper
coefficient. The two elementary costs are paid in one singular budget.
The remaining signed sum uses the full physical moduli and the exact
positive product weights, separately at each original occurrence. -/
theorem eventually_manuscriptWSeed_switched_tail_count_le_compact_upper
    {e h precision : ℝ} {m : ℕ} (he : e ≤ 1 / 384) (hp : 0 < precision)
    (hreserve : precision ≤ 2 * e) (E : ℕ × ℕ → Prop) (epsilon : ℝ) (heps : 0 < epsilon) :
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let Q := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    let I := Finset.Icc 9 21
    let R := Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1)
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        let b := t.1 * t.2 * q
        let z := cutoff (manuscriptPrimeLevel N t) b
        ∑ i ∈ I, manuscriptGamma N b (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) i) ≤
      (∑ i ∈ I, ∑ k ∈ R, p5z_labelledMass (Part3.labelledPrimeTuples k N)
        (manuscriptWSeedSwitchRankWeight N E i k)) * physicalDensitySum (Q N) (rho N) +
        (∑ i ∈ I, ∑ k ∈ R, Part3.primeProductSignedError k N N (Q N) (rho N)
          (manuscriptWSeedSwitchRankWeight N E i k)) + epsilon * singularNormalization N := by
  intro policy Q rho I R
  have hI : I ⊆ secondFunctionalMotherPrefixIndices.toFinset := by decide
  have hs := eventually_marked_products_le_compact_upper (h := h) (m := m) he hp hreserve I R
    (fun N i k => manuscriptWSeedSwitchRankWeight N E i k) (a / (227 / 50)) epsilon
    (by norm_num [a]) heps (by
      intro N i k u
      unfold manuscriptWSeedSwitchRankWeight
      split_ifs <;> norm_num) (by
      intro i hi k _ N hN u hu
      have hh := manuscriptWSeed_switch_rank_support hN (List.mem_toFinset.mp (hI hi)) hu
      exact ⟨hh.2.1, hh.2.2.1⟩)
  filter_upwards [hs, eventually_ge_atTop (4 : ℕ)] with N hs hN
  intro heven
  rw [manuscriptWSeed_switched_tail_positive_count_eq hN heven E]
  exact hs

end

end ImbalancedChen.P5U6CausalLevelGeometry
