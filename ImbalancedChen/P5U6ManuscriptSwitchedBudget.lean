import ImbalancedChen.P5U6ManuscriptSwitchedTripleIntegral
import ImbalancedChen.P5U6ManuscriptSwitchedLateMass
import ImbalancedChen.P5U6ManuscriptSwitchedPositive

/-! The thirteen original switched costs in the actual compact upper sieve. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Filter Finset Wu2008DoubleSieve
open scoped Classical BigOperators
open P2EnhancedTwentyOneSameQWeighted (cutoff Theta Theta_pos)
open P2EnhancedTwentyOneManuscriptWords (manuscriptGamma)
open P2SeedOmegaLiteralFibre (phi2 phi3 K)
open P2SeedOmegaLiteralFunctional (l3b switchedMass switchCost)
open P5OriginalCoefficientArithmetic (K0)

theorem sum_switch_Icc (start n : ℕ) (hn : 0 < n) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc start (start + n - 1), f i) = ∑ j : Fin n, f (start + j.val) := by
  symm
  refine Finset.sum_nbij (fun j : Fin n => start + j.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    exact Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩
  · intro j _ k _ heq
    exact Fin.ext (Nat.add_left_cancel heq)
  · intro i hi
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    exact ⟨⟨i - start, by omega⟩, Finset.mem_univ _, by simp [Nat.add_sub_of_le hlo]⟩

private def switchBulk (N : ℕ) (t : ℕ × ℕ) (q i : ℕ) : ℝ :=
  ∑ l ∈ manuscriptWSeedSwitchTuples N t q i,
    (((manuscriptWSeedSwitchCofactors N t q l).erase 1).card : ℝ)

private def switchUnits (N : ℕ) (t : ℕ × ℕ) (q i : ℕ) : ℝ :=
  ∑ l ∈ manuscriptWSeedSwitchTuples N t q i,
    if 1 ∈ manuscriptWSeedSwitchCofactors N t q l then 1 else 0

private def switchHighUnitCoefficient (j : Fin 2) : ℝ :=
  if j.val = 0 then phi2 * l3b ^ 4 / 24 else phi3 * l3b ^ 5 / 120

private theorem switchedMass_sum_split :
    (∑ i, switchedMass i) =
      (∑ j : Fin 7, switchedMass (Fin.castLE (by decide : 7 ≤ 13) j)) +
      (∑ j : Fin 6, manuscriptWSeedSwitchLateBulkMass j) +
      ∑ j : Fin 2, switchHighUnitCoefficient j := by
  rw [Fin.sum_univ_add (a := 7) (b := 6)]
  have hlate : (∑ j : Fin 6, switchedMass (Fin.natAdd 7 j)) =
      (∑ j : Fin 6, manuscriptWSeedSwitchLateBulkMass j) +
        ∑ j : Fin 6, if j.val = 4 then phi2 * l3b ^ 4 / 24 else
          if j.val = 5 then phi3 * l3b ^ 5 / 120 else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => switchedMass_eq_late_bulk_add_unit j)
  rw [hlate, add_assoc]
  congr 1
  norm_num [Fin.sum_univ_succ, switchHighUnitCoefficient]

/-- The original nonunit coefficients, with the two unit faces paid separately. -/
def frozenSwitchNonunitMass : ℝ :=
  (∑ j : Fin 7, switchedMass (Fin.castLE (by decide : 7 ≤ 13) j)) / 4 +
    (∑ j : Fin 6, manuscriptWSeedSwitchLateBulkMass j) / 4

theorem frozenSwitchNonunitMass_cost_le : K0 * frozenSwitchNonunitMass ≤ switchCost := by
  have h12 : 0 ≤ P2SeedOmegaLiteralFunctional.l12 := Real.log_nonneg (by norm_num [P2SeedOmegaLiteralFunctional.l12, P2SeedOmegaLiteralFibre.phi1, phi2])
  have h23 : 0 ≤ P2SeedOmegaLiteralFunctional.l23 := Real.log_nonneg (by norm_num [P2SeedOmegaLiteralFunctional.l23, phi2, phi3])
  have h3b : 0 ≤ l3b := Real.log_nonneg (by norm_num [P2SeedOmegaLiteralFunctional.l3b, phi3, P2SeedOmegaLiteralFibre.s])
  have hunit : 0 ≤ ∑ j : Fin 2, switchHighUnitCoefficient j := by
    apply Finset.sum_nonneg
    intro j _
    unfold switchHighUnitCoefficient
    split_ifs <;> norm_num [phi2, phi3] <;> positivity
  have hbulk : 0 ≤ frozenSwitchNonunitMass := by
    unfold frozenSwitchNonunitMass
    apply add_nonneg <;> apply div_nonneg _ (by norm_num)
    · exact Finset.sum_nonneg (fun j _ => by
        rw [← manuscriptWSeedSwitchTripleIntegral_eq_frozen]
        exact mul_nonneg P2SeedOmegaGlobalEnvelope.omegaCap_positive.le
          (manuscriptWSeedSwitchTripleIntegral_nonneg j))
    · apply Finset.sum_nonneg
      intro j _
      fin_cases j <;> norm_num [manuscriptWSeedSwitchLateBulkMass, Matrix.cons_val_succ, phi2, phi3] <;> positivity
  have hK : K0 ≤ K := by norm_num [K0, K]
  calc
    _ ≤ K * frozenSwitchNonunitMass := mul_le_mul_of_nonneg_right hK hbulk
    _ = switchCost - K / 4 * (∑ j : Fin 2, switchHighUnitCoefficient j) := by
      rw [switchCost, switchedMass_sum_split, frozenSwitchNonunitMass]
      ring
    _ ≤ switchCost := sub_le_self _ (mul_nonneg (by norm_num [K]) hunit)

private theorem eventually_switch_parent_mass_le (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop, ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t,
      (singularSeries N / Real.log N) *
        ((∑ i ∈ Finset.Icc 9 21, switchBulk N t q i) + ∑ i ∈ Finset.Icc 20 21, switchUnits N t q i) ≤
        ((∑ i, switchedMass i) / 4 + epsilon) *
          Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1) := by
  let r := epsilon / 15
  have hr : 0 < r := by positivity
  filter_upwards [eventually_manuscriptWSeed_switch_triple_bulk_le_frozen r hr,
    eventually_manuscriptWSeed_switch_late_bulk_le_frozen r hr,
    eventually_manuscriptWSeed_switch_high_unit_le_frozen r hr,
    eventually_ge_atTop (2 : ℕ)] with N htri hlate hunit hN
  intro E t ht q hq
  let C := wuSingularSeries N / Real.log N
  let T := Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)
  have hseries : wuSingularSeries N = singularSeries N := by
    rw [wuSingularSeries_eq_liu N (by omega), currentChen_singularSeries_eq_liuSingularSeries]
  rw [← hseries, sum_switch_Icc 9 13 (by decide), sum_switch_Icc 20 2 (by decide)]
  have hhigh (j : Fin 2) : C * switchUnits N t q (20 + j.val) ≤
      (switchHighUnitCoefficient j / 4 + r) * T := by
    unfold switchUnits
    rw [← Finset.sum_filter]
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, C, T, switchHighUnitCoefficient]
      using hunit E t ht q hq j
  change C * ((∑ j : Fin 13, switchBulk N t q (9 + j.val)) +
    ∑ j : Fin 2, switchUnits N t q (20 + j.val)) ≤ _ * T
  calc
    _ = (∑ j : Fin 7, C * switchBulk N t q (9 + j.val)) +
        (∑ j : Fin 6, C * switchBulk N t q (16 + j.val)) +
        ∑ j : Fin 2, C * switchUnits N t q (20 + j.val) := by
      rw [Fin.sum_univ_add (a := 7) (b := 6)]
      simp only [Fin.val_castAdd, Fin.val_natAdd, ← Nat.add_assoc, ← Finset.mul_sum, mul_add]
    _ ≤ (∑ j : Fin 7, (switchedMass (Fin.castLE (by decide : 7 ≤ 13) j) / 4 + r) * T) +
        (∑ j : Fin 6, (manuscriptWSeedSwitchLateBulkMass j / 4 + r) * T) +
        ∑ j : Fin 2, (switchHighUnitCoefficient j / 4 + r) * T :=
      add_le_add (add_le_add (Finset.sum_le_sum (fun j _ => htri E t ht q hq j))
        (Finset.sum_le_sum (fun j _ => hlate E t ht q hq j))) (Finset.sum_le_sum (fun j _ => hhigh j))
    _ = _ := by
      rw [switchedMass_sum_split]
      simp only [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [r]
      ring

/-- The unsifted mass used by the positive counting theorem, with all
thirteen manuscript coefficients and the same parent normalization. -/
theorem eventually_manuscriptWSeed_switched_mass_le_frozen
    (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      (singularSeries N / Real.log N) *
        (∑ i ∈ Finset.Icc 9 21, ∑ k ∈ Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1),
          p5z_labelledMass (Part3.labelledPrimeTuples k N) (manuscriptWSeedSwitchRankWeight N E i k)) ≤
        ((∑ i, switchedMass i) / 4 + epsilon) *
          (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
            Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
          epsilon * singularNormalization N := by
  filter_upwards [eventually_switch_parent_mass_le epsilon heps,
    eventually_manuscriptWSeed_early_switch_unit_normalized_le epsilon heps,
    eventually_ge_atTop (2 : ℕ)] with N hrow hlow hN
  intro E
  let I := Finset.Icc 9 21
  let R := Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1)
  let C := singularSeries N / Real.log N
  have hI : I ⊆ secondFunctionalMotherPrefixIndices.toFinset := by decide
  have hfinite (i : ℕ) (hi : i ∈ I) :
      (∑ k ∈ R, p5z_labelledMass (Part3.labelledPrimeTuples k N) (manuscriptWSeedSwitchRankWeight N E i k)) =
        ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          (switchBulk N t q i + switchUnits N t q i) := by
    unfold p5z_labelledMass
    have h := manuscriptWSeed_switch_product_sum (by omega : 1 < N) (List.mem_toFinset.mp (hI hi))
      E (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro q _
    unfold switchBulk switchUnits
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    let B := manuscriptWSeedSwitchCofactors N t q l
    change (B.card : ℝ) = ((B.erase 1).card : ℝ) + (if 1 ∈ B then 1 else 0)
    split_ifs with hu
    · exact_mod_cast (Finset.card_erase_add_one hu).symm
    · rw [Finset.erase_eq_of_notMem hu, add_zero]
  have hdecomp : (∑ i ∈ I, ∑ k ∈ R,
        p5z_labelledMass (Part3.labelledPrimeTuples k N) (manuscriptWSeedSwitchRankWeight N E i k)) =
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ((∑ i ∈ I, switchBulk N t q i) + ∑ i ∈ Finset.Icc 20 21, switchUnits N t q i)) +
      ∑ i ∈ Finset.Icc 9 19, ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        switchUnits N t q i := by
    rw [Finset.sum_congr rfl hfinite]
    have hs : Finset.Icc 9 19 ∪ Finset.Icc 20 21 = I := by decide
    have hd : Disjoint (Finset.Icc 9 19 : Finset ℕ) (Finset.Icc 20 21) := by decide
    simp only [Finset.sum_add_distrib]
    have hu : (∑ i ∈ I, ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          switchUnits N t q i) =
        (∑ i ∈ Finset.Icc 9 19, ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          switchUnits N t q i) +
        ∑ i ∈ Finset.Icc 20 21, ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          switchUnits N t q i := by rw [← hs, Finset.sum_union hd]
    rw [hu, Finset.sum_comm (s := I) (t := manuscriptRows N E),
      Finset.sum_comm (s := Finset.Icc 20 21) (t := manuscriptRows N E)]
    simp_rw [Finset.sum_comm (s := I) (t := manuscriptWSeedPrimes N _),
      Finset.sum_comm (s := Finset.Icc 20 21) (t := manuscriptWSeedPrimes N _)]
    ring
  change C * (∑ i ∈ I, ∑ k ∈ R, _) ≤ _
  rw [hdecomp, mul_add]
  have hbulk := Finset.sum_le_sum (s := manuscriptRows N E) (fun t ht =>
    Finset.sum_le_sum (s := manuscriptWSeedPrimes N t) (fun q hq => hrow E t ht q hq))
  simp only [← Finset.mul_sum] at hbulk
  exact add_le_add hbulk (hlow E)

/-- The literal switched tail consumes the same A-line compact coefficient,
and the same B-line signed prime-product sum, in the frozen seed budget. -/
theorem eventually_manuscriptWSeed_switched_tail_count_le_frozen
    {e h precision : ℝ} {m : ℕ} (he : e ≤ 1 / 384) (hp : 0 < precision)
    (hreserve : precision ≤ 2 * e) (E : ℕ × ℕ → Prop) (epsilon : ℝ) (heps : 0 < epsilon) :
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let Q := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    let I := Finset.Icc 9 21
    let R := Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1)
    (∀ᶠ N : ℕ in atTop, Even N → physicalDensitySum (Q N) (rho N) ≤
      K0 * (singularSeries N / Real.log N)) →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      |∑ i ∈ I, ∑ k ∈ R, Part3.primeProductSignedError k N N (Q N) (rho N)
        (manuscriptWSeedSwitchRankWeight N E i k)| ≤ C * N / Real.log (N : ℝ) ^ 3) →
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        let b := t.1 * t.2 * q
        let z := cutoff (manuscriptPrimeLevel N t) b
        ∑ i ∈ I, manuscriptGamma N b (z (227 / 50)) (z (353 / 100)) (z (29 / 10))
          (z (61 / 25)) (z (11 / 5)) i) ≤
      (switchCost + epsilon) *
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
        epsilon * singularNormalization N := by
  intro policy Q rho I R hdensity hPP
  obtain ⟨C, _, hPP⟩ := hPP
  let d := epsilon / (K + 2)
  have hK : 0 < K := by norm_num [K]
  have hd : 0 < d := div_pos heps (by positivity)
  have hbudget : d * (K + 2) = epsilon := div_mul_cancel₀ _ (by positivity)
  filter_upwards [eventually_manuscriptWSeed_switched_tail_count_le_compact_upper he hp hreserve E d hd,
    eventually_manuscriptWSeed_switched_mass_le_frozen d hd, p5z_eventually_logCube_le_singularNormalization C d hd,
    hdensity, hPP, eventually_ge_atTop (4 : ℕ)] with N hcount hmass hdecay hdn hpp hN
  intro heven
  let M := ∑ i ∈ I, ∑ k ∈ R, p5z_labelledMass (Part3.labelledPrimeTuples k N)
    (manuscriptWSeedSwitchRankWeight N E i k)
  let A := (∑ i, switchedMass i) / 4
  let T := ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
    Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)
  let H := singularNormalization N
  let S := singularSeries N / Real.log N
  let P := ∑ i ∈ I, ∑ k ∈ R, Part3.primeProductSignedError k N N (Q N) (rho N)
    (manuscriptWSeedSwitchRankWeight N E i k)
  have hM : 0 ≤ M := by
    unfold M p5z_labelledMass manuscriptWSeedSwitchRankWeight
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro w _
    split_ifs <;> norm_num
  have hS : 0 ≤ S := div_nonneg (singularSeries_pos N).le
    (Real.log_pos (by exact_mod_cast (show 1 < N by omega))).le
  have hT : 0 ≤ T := by
    apply Finset.sum_nonneg
    intro t ht
    apply Finset.sum_nonneg
    intro q hq
    obtain ⟨hb, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted (by omega : 1 < N) ht hq
    let b := t.1 * t.2 * q
    exact (Theta_pos hN (manuscriptPrimeLevel N t) {b} (fun _ => 1)
      (fun n hn => (Finset.mem_singleton.mp hn).symm ▸ hb) (fun _ _ => zero_le_one)
      (fun n hn => (Finset.mem_singleton.mp hn).symm ▸ hU)
      ⟨b, Finset.mem_singleton_self _, zero_lt_one⟩).le
  have hphysical : M * physicalDensitySum (Q N) (rho N) ≤ K * ((A + d) * T + d * H) := by
    calc
      _ ≤ M * (K0 * S) := mul_le_mul_of_nonneg_left (hdn heven) hM
      _ ≤ M * (K * S) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by norm_num [K, K0]) hS) hM
      _ = K * (S * M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmass E) hK.le
  have hP : P ≤ d * H := (le_abs_self P).trans ((hpp heven).trans hdecay)
  have hcount' := hcount heven
  dsimp only at hcount'
  have hcost : K * A = switchCost := by unfold A switchCost; ring
  have hdT : K * d * T ≤ epsilon * T :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hbudget, hd]) hT
  change _ ≤ (switchCost + epsilon) * T + epsilon * H
  change _ ≤ M * physicalDensitySum (Q N) (rho N) + P + d * H at hcount'
  have hpay : K * ((A + d) * T + d * H) + d * H + d * H ≤
      (switchCost + epsilon) * T + epsilon * H := by
    calc
      _ = switchCost * T + K * d * T + (d * (K + 2)) * H := by rw [← hcost]; ring
      _ ≤ _ := by rw [hbudget]; linarith only [hdT]
  linarith only [hcount', hphysical, hP, hpay]


open P2SeedOmegaLiteralFibre (omegaCap) in
open P2SeedOmegaLiteralFunctional (badMassLog) in
/-- The corner and the thirteen positive switched costs enter the existing
sixth-row seed consumer together. Gamma7 and Gamma8 keep their literal
ordinary pair counts and their moving cutoff. -/
theorem exists_manuscriptWSeed_corner_and_switched_le_frozen
    {e h precision : ℝ} {m : ℕ} (he : e ≤ 1 / 384) (hp : 0 < precision)
    (hreserve : precision ≤ 2 * e) (kappa epsilon : ℝ) (hkappa : 0 < kappa) (heps : 0 < epsilon) :
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let Q := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    let I := Finset.Icc 9 21
    let R := Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1)
    let Rc := Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1 - 5)
    (∀ᶠ N : ℕ in atTop, Even N → physicalDensitySum (Q N) (rho N) ≤
      K0 * (singularSeries N / Real.log N)) →
    ∃ width : ℝ, 0 < width ∧ width ≤ (a / (227 / 50)) / 2 ∧
      ((∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
        |∑ r ∈ Rc, Part3.primeProductSignedError (5 + r) N N (Q N) (rho N)
          (manuscriptWSeedCornerSmoothWeight kappa width r N)| ≤ C * N / Real.log (N : ℝ) ^ 3) →
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
        |∑ i ∈ I, ∑ k ∈ R, Part3.primeProductSignedError k N N (Q N) (rho N)
          (manuscriptWSeedSwitchRankWeight N (fun _ => False) i k)| ≤ C * N / Real.log (N : ℝ) ^ 3) →
      ∀ᶠ N : ℕ in atTop, Even N →
        (∑ t ∈ manuscriptRows N (fun _ => False), ∑ q ∈ manuscriptWSeedPrimes N t,
          manuscriptWSeedCornerAndSwitched N t q) ≤
        (∑ t ∈ manuscriptRows N (fun _ => False), ∑ q ∈ manuscriptWSeedPrimes N t,
          let b := t.1 * t.2 * q
          let z := cutoff (manuscriptPrimeLevel N t) b
          manuscriptGamma N b (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) 7 +
          manuscriptGamma N b (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) 8) +
        (K0 * omegaCap * (227 / 50) / 4 * badMassLog + switchCost + epsilon) *
          (∑ t ∈ manuscriptRows N (fun _ => False), ∑ q ∈ manuscriptWSeedPrimes N t,
            Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
          epsilon * singularNormalization N) := by
  intro policy Q rho I R Rc hdensity
  obtain ⟨width, hw, hwMax, hcorner⟩ := exists_manuscriptWSeedCorner_count_le_of_compact_upper
    he hp hreserve kappa (epsilon / 2) hkappa (half_pos heps) hdensity
  refine ⟨width, hw, hwMax, ?_⟩
  intro hCPP hSPP
  have hswitch := eventually_manuscriptWSeed_switched_tail_count_le_frozen he hp hreserve
    (fun _ => False) (epsilon / 2) (half_pos heps) hdensity hSPP
  filter_upwards [hcorner hCPP, hswitch] with N hcorner hswitch
  intro heven
  have hc := hcorner heven
  have hs := hswitch heven
  dsimp only at hc hs ⊢
  simp only [manuscriptWSeedCornerAndSwitched, manuscriptWSeed_switched_frozen_split,
    Finset.sum_add_distrib] at hc hs ⊢
  simp only [manuscriptWSeedCornerPairs] at hc
  linarith only [hc, hs]

end

end ImbalancedChen.P5U6CausalLevelGeometry
