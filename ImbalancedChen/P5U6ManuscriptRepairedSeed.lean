import ImbalancedChen.P5U6ManuscriptSeedScalar
import ImbalancedChen.P5U6ManuscriptSwitchedBudget

/-! The repaired ordinary seed lower bound on the actual sixth row. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve
open scoped Classical BigOperators
open P2EnhancedTwentyOneSameQWeighted (Theta Theta_pos)
open P2EnhancedSingletonBaseIntegral (singletonBase)
open P2SeedOmegaLiteralFibre (a1 a2 ordinaryTriangle ordinaryRectangle omegaCap)
open P2SeedOmegaLiteralFunctional (badMassLog switchCost actualJ2omega)
open P5OriginalCoefficientArithmetic (K0)

private theorem manuscriptWSeed_theta_sum_nonneg {N : ℕ} (hN : 4 ≤ N) (E : ℕ × ℕ → Prop) :
    0 ≤ ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
      Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1) := by
  apply Finset.sum_nonneg
  intro t ht
  apply Finset.sum_nonneg
  intro q hq
  obtain ⟨hb, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted (by omega : 1 < N) ht hq
  let b := t.1 * t.2 * q
  exact (Theta_pos hN (manuscriptPrimeLevel N t) {b} (fun _ => 1)
    (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hb) (fun _ _ => zero_le_one)
    (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hU)
    ⟨b, Finset.mem_singleton_self _, zero_lt_one⟩).le

/-- All ordinary W2 costs enter the actual sixth-row lower bound. The
native long remainders and the two signed prime-product inputs keep their
respective physical coefficients. -/
theorem exists_manuscriptRows_lower_of_repaired_seed_with_long_remainders
    {e h precision : ℝ} {m : ℕ} (he : e ≤ 1 / 384) (hp : 0 < precision)
    (hreserve : precision ≤ 2 * e) (kappa epsilon delta betaMax : ℝ)
    (hkappa : 0 < kappa) (heps : 0 < epsilon) (hdelta : 0 < delta) (hMax : 0 < betaMax) :
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let Q := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    let I := Finset.Icc 9 21
    let R := Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1)
    let Rc := Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1 - 5)
    (∀ᶠ N : ℕ in atTop, Even N → physicalDensitySum (Q N) (rho N) ≤
      K0 * (singularSeries N / Real.log N)) →
    ∃ width : ℝ, 0 < width ∧ width ≤ (a / (227 / 50)) / 2 ∧
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ beta < betaMax ∧ beta ^ 2 ≤ a / (227 / 50) ∧
    ∃ Dneg Dpos Dpair Dmove : ℝ, 0 < Dneg ∧ 0 < Dpos ∧ 0 < Dpair ∧ 0 < Dmove ∧
      ((∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
        |∑ r ∈ Rc, Part3.primeProductSignedError (5 + r) N N (Q N) (rho N)
          (manuscriptWSeedCornerSmoothWeight kappa width r N)| ≤ C * N / Real.log (N : ℝ) ^ 3) →
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
        |∑ i ∈ I, ∑ k ∈ R, Part3.primeProductSignedError k N N (Q N) (rho N)
          (manuscriptWSeedSwitchRankWeight N (fun _ => False) i k)| ≤ C * N / Real.log (N : ℝ) ^ 3) →
      ∀ᶠ N : ℕ in atTop, Even N →
      let E : ℕ × ℕ → Prop := fun _ => False
      let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
      let base := 4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) -
        (∑ i, singletonBase (227 / 50) (args i))
      let J := ∑ i : Fin 2, manuscriptWSeedOrdinaryPairIntegral i
      let cost := base + J + ordinaryTriangle a1 + ordinaryRectangle a1 a2 +
        K0 * omegaCap * (227 / 50) / 4 * badMassLog + switchCost
      (∑ t ∈ manuscriptRows N E,
        (sourceSieveCount N (t.1 * t.2) (t.1 * t.2 * N) (manuscriptSeedParentCutoff N t) : ℝ)) -
      ((cost + epsilon) * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          (manuscriptWSeedPairLong N Dpair t q + manuscriptWSeedMovingPairLong N Dmove t q +
            manuscriptWSeedBaseLong N Dpos t q - manuscriptWSeedSingletonLong N beta Dneg t q))) / 5 -
        delta * singularNormalization N ≤ currentChenUpsilon6 N E) := by
  intro policy Q rho I R Rc hdensity
  let r := min (epsilon / 3) delta
  have hr : 0 < r := lt_min (by positivity) hdelta
  have hrε : 3 * r ≤ epsilon := by
    have h := min_le_left (epsilon / 3) delta
    linarith only [h]
  have hrδ : r ≤ delta := min_le_right _ _
  obtain ⟨width, hw, hwMax, hpositive⟩ := exists_manuscriptWSeed_corner_and_switched_le_frozen
    he hp hreserve kappa r hkappa hr hdensity
  obtain ⟨beta, hb, hb8, hbMax, hbEta, Dneg, Dpos, Dpair, hDneg, hDpos, hDpair, hseed⟩ :=
    exists_manuscriptRows_lower_of_ordinary_seed_integrals_with_long_remainders
      r (delta / 2) betaMax hr (half_pos hdelta) hMax
  obtain ⟨Dmove, hDmove, hmove⟩ :=
    exists_manuscriptWSeed_moving_pair_count_le_frozen_with_long r delta hr hdelta
  refine ⟨width, hw, hwMax, beta, hb, hb8, hbMax, hbEta, Dneg, Dpos, Dpair, Dmove,
    hDneg, hDpos, hDpair, hDmove, ?_⟩
  intro hCPP hSPP
  filter_upwards [hseed, hmove, hpositive hCPP hSPP, eventually_ge_atTop (4 : ℕ)]
    with N hseed hmove hpos hN
  intro heven
  let E : ℕ × ℕ → Prop := fun _ => False
  let T := ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
    Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)
  have hT : 0 ≤ T := manuscriptWSeed_theta_sum_nonneg hN E
  have hε := mul_le_mul_of_nonneg_right hrε hT
  have hH : 0 ≤ singularNormalization N := by
    unfold singularNormalization
    exact div_nonneg (mul_nonneg (singularSeries_pos N).le (Nat.cast_nonneg _)) (sq_nonneg _)
  have hδ := mul_le_mul_of_nonneg_right hrδ hH
  have hs := hseed heven E
  have hm := hmove heven E
  have hc := hpos heven
  dsimp only at hs hm hc ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs ⊢
  change 3 * r * _ ≤ epsilon * _ at hε
  linarith only [hs, hm, hc, hε, hδ, mul_nonneg hdelta.le hH]

/-- The actual sixth-row lower bound in the original normalized W2 seed
units. The native signed remainders retain their original signs. -/
theorem exists_manuscriptRows_lower_of_frozen_seed_with_long_remainders
    {e h precision : ℝ} {m : ℕ} (he : e ≤ 1 / 384) (hp : 0 < precision)
    (hreserve : precision ≤ 2 * e) (kappa epsilon delta betaMax : ℝ)
    (hkappa : 0 < kappa) (heps : 0 < epsilon) (hdelta : 0 < delta) (hMax : 0 < betaMax) :
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let Q := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    let I := Finset.Icc 9 21
    let R := Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1)
    let Rc := Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1 - 5)
    (∀ᶠ N : ℕ in atTop, Even N → physicalDensitySum (Q N) (rho N) ≤
      K0 * (singularSeries N / Real.log N)) →
    ∃ width : ℝ, 0 < width ∧ width ≤ (a / (227 / 50)) / 2 ∧
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ beta < betaMax ∧ beta ^ 2 ≤ a / (227 / 50) ∧
    ∃ Dneg Dpos Dpair Dmove : ℝ, 0 < Dneg ∧ 0 < Dpos ∧ 0 < Dpair ∧ 0 < Dmove ∧
      ((∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
        |∑ r ∈ Rc, Part3.primeProductSignedError (5 + r) N N (Q N) (rho N)
          (manuscriptWSeedCornerSmoothWeight kappa width r N)| ≤ C * N / Real.log (N : ℝ) ^ 3) →
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
        |∑ i ∈ I, ∑ k ∈ R, Part3.primeProductSignedError k N N (Q N) (rho N)
          (manuscriptWSeedSwitchRankWeight N (fun _ => False) i k)| ≤ C * N / Real.log (N : ℝ) ^ 3) →
      ∀ᶠ N : ℕ in atTop, Even N →
      let E : ℕ × ℕ → Prop := fun _ => False
      let cost := 5 - 5 * actualJ2omega
      (∑ t ∈ manuscriptRows N E,
        (sourceSieveCount N (t.1 * t.2) (t.1 * t.2 * N) (manuscriptSeedParentCutoff N t) : ℝ)) -
      ((cost + epsilon) * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          (manuscriptWSeedPairLong N Dpair t q + manuscriptWSeedMovingPairLong N Dmove t q +
            manuscriptWSeedBaseLong N Dpos t q - manuscriptWSeedSingletonLong N beta Dneg t q))) / 5 -
        delta * singularNormalization N ≤ currentChenUpsilon6 N E) := by
  intro policy Q rho I R Rc hdensity
  obtain ⟨width, hw, hwMax, beta, hb, hb8, hbMax, hbEta, Dneg, Dpos, Dpair, Dmove,
    hDneg, hDpos, hDpair, hDmove, hseed⟩ :=
    exists_manuscriptRows_lower_of_repaired_seed_with_long_remainders he hp hreserve
      kappa epsilon delta betaMax hkappa heps hdelta hMax hdensity
  refine ⟨width, hw, hwMax, beta, hb, hb8, hbMax, hbEta, Dneg, Dpos, Dpair, Dmove,
    hDneg, hDpos, hDpair, hDmove, ?_⟩
  intro hCPP hSPP
  filter_upwards [hseed hCPP hSPP, eventually_ge_atTop (4 : ℕ)] with N hseed hN
  intro heven
  let E : ℕ × ℕ → Prop := fun _ => False
  let T := ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
    Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)
  have hT : 0 ≤ T := manuscriptWSeed_theta_sum_nonneg hN E
  have hp := mul_le_mul_of_nonneg_right (add_le_add manuscriptWSeedOrdinaryCost_le_frozen
    (le_rfl : epsilon ≤ epsilon)) hT
  have hs := hseed heven
  dsimp only [manuscriptWSeedOrdinaryCost, T, E] at hp
  dsimp only at hs ⊢
  linarith only [hs, hp]

end

end ImbalancedChen.P5U6CausalLevelGeometry
