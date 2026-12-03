import ImbalancedChen.P5U6ManuscriptFeedbackSingletonComplement
import ImbalancedChen.P5U6ManuscriptFeedbackOrdinaryComplement
import ImbalancedChen.P5U6ManuscriptFeedbackMovingComplement
import ImbalancedChen.P5U6ManuscriptFeedbackQuadrature
import ImbalancedChen.P5U6ManuscriptRepairedSeed

/-! One weighted W2 feedback update in the actual sixth-row count. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve
open scoped Classical BigOperators
open P2EnhancedTwentyOneSameQWeighted (Theta Theta_pos)
open P2EnhancedTwentyOneManuscriptWords (manuscriptGamma manuscriptSwitched)
open P2EnhancedTwentyOneTrimError (cleanCount)
open P2EnhancedSingletonBaseIntegral (singletonBase)
open P2SeedOmegaLiteralFibre (a1 a2 ordinaryTriangle ordinaryRectangle omegaCap)
open P2SeedOmegaLiteralFunctional (badMassLog switchCost)
open P5OriginalCoefficientArithmetic (K0)
open P2EnhancedLowerPrimeChildCarriers (parentProduct residualLevel pairWord pairWord_history mem_pairChildren)
open P2EnhancedLowerPrimeChildGeometry (pair_actual_residual)

local notation "seedCutoff" => P2EnhancedTwentyOneSameQWeighted.cutoff

/-- The corner cost and the thirteen later switched terms stay on their
original carriers after Gamma7 and Gamma8 enter the feedback step. -/
private theorem manuscriptWSeed_feedback_corner_tail_eq (N : ℕ) (t : ℕ × ℕ) (q : ℕ) :
    let B := t.1 * t.2 * q
    let cut := seedCutoff (manuscriptPrimeLevel N t) B
    let gamma := manuscriptGamma N B (cut (227 / 50)) (cut (353 / 100)) (cut (29 / 10))
      (cut (61 / 25)) (cut (11 / 5))
    (∑ j : Fin 2, ∑ p ∈ manuscriptWSeedPairPrimes N t q j \ manuscriptWSeedOrdinaryPairs N t q j,
      cleanCount N B (B * p.1 * p.2) (cut (227 / 50))) + manuscriptWSeedFeedbackTail N B cut =
      manuscriptWSeedCornerAndSwitched N t q - (gamma 7 + gamma 8) := by
  intro B cut gamma
  have hD6 : manuscriptWSeedOrdinaryPairs N t q 1 = manuscriptWSeedPairPrimes N t q 1 := by
    unfold manuscriptWSeedOrdinaryPairs
    exact Finset.filter_true_of_mem (fun _ _ => Or.inl rfl)
  have hgamma : manuscriptSwitched N B (cut (227 / 50)) (cut (353 / 100)) (cut (29 / 10))
      (cut (61 / 25)) (cut (11 / 5)) = gamma 7 + (gamma 8 + manuscriptWSeedFeedbackTail N B cut) := rfl
  simp only [Fin.sum_univ_two, hD6, Finset.sdiff_self, Finset.sum_empty, add_zero,
    manuscriptWSeedCornerAndSwitched]
  change _ = ((∑ p ∈ manuscriptWSeedPairPrimes N t q 0 \ manuscriptWSeedOrdinaryPairs N t q 0,
    cleanCount N B (B * p.1 * p.2) (cut (227 / 50))) +
      manuscriptSwitched N B (cut (227 / 50)) (cut (353 / 100)) (cut (29 / 10))
        (cut (61 / 25)) (cut (11 / 5))) - (gamma 7 + gamma 8)
  rw [hgamma]
  ring

private theorem manuscriptWSeed_feedback_pair_theta_nonneg {N : ℕ} (hN : 4 ≤ N)
    {t : ℕ × ℕ} {q : ℕ} (j : Fin 4)
    {p : Fin (N + 1) × Fin (N + 1)} (hp : p ∈ manuscriptWSeedFeedbackPairs N t q j) :
    0 ≤ Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q * p.1.val * p.2.val} (fun _ => 1) := by
  let B := t.1 * t.2 * q
  let old := [t.2, t.1, q]
  let d := B * p.1.val * p.2.val
  let Q := manuscriptPrimeLevel N t
  have hBprod : parentProduct old = B := by simp [old, B, parentProduct]; ac_rfl
  have hprod : parentProduct (pairWord old p.1.val p.2.val) = d := by
    rw [parentProduct, (pairWord_history old p.1.val p.2.val).2.2, hBprod]
    dsimp only [d]
    ac_rfl
  have hchild := (Finset.mem_filter.mp hp).1
  have hm := mem_pairChildren.mp hchild
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (hBprod ▸ hm.2.1.2.1) hm.1.1.1.pos) hm.1.2.1.pos
  have hR : 1 < Q / (d : ℝ) := by
    have h := (pair_actual_residual hchild).1
    rwa [residualLevel, hprod] at h
  exact (Theta_pos hN Q {d} (fun _ => 1)
    (fun _ hm => (mem_singleton.mp hm).symm ▸ hd) (fun _ _ => zero_le_one)
    (fun _ hm => (mem_singleton.mp hm).symm ▸ hR)
    ⟨d, mem_singleton_self _, zero_lt_one⟩).le

/-- One original weighted update on the actual first-generation tagged
children, from their preceding short-seed count defect to the sixth row.
The same-policy density and the two signed product suppliers remain
explicit. The short classical errors and the finite parent comparison are paid. -/
theorem exists_manuscriptRows_lower_of_feedback_step
    {e h precision : ℝ} {m : ℕ} (he : e ≤ 1 / 384) (hp : 0 < precision)
    (hreserve : precision ≤ 2 * e) (kappa J epsilon delta betaMax : ℝ)
    (hkappa : 0 < kappa) (hJ : 0 < J) (heps : 0 < epsilon) (hdelta : 0 < delta) (hMax : 0 < betaMax) :
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let Q := attachedUpperModuli 1 thirdPrefixRho precision policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho precision policy id
    let E : ℕ × ℕ → Prop := fun _ => False
    let total (N : ℕ) (f : (ℕ × ℕ) → ℕ → ℝ) :=
      ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, f t q
    let I := Finset.Icc 9 21
    let R := Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1)
    let Rc := Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1 - 5)
    (∀ᶠ N : ℕ in atTop, Even N → physicalDensitySum (Q N) (rho N) ≤
      K0 * (singularSeries N / Real.log N)) →
    ∃ width : ℝ, 0 < width ∧ width ≤ (a / (227 / 50)) / 2 ∧
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ beta < betaMax ∧ beta ^ 2 ≤ a / (2 * (227 / 50)) ∧
    ∃ Dneg Dpos Dpair Dmove : ℝ, 0 < Dneg ∧ 0 < Dpos ∧ 0 < Dpair ∧ 0 < Dmove ∧
      ((∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
        |∑ r ∈ Rc, Part3.primeProductSignedError (5 + r) N N (Q N) (rho N)
          (manuscriptWSeedCornerSmoothWeight kappa width r N)| ≤ C * N / Real.log (N : ℝ) ^ 3) →
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
        |∑ i ∈ I, ∑ k ∈ R, Part3.primeProductSignedError k N N (Q N) (rho N)
          (manuscriptWSeedSwitchRankWeight N E i k)| ≤ C * N / Real.log (N : ℝ) ^ 3) →
      (∀ᶠ N : ℕ in atTop, Even N → total N (manuscriptWSeedFeedbackSeedCount N) ≤
        (1 - J) * total N (manuscriptWSeedFeedbackTheta N)) →
      ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ manuscriptRows N E,
        (sourceSieveCount N (t.1 * t.2) (t.1 * t.2 * N) (manuscriptSeedParentCutoff N t) : ℝ)) -
      ((5 * (1 - 20249 / 1000000 - (13 / 100) * J) + epsilon) *
        total N (fun t q => Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
        total N (fun t q => manuscriptWSeedBaseLong N Dpos t q -
          manuscriptWSeedSingletonFeedbackLong N beta Dneg t q +
          manuscriptWSeedOrdinaryFeedbackLong N Dpair t q + manuscriptWSeedMovingFeedbackLong N Dmove t q)) / 5 -
        delta * singularNormalization N ≤ currentChenUpsilon6 N E) := by
  intro policy Q rho E total I R Rc hdensity
  let P := ∑ i : Fin 2, manuscriptWSeedOrdinaryPairIntegral i
  let M := ∑ i : Fin 2, manuscriptWSeedMovingPairIntegral i
  let D := K0 * omegaCap * (227 / 50) / 4 * badMassLog + switchCost
  let Bpos := 4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100)
  let Bneg := ∑ i : Fin 3, singletonBase (227 / 50) ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) i)
  let r := min 1 (min (delta / 2) (epsilon / (8 + |P + M|)))
  have hr : 0 < r := lt_min zero_lt_one (lt_min (half_pos hdelta) (by positivity))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrd : r ≤ delta / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrε : r * (8 + |P + M|) ≤ epsilon := by
    have h : r ≤ epsilon / (8 + |P + M|) := (min_le_right _ _).trans (min_le_right _ _)
    exact (le_div_iff₀ (by positivity : 0 < 8 + |P + M|)).mp h
  have hMP : M = ordinaryTriangle a1 + ordinaryRectangle a1 a2 := by
    simp only [M, Fin.sum_univ_two, manuscriptWSeedMovingPairIntegral_eq_frozen,
      Fin.val_zero, Fin.val_one, if_true, Nat.one_ne_zero, if_false]
  have hOrdCost : Bpos - Bneg + P + M + D = manuscriptWSeedOrdinaryCost K0 := by
    rw [hMP]
    unfold Bpos Bneg P D manuscriptWSeedOrdinaryCost
    ring
  have herr : r * (6 + 2 * r + (P + M)) ≤ epsilon := by
    apply le_trans _ hrε
    apply mul_le_mul_of_nonneg_left _ hr.le
    linarith only [hr1, le_abs_self (P + M)]
  have hcoeff : Bpos + r - (Bneg - r) + (1 + r) * (P + r) + (1 + r) * (M + r) + (D + r) + r ≤
      5 * (1 - 20249 / 1000000) + epsilon := by
    calc
      _ = manuscriptWSeedOrdinaryCost K0 + r * (6 + 2 * r + (P + M)) := by rw [← hOrdCost]; ring
      _ ≤ _ := add_le_add manuscriptWSeedOrdinaryCost_le_certified herr
  obtain ⟨width, hw, hwMax, hcorner⟩ := exists_manuscriptWSeed_corner_and_switched_le_frozen
    he hp hreserve kappa r hkappa hr hdensity
  obtain ⟨beta, hb, hb8, hbMax, hbEta, Dneg, hDneg, hnegative⟩ :=
    exists_manuscriptWSeed_singleton_feedback_remainder_upper r (delta / 2) betaMax hr (half_pos hdelta) hMax
  obtain ⟨Dpos, hDpos, hbase⟩ :=
    exists_manuscriptWSeedBase_upper_with_long_remainder r (delta / 2) hr (half_pos hdelta)
  obtain ⟨Dpair, hDpair, hpair⟩ :=
    exists_manuscriptWSeed_ordinary_feedback_remainder_upper r r (delta / 2) hr hr (half_pos hdelta)
  obtain ⟨Dmove, hDmove, hmove⟩ :=
    exists_manuscriptWSeed_moving_feedback_remainder_upper r r (delta / 2) hr hr (half_pos hdelta)
  refine ⟨width, hw, hwMax, beta, hb, hb8, hbMax, hbEta, Dneg, Dpos, Dpair, Dmove,
    hDneg, hDpos, hDpair, hDmove, ?_⟩
  intro hCPP hSPP hchild
  filter_upwards [hbase, hnegative, hpair, hmove, hcorner hCPP hSPP, hchild,
    eventually_manuscriptRows_lower_of_clean_seed r (delta / 2) hr (half_pos hdelta),
    eventually_manuscriptWSeed_feedback_mass_ge, eventually_ge_atTop (4 : ℕ)]
    with N hbase hnegative hpair hmove hcorner hchild hseed hmass hN
  intro hEven
  let b (t : ℕ × ℕ) (q : ℕ) := t.1 * t.2 * q
  let z (t : ℕ × ℕ) (q : ℕ) := seedCutoff (manuscriptPrimeLevel N t) (b t q)
  let theta (t : ℕ × ℕ) (q : ℕ) := Theta N (manuscriptPrimeLevel N t) {b t q} (fun _ => 1)
  let T := total N theta
  have hT : 0 ≤ T := manuscriptWSeed_theta_sum_nonneg hN E
  let th (t : ℕ × ℕ) (q : ℕ) (p : Fin (N + 1) × Fin (N + 1)) :=
    Theta N (manuscriptPrimeLevel N t) {b t q * p.1.val * p.2.val} (fun _ => 1)
  let S (t : ℕ × ℕ) (q : ℕ) := ∑ j : Fin 3, ∑ p ∈ manuscriptWSeedFeedbackSingles N t q j, th t q p
  let F (t : ℕ × ℕ) (q : ℕ) :=
    ∑ j : Fin 2, ∑ p ∈ manuscriptWSeedFeedbackPairs N t q (j.castLE (by decide : 2 ≤ 4)), th t q p
  let G (t : ℕ × ℕ) (q : ℕ) :=
    ∑ j : Fin 2, ∑ p ∈ manuscriptWSeedFeedbackPairs N t q (Fin.natAdd 2 j), th t q p
  let V := total N (manuscriptWSeedFeedbackTheta N)
  have hpartition : total N S + total N F + total N G = V := by
    dsimp only [V, total]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro q _
    simp only [S, F, G, manuscriptWSeedFeedbackTheta, Fin.sum_univ_two, Fin.sum_univ_four]
    let pairMass (j : Fin 4) := ∑ p ∈ manuscriptWSeedFeedbackPairs N t q j, th t q p
    change (S t q + (pairMass 0 + pairMass 1)) + (pairMass 2 + pairMass 3) =
      S t q + (pairMass 0 + pairMass 1 + pairMass 2 + pairMass 3)
    ring
  have hF : 0 ≤ total N F := by
    exact Finset.sum_nonneg (fun t _ => Finset.sum_nonneg (fun q _ => Finset.sum_nonneg
      (fun j _ => Finset.sum_nonneg (fun p hp => manuscriptWSeed_feedback_pair_theta_nonneg hN
        (t := t) (q := q) _ hp))))
  have hG : 0 ≤ total N G := by
    exact Finset.sum_nonneg (fun t _ => Finset.sum_nonneg (fun q _ => Finset.sum_nonneg
      (fun j _ => Finset.sum_nonneg (fun p hp => manuscriptWSeed_feedback_pair_theta_nonneg hN
        (t := t) (q := q) _ hp))))
  have hmass' : 5 * (13 / 100 : ℝ) * T ≤ V := by
    change _ ≤ total N (manuscriptWSeedFeedbackTheta N)
    unfold T total
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mp (hmass hEven E t ht q hq)
    change (13 / 100 : ℝ) * theta t q * 5 ≤ manuscriptWSeedFeedbackTheta N t q at h
    linarith only [h]
  let anchors (t : ℕ × ℕ) (q : ℕ) :=
    4 * cleanCount N (b t q) (b t q) (z t q (227 / 50)) +
      cleanCount N (b t q) (b t q) (z t q (353 / 100))
  let corner (t : ℕ × ℕ) (q : ℕ) :=
    ∑ j : Fin 2, ∑ p ∈ manuscriptWSeedPairPrimes N t q j \ manuscriptWSeedOrdinaryPairs N t q j,
      cleanCount N (b t q) (b t q * p.1 * p.2) (z t q (227 / 50))
  let tail (t : ℕ × ℕ) (q : ℕ) := manuscriptWSeedFeedbackTail N (b t q) (z t q)
  let neg (t : ℕ × ℕ) (q : ℕ) := ∑ j : Fin 3, manuscriptWSeedSingletonFeedbackRemainder N t q j
  let ord (t : ℕ × ℕ) (q : ℕ) := ∑ j : Fin 2, manuscriptWSeedOrdinaryFeedbackRemainder N t q j
  let mov (t : ℕ × ℕ) (q : ℕ) := ∑ j : Fin 2, manuscriptWSeedMovingFeedbackRemainder N t q j
  let W := singularNormalization N
  let Lpos := total N (manuscriptWSeedBaseLong N Dpos)
  let Lneg := total N (manuscriptWSeedSingletonFeedbackLong N beta Dneg)
  let Lord := total N (manuscriptWSeedOrdinaryFeedbackLong N Dpair)
  let Lmov := total N (manuscriptWSeedMovingFeedbackLong N Dmove)
  let L := Lpos - Lneg + Lord + Lmov
  have hW : 0 ≤ W := by
    unfold W singularNormalization
    exact div_nonneg (mul_nonneg (singularSeries_pos N).le (Nat.cast_nonneg _)) (sq_nonneg _)
  have hpos : total N anchors ≤ (Bpos + r) * T + Lpos + delta / 2 * W := hbase hEven E
  have hn : total N neg ≤ -(Bneg - r) * T - total N S - Lneg + delta / 2 * W := by
    have hh := hnegative hEven E
    change total N neg ≤ -((Bneg - r) * T) - total N S - Lneg + delta / 2 * W at hh
    simpa only [← neg_mul] using hh
  have h1 : total N ord ≤ total N corner + (1 + r) * ((P + r) * T - total N F) + Lord + delta / 2 * W := by
    have hh := hpair hEven E
    change total N ord ≤ total N corner + (1 + r) * total N (fun t q => (P + r) * theta t q - F t q) +
      Lord + delta / 2 * W at hh
    simp only [T, total, Finset.sum_sub_distrib, Finset.mul_sum] at hh ⊢
    exact hh
  have h2 : total N mov ≤ (1 + r) * ((M + r) * T - total N G) + Lmov + delta / 2 * W := by
    have hh := hmove hEven E
    change total N mov ≤ (1 + r) * total N (fun t q => (M + r) * theta t q - G t q) +
      Lmov + delta / 2 * W at hh
    simp only [T, total, Finset.sum_sub_distrib, Finset.mul_sum] at hh ⊢
    exact hh
  have htail : total N corner + total N tail ≤ (D + r) * T + delta / 2 * W := by
    let gam (t : ℕ × ℕ) (q : ℕ) := manuscriptGamma N (b t q) (z t q (227 / 50)) (z t q (353 / 100))
      (z t q (29 / 10)) (z t q (61 / 25)) (z t q (11 / 5))
    let head (t : ℕ × ℕ) (q : ℕ) := gam t q 7 + gam t q 8
    have hh : total N (manuscriptWSeedCornerAndSwitched N) ≤ total N head + (D + r) * T + r * W :=
      hcorner hEven
    have heq : total N corner + total N tail = total N (manuscriptWSeedCornerAndSwitched N) - total N head := by
      unfold total
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun q _ => manuscriptWSeed_feedback_corner_tail_eq N t q))
    rw [heq]
    linarith only [hh, mul_le_mul_of_nonneg_right hrd hW]
  have htailAll : total N (manuscriptWSeedFeedbackRemainder N) =
      total N anchors + total N neg + total N ord + total N mov + total N tail := by
    simp only [total, ← Finset.sum_add_distrib]
    rfl
  have hc : total N (manuscriptWSeedFeedbackCount N) ≤ (1 - J) * V := by
    refine le_trans ?_ (hchild hEven)
    exact Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun q hq =>
      manuscriptWSeed_feedback_count_le_seed_count hN hEven ht hq))
  have hPaidR : total N (manuscriptWSeedFeedbackRemainder N) +
      total N (manuscriptWSeedFeedbackCount N) + r * T ≤
      (5 * (1 - 20249 / 1000000 - (13 / 100) * J) + epsilon) * T + L + 5 * (delta / 2) * W := by
    rw [htailAll]
    have hcoef := mul_le_mul_of_nonneg_right hcoeff hT
    have hcredit := mul_le_mul_of_nonneg_left hmass' hJ.le
    unfold L
    linarith only [hpos, hn, h1, h2, htail, hpartition, hc, hcoef, hcredit,
      mul_nonneg hr.le hF, mul_nonneg hr.le hG]
  have hs := hseed hEven E
  have hconvert : (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
      (manuscriptWSeedTwentyOne N t q + r * theta t q)) =
      total N (manuscriptWSeedFeedbackRemainder N) + total N (manuscriptWSeedFeedbackCount N) + r * T := by
    unfold T total
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro q hq
    rw [manuscriptWSeed_twentyOne_feedback_split (by omega : 1 < N) ht hq]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div] at hs
  change (∑ t ∈ manuscriptRows N E,
      (sourceSieveCount N (t.1 * t.2) (t.1 * t.2 * N) (manuscriptSeedParentCutoff N t) : ℝ)) -
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        (manuscriptWSeedTwentyOne N t q + r * theta t q)) / 5 - delta / 2 * W ≤ currentChenUpsilon6 N E at hs
  rw [hconvert] at hs
  have hlong : total N (fun t q => manuscriptWSeedBaseLong N Dpos t q -
      manuscriptWSeedSingletonFeedbackLong N beta Dneg t q +
      manuscriptWSeedOrdinaryFeedbackLong N Dpair t q + manuscriptWSeedMovingFeedbackLong N Dmove t q) = L := by
    simp only [L, Lpos, Lneg, Lord, Lmov, total, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hlong]
  change _ - ((5 * (1 - 20249 / 1000000 - (13 / 100) * J) + epsilon) * T + L) / 5 -
    delta * W ≤ currentChenUpsilon6 N E
  linarith only [hs, hPaidR]

end

end ImbalancedChen.P5U6CausalLevelGeometry
