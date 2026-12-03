import ImbalancedChen.P5U6ManuscriptMovingPairs
import ImbalancedChen.P2EnhancedSeedD5PlusLogFubini
import ImbalancedChen.P2SeedOmegaOriginalNumerical

/-! Exact identification of the ordinary W2 seed cost with the frozen functional. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open MeasureTheory Set Finset Wu2008DoubleSieve
open scoped Classical Interval BigOperators
open P2EnhancedSeedD5PlusGeometry (D5plus)
open P2EnhancedSeedPairD6Primitive (D6)
open P2SeedOmegaLiteralFibre (a0 a1 a2 a3 b s0 phi1 K omegaCap corner badLower
  pairKernel pairLog pair_fibre ordinaryTriangle ordinaryRectangle bad_pair_partition)
open P2SeedOmegaLiteralFunctional
open P2EnhancedSingletonBaseIntegral (singletonBase)
open P5OriginalCoefficientArithmetic (K0)

private def ordinaryFifthUpper (u : ℝ) : ℝ := max u (min a2 (1 - 2 * u))

private theorem ordinaryFifthUpper_bounds {u : ℝ} (hu : u ≤ a2) :
    u ≤ ordinaryFifthUpper u ∧ ordinaryFifthUpper u ≤ a2 :=
  ⟨le_max_left _ _, max_le hu (min_le_left _ _)⟩

private theorem ordinaryFifthUpper_eq_left {u : ℝ} (hu : u ≤ corner) :
    ordinaryFifthUpper u = a2 := by
  have hcut : a2 ≤ 1 - 2 * u := by norm_num [corner, a2] at hu ⊢; linarith only [hu]
  have huu : u ≤ a2 := hu.trans (by norm_num [corner, a2])
  simp only [ordinaryFifthUpper, min_eq_left hcut, max_eq_right huu]

private theorem ordinaryFifthUpper_eq_bad {u : ℝ} (hu : corner ≤ u) :
    ordinaryFifthUpper u = badLower u := by
  have hcut : 1 - 2 * u ≤ a2 := by norm_num [corner, a2] at hu ⊢; linarith only [hu]
  simp only [ordinaryFifthUpper, badLower, min_eq_right hcut]

private theorem ordinary_fibre_intervalIntegrable (lo hi : ℝ → ℝ)
    (hlo : Continuous lo) (hhi : Continuous hi)
    (hbounds : ∀ u ∈ Icc a0 a2, u ≤ lo u ∧ lo u ≤ hi u ∧ hi u ≤ a2) :
    IntervalIntegrable (fun u => ∫ v in lo u..hi u, pairKernel u v) volume a0 a2 := by
  have hpos (u : ℝ) (hu : u ∈ Icc a0 a2) : 0 < u ∧ 0 < lo u ∧ hi u < 1 - u := by
    obtain ⟨hl, hle, hh⟩ := hbounds u hu
    have hu0 : 0 < u := (by norm_num [a0] : (0 : ℝ) < a0).trans_le hu.1
    exact ⟨hu0, hu0.trans_le hl, by linarith only [hu.2, hh, (show a2 < 1 / 2 by norm_num [a2])]⟩
  have hnum : Continuous (fun u => hi u * (1 - u - lo u)) := by fun_prop
  have hden : Continuous (fun u => lo u * (1 - u - hi u)) := by fun_prop
  have hcont : ContinuousOn (fun u => pairLog u (lo u) (hi u)) (Icc a0 a2) := by
    unfold pairLog
    have hden_pos (u : ℝ) (hu : u ∈ Icc a0 a2) : 0 < lo u * (1 - u - hi u) :=
      mul_pos (hpos u hu).2.1 (sub_pos.mpr (hpos u hu).2.2)
    have hlog := (hnum.continuousOn.div hden.continuousOn (fun u hu => (hden_pos u hu).ne')).log
      (fun u hu => (div_pos (mul_pos ((hpos u hu).2.1.trans_le (hbounds u hu).2.1)
        (sub_pos.mpr ((hbounds u hu).2.1.trans_lt (hpos u hu).2.2))) (hden_pos u hu)).ne')
    exact hlog.div (by fun_prop) fun u hu =>
      (mul_pos (hpos u hu).1 (sub_pos.mpr (hu.2.trans_lt (by norm_num [a2])))).ne'
  have hle : a0 ≤ a2 := by norm_num [a0, a2]
  apply (hcont.intervalIntegrable_of_Icc (μ := volume) hle).congr
  intro u hu
  rw [uIoc_of_le hle] at hu
  have hu' : u ∈ Icc a0 a2 := ⟨hu.1.le, hu.2⟩
  exact (pair_fibre (hpos u hu').1 (hpos u hu').2.1 (hbounds u hu').2.1 (hpos u hu').2.2).symm

private theorem ordinaryFifth_eq_nested :
    manuscriptWSeedOrdinaryPairIntegral 0 =
      ∫ u in a0..a2, ∫ v in u..ordinaryFifthUpper u, pairKernel u v := by
  have hK : IntegrableOn P2EnhancedSeedPairD6Primitive.pairKernel D5plus :=
    (P2EnhancedSeedD5PlusLogFubini.continuousOn_pairKernel.integrableOn_compact isCompact_Icc).mono_set
      P2EnhancedSeedD5PlusGeometry.D5plus_subset_closed
  change (∫ x in D5plus, P2EnhancedSeedPairD6Primitive.pairKernel x) = _
  apply manuscriptWSeed_pair_integral_eq_fibres D5plus id ordinaryFifthUpper
    P2EnhancedSeedD5PlusGeometry.measurableSet_D5plus hK (by norm_num [a0, a2])
  · intro u v
    rw [P2EnhancedSeedD5PlusGeometry.D5plus_dictionary]
    change (a0 < u ∧ u < v ∧ v < a2 ∧ v + 2 * u < 1) ↔
      (a0 < u ∧ u < a2) ∧ (u < v ∧ v < ordinaryFifthUpper u)
    constructor
    · rintro ⟨hu, huv, hv, hg⟩
      exact ⟨⟨hu, huv.trans hv⟩, huv,
        (lt_min hv (by linarith only [hg])).trans_le (le_max_right _ _)⟩
    · rintro ⟨⟨hu, _⟩, huv, hv⟩
      have hm : v < min a2 (1 - 2 * u) := (lt_max_iff.mp hv).resolve_left (not_lt_of_ge huv.le)
      obtain ⟨ha, hb⟩ := lt_min_iff.mp hm
      exact ⟨hu, huv, ha, by linarith only [hb]⟩
  · intro u hu
    exact (ordinaryFifthUpper_bounds hu.2.le).1

/-- The fifth ordinary piece is the original triangle with the original
bad-corner ordinary cost removed once. -/
theorem manuscriptWSeedOrdinaryPairIntegral_zero_add_bad :
    manuscriptWSeedOrdinaryPairIntegral 0 + badOrdinaryDouble = ordinaryTriangle a2 := by
  let F (u : ℝ) := ∫ v in u..ordinaryFifthUpper u, pairKernel u v
  let G (u : ℝ) := ∫ v in ordinaryFifthUpper u..a2, pairKernel u v
  have hcut : Continuous ordinaryFifthUpper := by unfold ordinaryFifthUpper; fun_prop
  have hF : IntervalIntegrable F volume a0 a2 :=
    ordinary_fibre_intervalIntegrable id ordinaryFifthUpper continuous_id hcut fun _ hu =>
      ⟨le_rfl, (ordinaryFifthUpper_bounds hu.2).1, (ordinaryFifthUpper_bounds hu.2).2⟩
  have hG : IntervalIntegrable G volume a0 a2 :=
    ordinary_fibre_intervalIntegrable ordinaryFifthUpper (fun _ => a2) hcut continuous_const fun _ hu =>
      ⟨(ordinaryFifthUpper_bounds hu.2).1, (ordinaryFifthUpper_bounds hu.2).2, le_rfl⟩
  have hle : a0 ≤ a2 := by norm_num [a0, a2]
  have h₀c : a0 ≤ corner := by norm_num [a0, corner]
  have hca₂ : corner ≤ a2 := by norm_num [corner, a2]
  have hpiece : (∫ u in a0..a2, G u) = badOrdinaryDouble := by
    have hL := hG.mono_set (show [[a0, corner]] ⊆ [[a0, a2]] by
      simpa only [uIcc_of_le h₀c, uIcc_of_le hle] using Icc_subset_Icc_right hca₂)
    have hR := hG.mono_set (show [[corner, a2]] ⊆ [[a0, a2]] by
      simpa only [uIcc_of_le hca₂, uIcc_of_le hle] using Icc_subset_Icc_left h₀c)
    have hz : (∫ u in a0..corner, G u) = 0 := calc
      _ = ∫ u in a0..corner, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le h₀c] at hu
        dsimp only [G]
        rw [ordinaryFifthUpper_eq_left hu.2, intervalIntegral.integral_same]
      _ = _ := by simp
    have hbad : (∫ u in corner..a2, G u) =
        ∫ u in corner..a2, ∫ v in badLower u..a2, pairKernel u v := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hca₂] at hu
      dsimp only [G]
      rw [ordinaryFifthUpper_eq_bad hu.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals hL hR, hz, zero_add, hbad, bad_pair_partition]
    rfl
  rw [ordinaryFifth_eq_nested, ← hpiece]
  change (∫ u in a0..a2, F u) + (∫ u in a0..a2, G u) = ordinaryTriangle a2
  rw [← intervalIntegral.integral_add hF hG]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hle] at hu
  have hp : 0 < u := (by norm_num [a0] : (0 : ℝ) < a0).trans_le hu.1
  have hk : ContinuousOn (pairKernel u) (Icc u a2) := by
    unfold pairKernel
    apply continuousOn_const.div (by fun_prop)
    intro v hv
    exact (mul_pos (mul_pos hp (hp.trans_le hv.1))
      (by linarith only [hu.2, hv.2, (show a2 < 1 / 2 by norm_num [a2])])).ne'
  obtain ⟨hl, hh⟩ := ordinaryFifthUpper_bounds hu.2
  change F u + G u = ∫ v in u..a2, pairKernel u v
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hk.mono (Icc_subset_Icc_right hh)).intervalIntegrable_of_Icc hl)
    ((hk.mono (Icc_subset_Icc_left hl)).intervalIntegrable_of_Icc hh)

/-- The sixth ordinary piece is the frozen open rectangle integral. -/
theorem manuscriptWSeedOrdinaryPairIntegral_one_eq :
    manuscriptWSeedOrdinaryPairIntegral 1 = ordinaryRectangle a2 a3 := by
  change (∫ x in D6, P2EnhancedSeedPairD6Primitive.pairKernel x) = _
  apply manuscriptWSeed_pair_integral_eq_fibres D6 (fun _ => a2) (fun _ => a3)
    P2EnhancedSeedPairD6Primitive.measurableSet_D6 P2EnhancedSeedPairD6Primitive.integrableOn_pairKernel
    (by norm_num [a0, a1])
  · intro u v
    rw [P2EnhancedSeedPairD6Primitive.D6_dictionary]
    norm_num [Set.mem_Ioo, a0, a1, a2, a3, P2EnhancedSeedPairD6Primitive.uLo,
      P2EnhancedSeedPairD6Primitive.uHi, P2EnhancedSeedPairD6Primitive.vLo,
      P2EnhancedSeedPairD6Primitive.vHi, and_assoc]
  · intro _ _
    norm_num [a2, a3]


private theorem original_seed_upper_coefficient_eq {s : ℝ}
    (h₃ : 3 ≤ s) (h₅ : s ≤ 5) :
    wuUpperCoefficient s = 1 + correction s :=
  jr1965F_normalized_innerIntegral h₃ h₅

/-- The ordinary repaired seed cost, allowing the actual upper product
constant in the D5 corner. The switched tail keeps its frozen cost. -/
def manuscriptWSeedOrdinaryCost (upper : ℝ) : ℝ :=
  let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
  let base := 4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) -
    ∑ i, singletonBase (227 / 50) (args i)
  base + (∑ i : Fin 2, manuscriptWSeedOrdinaryPairIntegral i) +
    ordinaryTriangle a1 + ordinaryRectangle a1 a2 +
    upper * omegaCap * (227 / 50) / 4 * badMassLog + switchCost

/-- At the frozen product constant the cost is exactly five minus five
times the seed gain. The actual corner coefficient is tracked explicitly. -/
theorem manuscriptWSeedOrdinaryCost_eq_frozen (upper : ℝ) :
    manuscriptWSeedOrdinaryCost upper =
      5 - 5 * actualJ2omega + (upper - K) * omegaCap * (227 / 50) / 4 * badMassLog := by
  have hneg : (∑ i : Fin 3, singletonBase (227 / 50) ((![11 / 5, 29 / 10, 61 / 25] : Fin 3 → ℝ) i)) =
      negative b + negative a2 + negative a3 := by
    norm_num [Fin.sum_univ_succ, singletonBase, negative, a0, a2, a3, b, s0, Matrix.cons_val_succ]
    ring
  have hfifth : manuscriptWSeedOrdinaryPairIntegral 0 = ordinaryTriangle a2 - badOrdinaryDouble := by
    linarith only [manuscriptWSeedOrdinaryPairIntegral_zero_add_bad]
  unfold manuscriptWSeedOrdinaryCost
  dsimp only
  rw [original_seed_upper_coefficient_eq (by norm_num : (3 : ℝ) ≤ 227 / 50) (by norm_num),
    original_seed_upper_coefficient_eq (by norm_num : (3 : ℝ) ≤ 353 / 100) (by norm_num),
    hneg, Fin.sum_univ_two, hfifth, manuscriptWSeedOrdinaryPairIntegral_one_eq,
    actualJ2omega, badRoughDouble_eq_original_log]
  change _ = 5 - 5 * ((-(4 * correction s0 + correction phi1) +
    (negative b + negative a2 + negative a3) -
    (ordinaryTriangle a2 + ordinaryRectangle a2 a3 + ordinaryTriangle a1 + ordinaryRectangle a1 a2) -
    ((K * omegaCap * (227 / 50) / 4) * badMassLog - badOrdinaryDouble) - switchCost) / 5) + _
  rw [show (227 / 50 : ℝ) = s0 by rfl, show (353 / 100 : ℝ) = phi1 by rfl]
  ring

/-- Use the smaller actual A-line corner constant in the frozen seed
budget. This relaxation leaves all signed coefficients distinct. -/
theorem manuscriptWSeedOrdinaryCost_le_frozen :
    manuscriptWSeedOrdinaryCost K0 ≤ 5 - 5 * actualJ2omega := by
  have hB : 0 ≤ badMassLog := by
    rw [← manuscriptWSeedCornerIntegral_eq_badMassLog]
    unfold manuscriptWSeedCornerIntegral
    apply setIntegral_nonneg (measurableSet_primeAffineGateRegion _ _)
    intro x hx
    obtain ⟨hu, huv, _, _⟩ := (manuscriptWSeedCornerDomain_iff x).mp hx
    have hu0 := (by norm_num : (0 : ℝ) < 50 / 227).trans hu
    exact div_nonneg zero_le_one (mul_nonneg hu0.le (hu0.trans huv).le)
  have hcoeff : K0 - K ≤ 0 := by norm_num [K0, K]
  rw [manuscriptWSeedOrdinaryCost_eq_frozen]
  have hgap : (K0 - K) * omegaCap * (227 / 50) / 4 * badMassLog ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hcoeff (by norm_num [omegaCap])) (by norm_num))
        (by norm_num)) hB
  linarith only [hgap]

/-- The existing directed certificate now bounds the actual ordinary
seed cost at the A-line constant. -/
theorem manuscriptWSeedOrdinaryCost_le_certified :
    manuscriptWSeedOrdinaryCost K0 ≤ 5 * (1 - 20249 / 1000000) := by
  exact manuscriptWSeedOrdinaryCost_le_frozen.trans (by
    linarith only [P2SeedOmegaOriginalNumerical.actualJ2omega_gt_safe_base])

end

end ImbalancedChen.P5U6CausalLevelGeometry
