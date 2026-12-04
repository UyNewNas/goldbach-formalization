import ImbalancedChen.P5ZU1011OriginalSameQSeedSwitched
import ImbalancedChen.P5U6ManuscriptSwitchedBudget
import ImbalancedChen.P5U6ManuscriptSeedScalar

/-! The frozen switched bulk coefficients on the actual F086 common-level cells. -/

namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed

noncomputable section

open Finset Filter U11Integral Wu2008DoubleSieve
open scoped Classical BigOperators
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalSixteenStaticCellWinner (chosenTag)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy)
open U1011OriginalSixteenJointNearCapCompiler (ordinaryTuples)
open P2EnhancedTwentyOneSameQWeighted (cutoff Theta Theta_pos)
open P5U6CausalLevelGeometry (a switchRoughNonunitCount eventually_switch_triple_bulk_le_theta
  manuscriptWSeedSwitchTripleIntegral_eq_frozen eventually_switch_late_bulk_le_frozen
  manuscriptWSeedSwitchLateBulkMass sum_switch_Icc frozenSwitchNonunitMass frozenSwitchNonunitMass_cost_le
  manuscriptWSeedOrdinaryCost manuscriptWSeedOrdinaryCost_le_certified)
open P2SeedOmegaLiteralFunctional (switchedMass badMassLog switchCost)
open P5OriginalCoefficientArithmetic (K0)
open P2SeedOmegaLiteralFibre (omegaCap ordinaryTriangle ordinaryRectangle a1 a2)
open P5U6CausalLevelGeometry (manuscriptWSeedOrdinaryPairIntegral)

private theorem joint_switch_rough_argument {N : ℕ} {level : ℝ} {E : ℕ × ℕ → Prop}
    {t : Four} (hN : 1 < N) (ht : t ∈ P5U1011JointOverlap.jointSelector N E)
    (hlevel : level < 153 / 256) (hU : 1 < (N : ℝ) ^ level / (fullPrefix t : ℝ)) :
    2 ≤ Real.log ((N : ℝ) / (fullPrefix t : ℝ)) /
      Real.log ((N : ℝ) ^ level / (fullPrefix t : ℝ)) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 := zero_lt_one.trans hNr
  have hlog := Real.log_pos hNr
  have hb : (0 : ℝ) < fullPrefix t := Nat.cast_pos.mpr (Finset.prod_pos (fun k _ => (slots_prime ht k).pos))
  have hprod : 4 * a * Real.log N ≤ Real.log (fullPrefix t : ℝ) := by
    unfold fullPrefix
    rw [Nat.cast_prod, Real.log_prod (fun k _ => (Nat.cast_pos.mpr (slots_prime ht k).pos : (0 : ℝ) < _).ne')]
    have hterm (k : Fin 4) : a * Real.log N ≤ Real.log (slots t k : ℝ) := by
      rw [← Real.log_rpow hN0]
      exact Real.log_le_log (Real.rpow_pos_of_pos hN0 _) (joint_slot_floor hN ht k)
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun k _ => hterm k)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_assoc] using hh
  apply (le_div_iff₀ (Real.log_pos hU)).mpr
  rw [Real.log_div (Real.rpow_pos_of_pos hN0 _).ne' hb.ne', Real.log_rpow hN0,
    Real.log_div hN0.ne' hb.ne']
  have hc := mul_le_mul_of_nonneg_right hlevel.le hlog.le
  unfold a at hprod
  linarith only [hc, hprod, hlog.le]

/-- Every admitted short-seed cell satisfies the thirteen frozen bulk bounds
at the actual four-prefix level, with a single eventual cutoff. -/
theorem eventually_cell_gammaNineTwentyOne_nonunit_le_frozen {n : ℕ} (E : ℕ × ℕ → Prop)
    {eta : ℚ} (heta : 0 < eta) (j : Grid n) (hordinary : chosenTag (gridBox n j) ≠ 0)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    let B := gridBox n j
    let p := boxPolicy B
    let level := (nu p B eta : ℝ) - 20 * (delta p B eta : ℝ)
    level - (∑ i : Fin 4, (B.lo i : ℝ)) ≤ (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    ∀ᶠ N : ℕ in atTop,
      let Q := (N : ℝ) ^ level
      let S := (ordinaryTuples n N E).filter (fun t => coordinates N t ∈ cell n j)
      (singularSeries N / Real.log N) * gammaNineTwentyOneNonunitMass N Q S ≤
        (frozenSwitchNonunitMass + epsilon) * Theta N Q (S.image fullPrefix) (fun _ => 1) := by
  intro B p level hshort
  let r := epsilon / 13
  have hr : 0 < r := by dsimp only [r]; positivity
  have htriple := (eventually_all_finset (Finset.univ : Finset (Fin 7))).mpr (fun k _ =>
    eventually_switch_triple_bulk_le_theta k r hr)
  have hlate := (eventually_all_finset (Finset.univ : Finset (Fin 6))).mpr (fun k _ =>
    eventually_switch_late_bulk_le_frozen k r hr)
  filter_upwards [htriple, hlate, eventually_ge_atTop (4 : ℕ)] with N htriple hlate hN
  intro Q S
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  let D := S.image fullPrefix
  let C := wuSingularSeries N / Real.log N
  let F (i : ℕ) (t : Four) := ∑ l ∈ seedSwitchTuples N Q (fullPrefix t) i,
    (((seedSwitchCofactors N (fullPrefix t) l).erase 1).card : ℝ)
  let T := Theta N Q D (fun _ => 1)
  have hC : 0 ≤ C := div_nonneg (wuSingularSeries_pos N (by omega)).le (Real.log_pos hNr).le
  have hS : (S : Set Four) ⊆ P5U1011JointOverlap.jointSelector N E :=
    fun _ ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hinj := prefix_injOn_joint.mono hS
  have hsum : (∑ t ∈ S, Theta N Q {fullPrefix t} (fun _ => 1)) = T := by
    simp only [T, D, Theta, Finset.sum_singleton, Finset.mul_sum]
    rw [Finset.sum_image (fun t ht u hu he => hinj ht hu he)]
  obtain ⟨hprofile, hlevel⟩ := cell_level_bounds heta j hordinary
  have hgeometry (t : Four) (ht : t ∈ S) : 0 < fullPrefix t ∧ 1 < Q / (fullPrefix t : ℝ) ∧
      (N : ℝ) ^ a ≤ Q / (fullPrefix t : ℝ) ∧
      2 ≤ Real.log ((N : ℝ) / (fullPrefix t : ℝ)) / Real.log (Q / (fullPrefix t : ℝ)) := by
    have hf := (cell_row_bounds hN1 E heta j ht hprofile hshort).1
    have hU : 1 < Q / (fullPrefix t : ℝ) :=
      (Real.one_lt_rpow hNr (by norm_num [a])).trans_le hf
    exact ⟨Finset.prod_pos (fun k _ => (slots_prime (hS ht) k).pos), hU, hf,
      joint_switch_rough_argument hN1 (hS ht) hlevel hU⟩
  have htrim (i : ℕ) (t : Four) : F i t ≤
      ∑ l ∈ seedSwitchTuples N Q (fullPrefix t) i, switchRoughNonunitCount N (fullPrefix t) l := by
    apply Finset.sum_le_sum
    intro l _
    unfold seedSwitchCofactors switchRoughNonunitCount
    exact_mod_cast Finset.card_le_card (Finset.erase_subset_erase 1 (Finset.filter_subset _ _))
  have hacc (i : ℕ) (c : ℝ)
      (h : ∀ t ∈ S, C * F i t ≤ c * Theta N Q {fullPrefix t} (fun _ => 1)) :
      C * (∑ t ∈ S, F i t) ≤ c * T := by
    rw [Finset.mul_sum, ← hsum, Finset.mul_sum]
    exact Finset.sum_le_sum h
  have h₁ (k : Fin 7) : C * (∑ t ∈ S, F (9 + k.val) t) ≤
      (switchedMass (Fin.castLE (by decide : 7 ≤ 13) k) / 4 + r) * T := by
    apply hacc
    intro t ht
    obtain ⟨hb, hU, hf, ha⟩ := hgeometry t ht
    have hi : 9 + k.val ∈ Finset.Icc 9 21 := Finset.mem_Icc.mpr ⟨by omega, by have := k.isLt; omega⟩
    have h := htriple k (Finset.mem_univ k) Q (fullPrefix t) hb hU hf ha (seedSwitchTuples N Q (fullPrefix t) (9 + k.val))
      (fun _ hl => seedSwitchTuples_mem_manuscript hU.le hi hl)
    rw [manuscriptWSeedSwitchTripleIntegral_eq_frozen] at h
    exact (mul_le_mul_of_nonneg_left (htrim _ _) hC).trans h
  have h₂ (k : Fin 6) : C * (∑ t ∈ S, F (16 + k.val) t) ≤
      (manuscriptWSeedSwitchLateBulkMass k / 4 + r) * T := by
    apply hacc
    intro t ht
    obtain ⟨hb, hU, hf, _⟩ := hgeometry t ht
    have hi : 16 + k.val ∈ Finset.Icc 9 21 := Finset.mem_Icc.mpr ⟨by omega, by have := k.isLt; omega⟩
    have h := hlate k (Finset.mem_univ k) Q (fullPrefix t) hb hU hf (seedSwitchTuples N Q (fullPrefix t) (16 + k.val))
      (fun _ hl => seedSwitchTuples_mem_manuscript hU.le hi hl)
    exact (mul_le_mul_of_nonneg_left (htrim _ _) hC).trans h
  have hunion : Finset.Icc 9 21 = Finset.Icc 9 15 ∪ Finset.Icc 16 21 := by decide
  have hdisjoint : Disjoint (Finset.Icc 9 15) (Finset.Icc 16 21) := by decide
  rw [currentChen_singularSeries_eq_liuSingularSeries, ← wuSingularSeries_eq_liu N (by omega)]
  change C * (∑ i ∈ Finset.Icc 9 21, ∑ t ∈ S, F i t) ≤ (frozenSwitchNonunitMass + epsilon) * T
  rw [hunion, Finset.sum_union hdisjoint,
    ← show 9 + 7 - 1 = (15 : ℕ) by decide,
    ← show 16 + 6 - 1 = (21 : ℕ) by decide,
    sum_switch_Icc 9 7 (by decide), sum_switch_Icc 16 6 (by decide), mul_add,
    Finset.mul_sum, Finset.mul_sum]
  refine (add_le_add (Finset.sum_le_sum (fun k _ => h₁ k)) (Finset.sum_le_sum (fun k _ => h₂ k))).trans_eq ?_
  simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, frozenSwitchNonunitMass, r]
  ring

/-- The certified frozen seed gain on an actual common-level short-seed cell. -/
theorem exists_cell_short_seed_with_certified_gain {n : ℕ} (E : ℕ × ℕ → Prop)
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
          (5 * (1 - 20249 / 1000000) + epsilon) * Theta N Q D (fun _ => 1) +
          (gammaOneLongAP N Q D X₁ - gammaTwoFourLongAP N Q D beta X₂ + gammaFiveSixLongAP N Q D X₃ +
            gammaFiveCornerSignedAP N Q S (M N) (rho N) + gammaSevenEightLongAP N Q D X₄ +
            gammaNineTwentyOneSignedAP N Q S (M N) (rho N)) + reserve * singularNormalization N := by
  intro B p level policy M rho hshort hA
  let pairs := (∑ i : Fin 2, manuscriptWSeedOrdinaryPairIntegral i) +
    ordinaryTriangle a1 + ordinaryRectangle a1 a2
  let base := 4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) -
    ∑ i : Fin 3, P2EnhancedSingletonBaseIntegral.singletonBase (227 / 50) (singletonArgs i)
  let corner := K0 * omegaCap * (227 / 50) / 4 * badMassLog
  let denom := 7 + |pairs| + K0
  have hK : 0 < K0 := by norm_num [K0]
  have hdenom : 0 < denom := by unfold denom; positivity
  let d := min 1 (epsilon / denom)
  have hd : 0 < d := lt_min zero_lt_one (div_pos hepsilon hdenom)
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hdε : d * denom ≤ epsilon := (le_div_iff₀ hdenom).mp (min_le_right _ _)
  have hdp := mul_le_mul_of_nonneg_left (le_abs_self pairs) hd.le
  have hdd : d * d ≤ d := (mul_le_mul_of_nonneg_left hd₁ hd.le).trans_eq (mul_one _)
  have hbudget : base + 2 * d + (1 + d) * (pairs + 2 * d) + corner +
      K0 * (frozenSwitchNonunitMass + d) ≤ 5 * (1 - 20249 / 1000000) + epsilon := by
    have hcost : base + pairs + corner + switchCost ≤ 5 * (1 - 20249 / 1000000) :=
      by simpa only [manuscriptWSeedOrdinaryCost, base, pairs, corner, singletonArgs, add_assoc]
        using manuscriptWSeedOrdinaryCost_le_certified
    have hslack : 2 * d + (1 + d) * (pairs + 2 * d) - pairs + K0 * d ≤ epsilon := by
      dsimp only [denom] at hdε
      nlinarith only [hdε, hdp, hdd, hd.le]
    nlinarith only [hcost, frozenSwitchNonunitMass_cost_le, hslack]
  obtain ⟨beta, hβ, hβ8, hβlevel, hβfloor, X₁, X₂, X₃, X₄, hX₁, hX₂, hX₃, hX₄, hs⟩ :=
    exists_cell_short_seed_with_all_gamma E heta j hordinary (h := h) (m := m) he hp hreserve
      d reserve hd hreserve' hshort hA
  have hbulk := eventually_cell_gammaNineTwentyOne_nonunit_le_frozen E heta j hordinary d hd hshort
  refine ⟨beta, hβ, hβ8, hβlevel, hβfloor, X₁, X₂, X₃, X₄, hX₁, hX₂, hX₃, hX₄, ?_⟩
  filter_upwards [hs, hbulk, eventually_ge_atTop (4 : ℕ)] with N hs hbulk hN
  intro hEven Q S D
  have hN1 : 1 < N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN1
  have hprofile := (cell_level_bounds heta j hordinary).1
  have hTheta : 0 ≤ Theta N Q D (fun _ => 1) := by
    rcases D.eq_empty_or_nonempty with hempty | hD
    · rw [hempty]; simp [Theta]
    have hgeom (p : ℕ) (hp : p ∈ D) : 0 < p ∧ 1 < Q / (p : ℝ) := by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      have hh := (cell_row_bounds hN1 E heta j ht hprofile hshort).1
      have ht' : t ∈ P5U1011JointOverlap.jointSelector N E :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      exact ⟨Finset.prod_pos (fun k _ => (slots_prime ht' k).pos),
        (Real.one_lt_rpow hNr (by norm_num)).trans_le hh⟩
    obtain ⟨p, hp⟩ := hD
    exact (Theta_pos hN Q D (fun _ => 1) (fun p hp => (hgeom p hp).1) (fun _ _ => zero_le_one)
      (fun p hp => (hgeom p hp).2) ⟨p, hp, zero_lt_one⟩).le
  have hb := mul_le_mul_of_nonneg_left hbulk hK.le
  have hp := mul_le_mul_of_nonneg_right hbudget hTheta
  have hs' := hs hEven
  dsimp only [base, pairs, corner, D] at hb hp hs' ⊢
  linarith only [hs', hb, hp]

end

end ImbalancedChen.P5Z.U1011OriginalSameQSeed
