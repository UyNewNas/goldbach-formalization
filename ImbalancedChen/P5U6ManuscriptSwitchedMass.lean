import ImbalancedChen.P5U6ManuscriptSwitchedProduct
import ImbalancedChen.P5U6ManuscriptCornerGeometry
import MathlibNt.Wu2008DoubleSieve.NonunitRoughUniformCore

/-! Uniform cofactor mass and the low-product unit payment for the
literal W2 positive switched boxes. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve LiLiuPrereqBuchstab
open scoped Classical BigOperators
open P2EnhancedTwentyOneManuscriptWords (manuscriptTuples manuscriptBox edge)
open P2EnhancedTwentyOneSameQWeighted (cutoff cutoff_order)

private theorem early_switch_index {i : ℕ} (hi : i ∈ Finset.Icc 9 19) :
    i ∈ secondFunctionalMotherPrefixIndices := by
  have hs : Finset.Icc 9 19 ⊆ secondFunctionalMotherPrefixIndices.toFinset := by decide
  exact List.mem_toFinset.mp (hs hi)

/-- The selected switched slots stay below the actual seed ceiling. -/
private theorem switch_slot_le_seed_cutoff {N i q : ℕ} {t : ℕ × ℕ}
    {l : List ℕ} (hl : l ∈ manuscriptWSeedSwitchTuples N t q i)
    (hU : 1 ≤ manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)) :
    ∀ p ∈ l, (p : ℝ) ≤ cutoff (manuscriptPrimeLevel N t) (t.1 * t.2 * q) (11 / 5) := by
  let z := cutoff (manuscriptPrimeLevel N t) (t.1 * t.2 * q)
  obtain ⟨h01, h12, h23, h3s⟩ := cutoff_order (manuscriptPrimeLevel N t) (t.1 * t.2 * q) hU
  have htop (j : ℕ) : edge (z (227 / 50)) (z (353 / 100)) (z (29 / 10))
      (z (61 / 25)) (z (11 / 5)) j ≤ z (11 / 5) := by
    unfold edge
    split_ifs <;> first
      | exact h01.trans (h12.trans (h23.trans h3s))
      | exact h12.trans (h23.trans h3s)
      | exact h23.trans h3s
      | exact h3s
      | rfl
  have hbands := (Finset.mem_filter.mp hl).2
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
  have h := hbands.get hj (by rw [← hbands.length_eq]; exact hj)
  rcases le_or_gt i 8 with hi | hi
  · rw [if_pos hi] at h
    exact h.2.le.trans (htop _)
  · rw [if_neg (not_le.mpr hi)] at h
    exact h.2.trans (htop _)

/-- For Gamma9--19 the actual selected product at cofactor one stays a
fixed power below the target. The exponent is the original gap
`2 - 4/(11/5)` times the common lower bound on the residual log scale. -/
theorem manuscriptWSeed_early_switch_unit_product_le {N q i : ℕ} (hN : 1 < N)
    (hi : i ∈ Finset.Icc 9 19) {E : ℕ × ℕ → Prop} {t : ℕ × ℕ}
    (ht : t ∈ manuscriptRows N E) (hq : q ∈ manuscriptWSeedPrimes N t)
    {l : List ℕ} (hl : l ∈ manuscriptWSeedSwitchTuples N t q i) :
    ((t.1 * t.2 * q * l.prod : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 - 2 * a / 11) := by
  let b := t.1 * t.2 * q
  let U := manuscriptPrimeLevel N t / (b : ℝ)
  obtain ⟨hb, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted hN ht hq
  change 1 < U at hU
  have hU0 := zero_lt_one.trans hU
  have hlogU := Real.log_pos hU
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨hUlarge, halpha⟩ := manuscriptWSeed_parent_rough_geometry hN ht hq
  change (N : ℝ) ^ a < U at hUlarge
  change 2 ≤ Real.log ((N : ℝ) / (b : ℝ)) / Real.log U at halpha
  have hparent := (le_div_iff₀ hlogU).mp halpha
  rw [Real.log_div hN0.ne' hb0.ne'] at hparent
  have hlarge := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hUlarge.le
  rw [Real.log_rpow hN0] at hlarge
  have hlen : l.length ≤ 4 := by
    rw [(manuscriptWSeed_switch_tuple_mem hl).1]
    obtain ⟨hi9, hi19⟩ := Finset.mem_Icc.mp hi
    interval_cases i <;> decide
  have hp (p : ℕ) (hp : p ∈ l) : p.Prime := ((manuscriptWSeed_switch_tuple_mem hl).2.2 p hp).1
  have hp0 (p : ℕ) (hp' : p ∈ l) : (0 : ℝ) < p := by exact_mod_cast (hp p hp').pos
  have hlogp (p : ℕ) (hp' : p ∈ l) : Real.log (p : ℝ) ≤ (5 / 11 : ℝ) * Real.log U := by
    have hbnd : (p : ℝ) ≤ U ^ (1 / (11 / 5 : ℝ)) := switch_slot_le_seed_cutoff hl hU.le p hp'
    have h := Real.log_le_log (hp0 p hp') hbnd
    rw [Real.log_rpow hU0] at h
    norm_num at h ⊢
    exact h
  have hlogprod : Real.log (l.prod : ℝ) ≤ (20 / 11 : ℝ) * Real.log U := by
    rw [Nat.cast_list_prod, Real.log_list_prod, List.map_map]
    · calc
        _ ≤ (l.length : ℝ) * ((5 / 11 : ℝ) * Real.log U) := by
          have hsum := List.sum_le_card_nsmul (l.map (fun p : ℕ => Real.log (p : ℝ)))
            ((5 / 11 : ℝ) * Real.log U) (by simpa only [List.forall_mem_map] using hlogp)
          simpa only [Function.comp_def, List.length_map, nsmul_eq_mul] using hsum
        _ ≤ (4 : ℝ) * ((5 / 11 : ℝ) * Real.log U) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
        _ = _ := by ring
    · intro z hz
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hz
      exact (hp0 p hp').ne'
  have hl0 : (0 : ℝ) < (l.prod : ℝ) := by
    exact_mod_cast List.prod_pos (fun p hp' => (hp p hp').pos)
  change ((b * l.prod : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul, ← Real.log_le_log_iff (mul_pos hb0 hl0) (Real.rpow_pos_of_pos hN0 _),
    Real.log_mul hb0.ne' hl0.ne', Real.log_rpow hN0]
  nlinarith only [hlogprod, hparent, hlarge]

-- The fixed W2 slot floor keeps the logarithmic argument within the
-- pinned uniform theorem's range. The transition uses the exact prime count.
theorem eventually_seed_nonunit_rough_bound (tau : ℝ) (htau : 0 < tau) :
    ∀ᶠ N : ℕ in atTop, ∀ X z : ℝ, X ≤ (N : ℝ) →
      (N : ℝ) ^ (a / (227 / 50)) ≤ z →
      (((roughNumbers X z).erase 1).card : ℝ) ≤
        if z ≤ X then (buchstab (Real.log X / Real.log z) + tau) * X / Real.log z else 0 := by
  let eta := a / (227 / 50)
  have heta : 0 < eta := by norm_num [eta, a]
  obtain ⟨Zp, hZp, hprime⟩ := NonunitRoughUniform.exists_primePi_upper htau
  obtain ⟨Zb, _, hrough⟩ := roughCount_uniform_buchstab (u₀ := 3 / 2) (by norm_num) htau
  have hZ : ∀ᶠ N : ℕ in atTop, max Zp Zb ≤ (N : ℝ) ^ eta :=
    ((tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hZ, eventually_ge_atTop (2 : ℕ)] with N hZ hN
  intro X z hX hz
  change (N : ℝ) ^ eta ≤ z at hz
  have hZpz := (le_max_left Zp Zb).trans (hZ.trans hz)
  have hZbz := (le_max_right Zp Zb).trans (hZ.trans hz)
  have hz1 := hZp.trans_le hZpz
  split_ifs with hzx
  · by_cases hu : Real.log X / Real.log z ≤ 3 / 2
    · exact NonunitRoughUniform.small_upper htau hz1 hzx hu (hprime X (hZpz.trans hzx))
    · have hlogz := Real.log_pos hz1
      have hX1 : 1 < X := hz1.trans_le hzx
      have hx0 := zero_lt_one.trans hX1
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      let u := Real.log X / Real.log z
      have hu1 : 1 ≤ u := NonunitRoughUniform.log_ratio_ge_one hz1 hzx
      have hlogX := Real.log_le_log hx0 hX
      have hlogZN := Real.log_le_log (Real.rpow_pos_of_pos hN0 eta) hz
      rw [Real.log_rpow hN0] at hlogZN
      have hu100 : u ≤ 100 := by
        change Real.log X / Real.log z ≤ 100
        apply (div_le_iff₀ hlogz).mpr
        have hη : 1 ≤ 100 * eta := by norm_num [eta, a]
        have hlogN : 0 ≤ Real.log (N : ℝ) := by
          exact (Real.log_pos hX1).le.trans hlogX
        nlinarith only [hlogZN, hη, hlogN, hlogX]
      obtain ⟨hB, herr⟩ := hrough X (hZbz.trans hzx) u ⟨le_of_not_ge hu, hu100⟩
      rw [NonunitRoughUniform.rpow_inv_log_ratio hz1 hzx] at herr
      let B := u * buchstab u * X / Real.log X
      change 0 < B at hB
      change |(roughCount X z : ℝ) / B - 1| < tau at herr
      have hb : (roughCount X z : ℝ) ≤ (1 + tau) * B := by
        apply (div_le_iff₀ hB).mp
        have h := (le_abs_self ((roughCount X z : ℝ) / B - 1)).trans herr.le
        linarith only [h]
      have hBeq : B = buchstab u * X / Real.log z := by
        dsimp only [B, u]
        field_simp [(Real.log_pos hX1).ne', hlogz.ne']
      have hC : (((roughNumbers X z).erase 1).card : ℝ) ≤ (roughCount X z : ℝ) :=
        (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card (Finset.erase_subset _ _))
      refine hC.trans (hb.trans ?_)
      rw [hBeq]
      change _ ≤ (buchstab u + tau) * X / Real.log z
      have hω := buchstab_le_one hu1
      calc
        _ = ((1 + tau) * buchstab u) * X / Real.log z := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (by nlinarith only [mul_nonneg htau.le (sub_nonneg.mpr hω)]) hx0.le) hlogz.le
  · rw [NonunitRoughUniform.nonunit_empty hz1.le (lt_of_not_ge hzx), Finset.card_empty, Nat.cast_zero]

/-- The untrimmed nonunit cofactor mass at the original moving cutoff. -/
def switchRoughNonunitCount (N b : ℕ) (l : List ℕ) : ℝ :=
  (((roughNumbers ((N : ℝ) / ((b * l.prod : ℕ) : ℝ)) (l.getD (l.length - 2) 0)).erase 1).card : ℝ)

/-- The existing rough-count bound applies directly to the original windows
at any residual level satisfying the same logarithmic floor. -/
theorem eventually_switchRoughNonunitCount_le (tau : ℝ) (htau : 0 < tau) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : ℝ) (b i : ℕ), 0 < b →
      (N : ℝ) ^ a ≤ Q / (b : ℝ) → i ∈ secondFunctionalMotherPrefixIndices →
      let z := cutoff Q b
      ∀ l ∈ manuscriptTuples (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) i,
        let X := (N : ℝ) / ((b * l.prod : ℕ) : ℝ)
        let y := (l.getD (l.length - 2) 0 : ℝ)
        switchRoughNonunitCount N b l ≤
          if y ≤ X then (buchstab (Real.log X / Real.log y) + tau) * X / Real.log y else 0 := by
  filter_upwards [eventually_seed_nonunit_rough_bound tau htau] with N h
  intro Q b i hb hU hi z l hl X y
  have hdata := (manuscript_switch_tuple_mem hl).2.2
  have hfloor : (N : ℝ) ^ (a / (227 / 50)) ≤ z (227 / 50) := by
    unfold z cutoff
    rw [div_eq_mul_inv a, Real.rpow_mul (Nat.cast_nonneg _), one_div]
    exact Real.rpow_le_rpow (by positivity) hU (by norm_num)
  have hy := hfloor.trans (hdata _ (manuscript_switch_cutoff_mem hi hl)).2
  have hm := Nat.mul_pos hb (List.prod_pos (fun p hp => (hdata p hp).1.pos))
  exact h X y (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hm)) hy

/-- The literal cofactor mass minus the unit is bounded using the genuine
uniform Buchstab producer at the actual next-to-last cutoff, uniformly
including the closed transition `X = z`. -/
theorem eventually_manuscriptWSeed_switch_nonunit_mass_le (tau : ℝ) (htau : 0 < tau) :
    ∀ᶠ N : ℕ in atTop, ∀ (E : ℕ × ℕ → Prop), ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t, ∀ i ∈ Finset.Icc 9 21,
      ∀ l ∈ manuscriptWSeedSwitchTuples N t q i,
      let X := (N : ℝ) / ((t.1 * t.2 * q * l.prod : ℕ) : ℝ)
      let z := (l.getD (l.length - 2) 0 : ℝ)
      (((manuscriptWSeedSwitchCofactors N t q l).erase 1).card : ℝ) ≤
        if z ≤ X then (buchstab (Real.log X / Real.log z) + tau) * X / Real.log z else 0 := by
  filter_upwards [eventually_seed_nonunit_rough_bound tau htau, eventually_ge_atTop (2 : ℕ)]
    with N hrough hN
  intro E t ht q hq i hi l hl
  have hN1 : 1 < N := by omega
  have hI : Finset.Icc 9 21 ⊆ secondFunctionalMotherPrefixIndices.toFinset := by decide
  let m := t.1 * t.2 * q * l.prod
  let X := (N : ℝ) / (m : ℝ)
  let z := (l.getD (l.length - 2) 0 : ℝ)
  obtain ⟨hb, _, _, _, hz, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
  have hslots := (manuscriptWSeed_switch_tuple_mem hl).2.2
  have hm : 0 < m := mul_pos hb (List.prod_pos (fun p hp => (hslots p hp).1.pos))
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hX : X ≤ (N : ℝ) := div_le_self (Nat.cast_nonneg _) hm1
  have hz' : (N : ℝ) ^ (a / (227 / 50)) ≤ z :=
    hz.trans (hslots _ (manuscriptWSeed_switch_cutoff_mem (List.mem_toFinset.mp (hI hi)) hl)).2
  have hsub : (manuscriptWSeedSwitchCofactors N t q l).erase 1 ⊆ (roughNumbers X z).erase 1 :=
    Finset.erase_subset_erase _ (Finset.filter_subset _ _)
  have hcard := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
  exact hcard.trans (hrough X z hX hz')

private theorem eventually_manuscriptWSeed_early_switch_unit_mass_le_power :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      (∑ i ∈ Finset.Icc 9 19, ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ l ∈ manuscriptWSeedSwitchTuples N t q i,
          if 1 ∈ manuscriptWSeedSwitchCofactors N t q l then (1 : ℝ) else 0) ≤
        C * (N : ℝ) ^ (1 - 2 * a / 11) := by
  let I := Finset.Icc 9 19
  let R := Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1)
  let theta : ℝ := 1 - 2 * a / 11
  let C : ℝ := ∑ k ∈ R, (k ^ k : ℕ)
  refine ⟨(I.card : ℝ) * C, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  intro E
  have hN1 : 1 < N := by omega
  let M := Finset.Icc 1 ⌊(N : ℝ) ^ theta⌋₊
  let F (m : ℕ) : ℝ := if m ∈ M then 1 else 0
  have hFN (m : ℕ) : 0 ≤ F m := by unfold F; split_ifs <;> norm_num
  have hMc : (M.card : ℝ) ≤ (N : ℝ) ^ theta := by
    dsimp only [M]
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hcard (i k : ℕ) :
      (∑ w ∈ Part3.labelledPrimeTuples k N,
        manuscriptWSeedSwitchRankWeight N E i k w * F (Part3.labelledProduct w)) ≤
        (k ^ k : ℕ) * (N : ℝ) ^ theta := by
    let A := (Part3.labelledPrimeTuples k N).filter (fun w => Part3.labelledProduct w ∈ M)
    have hA := manuscriptCorner_labelled_card_le_of_product_mem A (Finset.filter_subset _ _) M
      (fun w hw => (Finset.mem_filter.mp hw).2)
    simp only [F, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    change (∑ w ∈ A, manuscriptWSeedSwitchRankWeight N E i k w) ≤ _
    calc
      _ ≤ ∑ _w ∈ A, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro w _
        unfold manuscriptWSeedSwitchRankWeight
        split_ifs <;> norm_num
      _ = (A.card : ℝ) := by simp
      _ ≤ (M.card : ℝ) * (k ^ k : ℕ) := by exact_mod_cast hA
      _ ≤ _ := by
        rw [mul_comm ((k ^ k : ℕ) : ℝ)]
        exact mul_le_mul_of_nonneg_right hMc (Nat.cast_nonneg _)
  have hper (i : ℕ) (hi : i ∈ I) :
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ l ∈ manuscriptWSeedSwitchTuples N t q i,
          if 1 ∈ manuscriptWSeedSwitchCofactors N t q l then (1 : ℝ) else 0) ≤
        C * (N : ℝ) ^ theta := by
    calc
      _ ≤ ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          ∑ l ∈ manuscriptWSeedSwitchTuples N t q i, ∑ r ∈ manuscriptWSeedSwitchCofactors N t q l,
            F (t.1 * t.2 * q * l.prod * r) := by
        apply Finset.sum_le_sum
        intro t ht
        apply Finset.sum_le_sum
        intro q hq
        apply Finset.sum_le_sum
        intro l hl
        let B := manuscriptWSeedSwitchCofactors N t q l
        by_cases hu : 1 ∈ B
        · change (if 1 ∈ B then 1 else 0) ≤ _
          rw [if_pos hu]
          have hb : 0 < t.1 * t.2 * q := (manuscriptWSeed_comparison_admitted hN1 ht hq).1
          have hlpos : 0 < l.prod :=
            List.prod_pos (fun p hp => ((manuscriptWSeed_switch_tuple_mem hl).2.2 p hp).1.pos)
          have hm : t.1 * t.2 * q * l.prod ∈ M :=
            Finset.mem_Icc.mpr ⟨mul_pos hb hlpos,
              Nat.le_floor (manuscriptWSeed_early_switch_unit_product_le hN1 hi ht hq hl)⟩
          have h1 := Finset.single_le_sum
            (f := fun r => F (t.1 * t.2 * q * l.prod * r)) (fun _ _ => hFN _) hu
          simpa only [mul_one, F, if_pos hm] using h1
        · change (if 1 ∈ B then 1 else 0) ≤ _
          rw [if_neg hu]
          exact Finset.sum_nonneg (fun _ _ => hFN _)
      _ = ∑ k ∈ R, ∑ w ∈ Part3.labelledPrimeTuples k N,
          manuscriptWSeedSwitchRankWeight N E i k w * F (Part3.labelledProduct w) :=
        (manuscriptWSeed_switch_product_sum hN1 (early_switch_index hi) E F).symm
      _ ≤ ∑ k ∈ R, (k ^ k : ℕ) * (N : ℝ) ^ theta := Finset.sum_le_sum (fun k _ => hcard i k)
      _ = _ := by rw [Finset.sum_mul]
  change (∑ i ∈ I, _) ≤ _
  calc
    _ ≤ ∑ _i ∈ I, C * (N : ℝ) ^ theta := Finset.sum_le_sum hper
    _ = ((I.card : ℝ) * C) * (N : ℝ) ^ theta := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
/-- Pay the entire unit-cofactor mass of Gamma9--19 uniformly in the row
mask, including both the original selected labels and their multiplicity. -/
theorem eventually_manuscriptWSeed_early_switch_unit_mass_le
    (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      (∑ i ∈ Finset.Icc 9 19, ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ l ∈ manuscriptWSeedSwitchTuples N t q i,
          if 1 ∈ manuscriptWSeedSwitchCofactors N t q l then (1 : ℝ) else 0) ≤
        epsilon * singularNormalization N := by
  obtain ⟨C, hcount⟩ := eventually_manuscriptWSeed_early_switch_unit_mass_le_power
  have hpower := eventually_powerLog_le_singularNormalization C
    (1 - 2 * a / 11) 0 (by norm_num [a]) epsilon heps
  filter_upwards [hcount, hpower] with N hcount hpower
  intro E
  exact (hcount E).trans (by simpa only [pow_zero, mul_one] using hpower)

/-- The same low unit mass remains negligible after multiplying by the
singular-series coefficient used for the positive product main term. -/
theorem eventually_manuscriptWSeed_early_switch_unit_normalized_le
    (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      (singularSeries N / Real.log N) *
        (∑ i ∈ Finset.Icc 9 19, ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          ∑ l ∈ manuscriptWSeedSwitchTuples N t q i,
            if 1 ∈ manuscriptWSeedSwitchCofactors N t q l then (1 : ℝ) else 0) ≤
        epsilon * singularNormalization N := by
  obtain ⟨C, hcount⟩ := eventually_manuscriptWSeed_early_switch_unit_mass_le_power
  let d := 2 * a / 11
  let A := |C| + 1
  have hd : 0 < d := by norm_num [d, a]
  have hA : 0 < A := by dsimp only [A]; positivity
  have hlog := ((isLittleO_log_rpow_atTop hd).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (div_pos heps hA)
  filter_upwards [hcount, hlog, eventually_ge_atTop (2 : ℕ)] with N hcount hlog hN
  intro E
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 := zero_lt_one.trans hNr
  have hlogN := Real.log_pos hNr
  have hnp : 0 < (N : ℝ) ^ d := Real.rpow_pos_of_pos hN0 _
  change ‖Real.log (N : ℝ)‖ ≤ epsilon / A * ‖(N : ℝ) ^ d‖ at hlog
  simp only [Real.norm_eq_abs, abs_of_pos hlogN, abs_of_pos hnp] at hlog
  have hpower : C * (N : ℝ) ^ (1 - d) * Real.log N ≤ epsilon * N := by
    calc
      _ ≤ A * (N : ℝ) ^ (1 - d) * Real.log N := by
        gcongr
        exact (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
      _ ≤ A * (N : ℝ) ^ (1 - d) * (epsilon / A * (N : ℝ) ^ d) := by gcongr
      _ = epsilon * ((N : ℝ) ^ (1 - d) * (N : ℝ) ^ d) := by field_simp [hA.ne']
      _ = epsilon * N := by rw [← Real.rpow_add hN0, sub_add_cancel, Real.rpow_one]
  have hbound := (hcount E).trans ((le_div_iff₀ hlogN).mpr hpower)
  refine (mul_le_mul_of_nonneg_left hbound (div_nonneg (singularSeries_pos N).le hlogN.le)).trans_eq ?_
  unfold singularNormalization
  ring

/-- The exact overall mass used by the compact upper coefficient splits
into its actual Buchstab bulk and the two retained high unit masses.
The low unit atoms are paid in the original singular budget. -/
theorem eventually_manuscriptWSeed_switched_mass_le_bulk_add_high_units
    (tau epsilon : ℝ) (htau : 0 < tau) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      (∑ i ∈ Finset.Icc 9 21, ∑ k ∈ Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1),
        p5z_labelledMass (Part3.labelledPrimeTuples k N) (manuscriptWSeedSwitchRankWeight N E i k)) ≤
      (∑ i ∈ Finset.Icc 9 21, ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ l ∈ manuscriptWSeedSwitchTuples N t q i,
          let X := (N : ℝ) / ((t.1 * t.2 * q * l.prod : ℕ) : ℝ)
          let z := (l.getD (l.length - 2) 0 : ℝ)
          if z ≤ X then (buchstab (Real.log X / Real.log z) + tau) * X / Real.log z else 0) +
      (∑ i ∈ Finset.Icc 20 21, ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ l ∈ manuscriptWSeedSwitchTuples N t q i,
          if 1 ∈ manuscriptWSeedSwitchCofactors N t q l then (1 : ℝ) else 0) +
      epsilon * singularNormalization N := by
  filter_upwards [eventually_manuscriptWSeed_switch_nonunit_mass_le tau htau,
    eventually_manuscriptWSeed_early_switch_unit_mass_le epsilon heps,
    eventually_ge_atTop (2 : ℕ)] with N hbulk hunit hN
  intro E
  have hN1 : 1 < N := by omega
  let I := Finset.Icc 9 21
  let R := Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1)
  let B (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) := manuscriptWSeedSwitchCofactors N t q l
  let U (i : ℕ) : ℝ := ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
    ∑ l ∈ manuscriptWSeedSwitchTuples N t q i, if 1 ∈ B t q l then 1 else 0
  let G (i : ℕ) : ℝ := ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
    ∑ l ∈ manuscriptWSeedSwitchTuples N t q i,
      let X := (N : ℝ) / ((t.1 * t.2 * q * l.prod : ℕ) : ℝ)
      let z := (l.getD (l.length - 2) 0 : ℝ)
      if z ≤ X then (buchstab (Real.log X / Real.log z) + tau) * X / Real.log z else 0
  have hI : I ⊆ secondFunctionalMotherPrefixIndices.toFinset := by decide
  have hfinite (i : ℕ) (hi : i ∈ I) :
      (∑ k ∈ R, p5z_labelledMass (Part3.labelledPrimeTuples k N) (manuscriptWSeedSwitchRankWeight N E i k)) ≤
        G i + U i := by
    have hEq := manuscriptWSeed_switch_product_sum hN1 (List.mem_toFinset.mp (hI hi))
      E (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hEq
    unfold p5z_labelledMass
    rw [hEq]
    unfold G U
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t ht
    apply Finset.sum_le_sum
    intro q hq
    apply Finset.sum_le_sum
    intro l hl
    have hpart : ((B t q l).card : ℝ) = (((B t q l).erase 1).card : ℝ) +
        (if 1 ∈ B t q l then 1 else 0) := by
      split_ifs with hu
      · exact_mod_cast (Finset.card_erase_add_one hu).symm
      · rw [Finset.erase_eq_of_notMem hu, add_zero]
    rw [hpart]
    exact add_le_add (hbulk E t ht q hq i hi l hl) le_rfl
  have hdisj : Disjoint (Finset.Icc 9 19 : Finset ℕ) (Finset.Icc 20 21) := by decide
  have hsplit : Finset.Icc 9 19 ∪ Finset.Icc 20 21 = I := by decide
  have hu : (∑ i ∈ I, U i) ≤ (∑ i ∈ Finset.Icc 20 21, U i) + epsilon * singularNormalization N := by
    rw [← hsplit, Finset.sum_union hdisj, add_comm (∑ i ∈ Finset.Icc 9 19, U i)]
    exact add_le_add le_rfl (hunit E)
  change _ ≤ (∑ i ∈ I, G i) + (∑ i ∈ Finset.Icc 20 21, U i) + _
  calc
    _ ≤ ∑ i ∈ I, (G i + U i) := Finset.sum_le_sum hfinite
    _ ≤ _ := by rw [Finset.sum_add_distrib, add_assoc]; exact add_le_add le_rfl hu

end

end ImbalancedChen.P5U6CausalLevelGeometry
