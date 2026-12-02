import ImbalancedChen.P2OriginalU5H248SuffixData
import ImbalancedChen.P5OriginalU5H248ActiveCells
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Lattice.Fold

/-! The ordinary two-sided Buchstab comparison on the archived data.
The combined contractive tail propagates the 23 archived upper plateau
anchors to the original selected U5 floor. -/

namespace ImbalancedChen.P2OriginalU5H248SuffixContraction

open Part5OriginalUpsilon5CausalDictionary
open Set MeasureTheory
open scoped BigOperators

set_option maxRecDepth 20000

noncomputable section

private theorem grid_mono : Monotone floorGrid := by
  intro a b hab
  have h : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact add_le_add (le_refl (1 : ℝ)) (div_le_div_of_nonneg_right h (by norm_num))

private theorem grid_pos (j : ℕ) : 0 < floorGrid j := by
  unfold floorGrid
  positivity

private theorem denominator_cast : (denominator : ℝ) = (2 ^ 80 : ℝ) := by norm_num [denominator]

private theorem denominator_pos : (0 : ℝ) < denominator := by rw [denominator_cast]; positivity

private abbrev weight (j : ℕ) : ℝ := ((read archivedLogNumerators j : ℤ) : ℝ) / (denominator : ℝ)

private def weightedSuffix (k : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico k 200, weight j * f j

private abbrev rightValue (f : ℝ → ℝ) (j : ℕ) := f (floorGrid (j + 1))

private abbrev archiveValue (v : Fin 200 → ℤ) (j : ℕ) := ((read v j : ℤ) : ℝ) / (denominator : ℝ)

private theorem weight_nonnegative (j : ℕ) (hj : j < 200) : 0 ≤ weight j := by
  have h : 0 ≤ read archivedLogNumerators j := by
    simpa only [read, dif_pos hj] using (archived_log_check ⟨j, hj⟩).1
  exact div_nonneg (by exact_mod_cast h) denominator_pos.le

/-- The actual archived Q80 weights are lower bounds for the original
cell logarithms, by a single six-term rational certificate. -/
theorem archived_log_weight_lower (j : Fin 200) :
    floorValue archivedLogNumerators j ≤ Real.log (floorGrid (j.val + 1) / floorGrid j.val) := by
  let x : ℝ := 1 / (101 + 2 * (j.val : ℝ))
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := by
    apply (div_lt_one (by positivity : (0 : ℝ) < 101 + 2 * (j.val : ℝ))).mpr
    have hn := (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val)
    linarith
  have hlog := Real.sum_range_le_log_div hx0 hx1 6
  have heq : (1 + x) / (1 - x) = floorGrid (j.val + 1) / floorGrid j.val := by
    apply (div_eq_div_iff (sub_ne_zero.mpr hx1.ne') (grid_pos _).ne').mpr
    have hden : (101 + 2 * (j.val : ℝ)) ≠ 0 := by positivity
    norm_num [floorGrid, Nat.cast_add, x]
    field_simp [hden]
    ring
  rw [heq] at hlog
  have hd : (logDenominator j.val : ℝ) = 101 + 2 * (j.val : ℝ) := by
    simp [logDenominator]
  have hdpos : 0 < (logDenominator j.val : ℝ) := by rw [hd]; positivity
  have hb : 0 < 3465 * (logDenominator j.val : ℝ) ^ 11 := by positivity
  have hcross : (archivedLogNumerators j : ℝ) * (3465 * (logDenominator j.val : ℝ) ^ 11) ≤
      (denominator : ℝ) * (logPolynomial (logDenominator j.val) : ℝ) := by
    exact_mod_cast (archived_log_check j).2
  have hrat := (div_le_div_iff₀ denominator_pos hb).mpr (hcross.trans_eq (mul_comm _ _))
  have hcast : (logPolynomial (logDenominator j.val) : ℝ) /
      (3465 * (logDenominator j.val : ℝ) ^ 11) =
      2 * ∑ n ∈ Finset.range 6, x ^ (2 * n + 1) / (2 * (n : ℝ) + 1) := by
    rw [logPolynomial]
    push_cast
    rw [hd]
    norm_num [x, Finset.sum_range_succ]
    have hxden : (101 + 2 * (j.val : ℝ)) ≠ 0 := by positivity
    field_simp [hxden]
    ring
  rw [hcast] at hrat
  rw [floorValue, ← denominator_cast]
  linarith only [hlog, hrat]

private theorem decoded_round_le (v w : ℤ) :
    ((v * w / denominator : ℤ) : ℝ) / (denominator : ℝ) ≤
      ((w : ℝ) / (denominator : ℝ)) * ((v : ℝ) / (denominator : ℝ)) := by
  have hq : denominator ≠ 0 := by norm_num [denominator]
  have hc : ((v * w / denominator : ℤ) : ℝ) * (denominator : ℝ) ≤ (v : ℝ) * (w : ℝ) := by
    exact_mod_cast Int.ediv_mul_le (v * w) hq
  apply (div_le_iff₀ denominator_pos).2
  convert (le_div_iff₀ denominator_pos).2 hc using 1
  field_simp [denominator_pos.ne']

private theorem decoded_suffix_le (v : Fin 200 → ℤ) (k : ℕ) :
    (roundedSuffix v k : ℝ) / (denominator : ℝ) ≤ weightedSuffix k (archiveValue v) := by
  unfold roundedSuffix weightedSuffix
  rw [Int.cast_sum, Finset.sum_div]
  exact Finset.sum_le_sum (fun _ _ => decoded_round_le _ _)

private theorem lower_postfixed (i : Fin 200) (hi : 50 ≤ i.val) :
    floorValue adoptedH248Numerators i ≤ weightedSuffix (i.val - 49) (archiveValue archivedUpperNumerators) := by
  have hc : (adoptedH248Numerators i : ℝ) ≤ (roundedSuffix archivedUpperNumerators (i.val - 49) : ℝ) := by
    exact_mod_cast archived_lower_suffix i hi
  rw [floorValue, ← denominator_cast]
  exact (div_le_div_of_nonneg_right hc denominator_pos.le).trans (decoded_suffix_le _ _)

private theorem upper_postfixed (i : Fin 200) (hi : 95 ≤ i.val) :
    floorValue archivedUpperNumerators i ≤
      weightedSuffix (max 50 (i.val - 49)) (archiveValue adoptedH248Numerators) := by
  have hc : (archivedUpperNumerators i : ℝ) ≤
      (roundedSuffix adoptedH248Numerators (max 50 (i.val - 49)) : ℝ) := by
    exact_mod_cast archived_upper_clamped_suffix i hi
  rw [floorValue, ← denominator_cast]
  exact (div_le_div_of_nonneg_right hc denominator_pos.le).trans (decoded_suffix_le _ _)

private theorem mass_50 : (∑ j ∈ Finset.Ico 50 200, weight j) ≤ 1 := by
  change (∑ j ∈ Finset.Ico 50 200, ((read archivedLogNumerators j : ℤ) : ℝ) / (denominator : ℝ)) ≤ _
  rw [← Finset.sum_div, ← Int.cast_sum, div_le_iff₀ denominator_pos, one_mul]
  exact_mod_cast archived_widened_mass_check.1

private theorem mass_95 : (∑ j ∈ Finset.Ico 95 200, weight j) ≤ 2 / 3 := by
  change (∑ j ∈ Finset.Ico 95 200, ((read archivedLogNumerators j : ℤ) : ℝ) / (denominator : ℝ)) ≤ _
  rw [← Finset.sum_div, ← Int.cast_sum, div_le_iff₀ denominator_pos]
  have h : (3 : ℝ) * (↑(∑ j ∈ Finset.Ico 95 200, read archivedLogNumerators j) : ℝ) ≤
      2 * (denominator : ℝ) := by exact_mod_cast archived_widened_mass_check.2
  linarith only [h]

private theorem archiveValue_eq (v : Fin 200 → ℤ) (i : Fin 200) :
    archiveValue v i.val = floorValue v i := by
  simp [archiveValue, read, i.isLt, denominator_cast, floorValue]

private theorem contract_endpoints (H h : ℝ → ℝ)
    (hlower : ∀ i : Fin 200, 50 ≤ i.val → weightedSuffix (i.val - 49) (rightValue H) ≤ rightValue h i.val)
    (hupper : ∀ i : Fin 200, 95 ≤ i.val →
      weightedSuffix (max 50 (i.val - 49)) (rightValue h) ≤ rightValue H i.val)
    (hanchor : ∀ i : Fin 200, i.val < 95 → floorValue archivedUpperNumerators i ≤ rightValue H i.val) :
    (∀ i : Fin 200, floorValue archivedUpperNumerators i ≤ rightValue H i.val) ∧
      (∀ i : Fin 200, 50 ≤ i.val → floorValue adoptedH248Numerators i ≤ rightValue h i.val) := by
  classical
  let gap (i : Fin 200) := floorValue archivedUpperNumerators i - rightValue H i.val
  let D := max 0 (Finset.univ.sup' Finset.univ_nonempty gap)
  have hD : 0 ≤ D := le_max_left _ _
  have hgap (i : Fin 200) : gap i ≤ D :=
    (Finset.le_sup' gap (Finset.mem_univ i)).trans (le_max_right _ _)
  have hrow (j : ℕ) (hj : j < 200) : archiveValue archivedUpperNumerators j ≤
      rightValue H j + if 95 ≤ j then D else 0 := by
    have hv := archiveValue_eq archivedUpperNumerators ⟨j, hj⟩
    change archiveValue archivedUpperNumerators j = _ at hv
    rw [hv]
    by_cases hj' : 95 ≤ j
    · rw [if_pos hj']
      exact sub_le_iff_le_add'.mp (hgap ⟨j, hj⟩)
    · rw [if_neg hj', add_zero]
      exact hanchor ⟨j, hj⟩ (Nat.lt_of_not_ge hj')
  have hlow (i : Fin 200) (hi : 50 ≤ i.val) :
      floorValue adoptedH248Numerators i ≤ rightValue h i.val + (2 / 3) * D := by
    let S := Finset.Ico (i.val - 49) 200
    let T := S.filter (fun j => 95 ≤ j)
    have hmass : (∑ j ∈ T, weight j) ≤ 2 / 3 := by
      apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (s := T) (t := Finset.Ico 95 200) ?_ ?_) mass_95
      · intro j hj
        obtain ⟨hS, h95⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_Ico.mpr ⟨h95, (Finset.mem_Ico.mp hS).2⟩
      · intro j hj _
        exact weight_nonnegative j (Finset.mem_Ico.mp hj).2
    calc
      _ ≤ weightedSuffix (i.val - 49) (archiveValue archivedUpperNumerators) := lower_postfixed i hi
      _ ≤ weightedSuffix (i.val - 49) (rightValue H) + (∑ j ∈ T, weight j) * D := by
        change (∑ j ∈ S, weight j * archiveValue archivedUpperNumerators j) ≤
          (∑ j ∈ S, weight j * rightValue H j) + (∑ j ∈ T, weight j) * D
        dsimp only [T]
        rw [Finset.sum_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j hj
        have hj' := (Finset.mem_Ico.mp hj).2
        have hc := mul_le_mul_of_nonneg_left (hrow j hj') (weight_nonnegative j hj')
        by_cases h95 : 95 ≤ j <;> simpa [h95, mul_add] using hc
      _ ≤ _ := add_le_add (hlower i hi) (mul_le_mul_of_nonneg_right hmass hD)
  have hhigh (i : Fin 200) (hi : 95 ≤ i.val) : gap i ≤ (2 / 3) * D := by
    let S := Finset.Ico (max 50 (i.val - 49)) 200
    have hmass : (∑ j ∈ S, weight j) ≤ 1 := by
      apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (s := S) (t := Finset.Ico 50 200) ?_ ?_) mass_50
      · intro j hj
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
        exact Finset.mem_Ico.mpr ⟨(le_max_left _ _).trans hlo, hhi⟩
      · intro j hj _
        exact weight_nonnegative j (Finset.mem_Ico.mp hj).2
    apply sub_le_iff_le_add'.mpr
    calc
      _ ≤ weightedSuffix (max 50 (i.val - 49)) (archiveValue adoptedH248Numerators) := upper_postfixed i hi
      _ ≤ weightedSuffix (max 50 (i.val - 49)) (rightValue h) + (∑ j ∈ S, weight j) * ((2 / 3) * D) := by
        change (∑ j ∈ S, weight j * archiveValue adoptedH248Numerators j) ≤
          (∑ j ∈ S, weight j * rightValue h j) + (∑ j ∈ S, weight j) * ((2 / 3) * D)
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hlo, hj'⟩ := Finset.mem_Ico.mp hj
        have hv : archiveValue adoptedH248Numerators j ≤ rightValue h j + (2 / 3) * D := by
          have heq := archiveValue_eq adoptedH248Numerators ⟨j, hj'⟩
          change archiveValue adoptedH248Numerators j = _ at heq
          rw [heq]
          exact hlow ⟨j, hj'⟩ ((le_max_left _ _).trans hlo)
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hv (weight_nonnegative j hj')
      _ ≤ _ := add_le_add (hupper i hi) (by
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right hmass (mul_nonneg (by norm_num) hD)))
  have hbound : (0 : ℝ) ≤ (2 / 3) * D := mul_nonneg (by norm_num) hD
  have hcontract : D ≤ (2 / 3) * D := by
    refine max_le hbound ((Finset.sup'_le_iff Finset.univ_nonempty gap).mpr fun i _ => ?_)
    by_cases hi : 95 ≤ i.val
    · exact hhigh i hi
    · exact (sub_nonpos.mpr (hanchor i (Nat.lt_of_not_ge hi))).trans hbound
  have hD0 : D = 0 := by linarith only [hD, hcontract]
  constructor
  · intro i
    exact sub_nonpos.mp (hD0 ▸ hgap i)
  · intro i hi
    simpa only [hD0, mul_zero, add_zero] using hlow i hi

private theorem weightedSuffix_le_integral (f : ℝ → ℝ) {a k : ℕ}
    (hak : a ≤ k) (hk : k ≤ 200)
    (hanti : AntitoneOn f (Icc (floorGrid a) 5))
    (hnonneg : ∀ s ∈ Icc (floorGrid a) 5, 0 ≤ f s)
    (hint : IntervalIntegrable (fun u => f u / u) volume (floorGrid a) 5) :
    weightedSuffix k (rightValue f) ≤ ∫ u in floorGrid k..5, f u / u := by
  have h5 : floorGrid 200 = 5 := by norm_num [floorGrid]
  have hcell (j : ℕ) (hj : j ∈ Finset.Ico k 200) :
      Icc (floorGrid j) (floorGrid (j + 1)) ⊆ Icc (floorGrid a) 5 := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
    exact Icc_subset_Icc (grid_mono (hak.trans hlo))
      ((grid_mono hhi).trans_eq h5)
  have hi (j : ℕ) (hj : j ∈ Finset.Ico k 200) :
      IntervalIntegrable (fun u => f u / u) volume (floorGrid j) (floorGrid (j + 1)) := by
    apply hint.mono_set
    rw [uIcc_of_le (grid_mono (Nat.le_succ j)), uIcc_of_le ((grid_mono (hak.trans hk)).trans_eq h5)]
    exact hcell j hj
  have hpartition := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (f := fun u => f u / u) (μ := volume) (a := floorGrid) hk
    (fun j hj => hi j (Finset.mem_Ico.mpr (Set.mem_Ico.mp hj)))
  rw [← h5, ← hpartition]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := (Finset.mem_Ico.mp hj).2
  have horder := grid_mono (Nat.le_succ j)
  have hright := hcell j hj (right_mem_Icc.mpr horder)
  have hw : weight j ≤ Real.log (floorGrid (j + 1) / floorGrid j) := by
    simpa only [← archiveValue_eq archivedLogNumerators ⟨j, hj'⟩] using
      archived_log_weight_lower ⟨j, hj'⟩
  have hinv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume (floorGrid j) (floorGrid (j + 1)) := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    rw [uIcc_of_le horder]
    exact fun u hu => ((grid_pos j).trans_le hu.1).ne'
  have hconst : IntervalIntegrable (fun u => rightValue f j * u⁻¹) volume
      (floorGrid j) (floorGrid (j + 1)) := hinv.const_mul _
  calc
    _ ≤ Real.log (floorGrid (j + 1) / floorGrid j) * rightValue f j :=
      mul_le_mul_of_nonneg_right hw (hnonneg _ hright)
    _ = ∫ u in floorGrid j..floorGrid (j + 1), rightValue f j * u⁻¹ := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (grid_pos _) (grid_pos _), mul_comm]
    _ ≤ _ := intervalIntegral.integral_mono_on horder hconst (hi j hj) (fun u hu => by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hanti (hcell j hj hu) hright hu.2)
        (inv_nonneg.mpr ((grid_pos j).trans_le hu.1).le))

private theorem grid_shift {i : ℕ} (hi : 50 ≤ i) :
    floorGrid (i - 49) = floorGrid (i + 1) - 1 := by
  unfold floorGrid
  rw [Nat.cast_sub (by omega : 49 ≤ i), Nat.cast_add]
  push_cast
  ring

/-- The two ordinary Buchstab inequalities propagate the 22 selected upper
anchors through the ordinary plateau ending at three and both tails. -/
theorem archived_endpoints_from_reduced_anchors (H h : ℝ → ℝ)
    (hH : AntitoneOn H (Icc (1 : ℝ) 5)) (hh : AntitoneOn h (Icc (2 : ℝ) 5))
    (hH0 : ∀ s ∈ Icc (1 : ℝ) 5, 0 ≤ H s) (hh0 : ∀ s ∈ Icc (2 : ℝ) 5, 0 ≤ h s)
    (hHint : IntervalIntegrable (fun u => H u / u) volume 1 5)
    (hhint : IntervalIntegrable (fun u => h u / u) volume 2 5)
    (hLower : ∀ s ∈ Icc (2 : ℝ) 5, (∫ u in (s - 1)..5, H u / u) ≤ h s)
    (hUpper : ∀ s ∈ Icc (3 : ℝ) 5, (∫ u in (s - 1)..5, h u / u) ≤ H s)
    (hanchor : ∀ i ∈ reducedAnchorCells, floorValue archivedUpperNumerators i ≤ H (floorGrid (i.val + 1))) :
    (∀ i : Fin 200, floorValue archivedUpperNumerators i ≤ H (floorGrid (i.val + 1))) ∧
      ∀ i : Fin 200, 50 ≤ i.val → floorValue adoptedH248Numerators i ≤ h (floorGrid (i.val + 1)) := by
  have h1 : floorGrid 0 = 1 := by norm_num [floorGrid]
  have h2 : floorGrid 50 = 2 := by norm_num [floorGrid]
  have h5 : floorGrid 200 = 5 := by norm_num [floorGrid]
  have hright (i : Fin 200) : floorGrid (i.val + 1) ≤ 5 :=
    (grid_mono (Nat.succ_le_of_lt i.isLt)).trans_eq h5
  have ha (i : Fin 200) : floorGrid (i.val + 1) ∈ Icc (1 : ℝ) 5 :=
    ⟨h1.symm.trans_le (grid_mono (Nat.zero_le _)), hright i⟩
  apply contract_endpoints H h
  · intro i hi
    have hs : 2 ≤ floorGrid (i.val + 1) := h2.symm.trans_le (grid_mono (by omega))
    have ht := weightedSuffix_le_integral H (a := 0) (k := i.val - 49) (Nat.zero_le _) (by omega)
      (h1.symm ▸ hH) (h1.symm ▸ hH0) (h1.symm ▸ hHint)
    rw [grid_shift hi] at ht
    exact ht.trans (hLower _ ⟨hs, hright i⟩)
  · intro i hi
    let s := floorGrid (i.val + 1)
    let r := max 3 s
    have hr : r ∈ Icc (3 : ℝ) 5 := ⟨le_max_left _ _, max_le (by norm_num) (hright i)⟩
    have hr' : r ∈ Icc (1 : ℝ) 5 := ⟨(by norm_num : (1 : ℝ) ≤ 3).trans hr.1, hr.2⟩
    have hshift : floorGrid (max 50 (i.val - 49)) = r - 1 := by
      rw [grid_mono.map_max, h2, grid_shift (by omega : 50 ≤ i.val)]
      dsimp only [r, s]
      rw [← max_sub_sub_right]
      norm_num
    have ht := weightedSuffix_le_integral h (a := 50) (k := max 50 (i.val - 49))
      (le_max_left _ _) (max_le (by norm_num) (by omega))
      (h2.symm ▸ hh) (h2.symm ▸ hh0) (h2.symm ▸ hhint)
    rw [hshift] at ht
    exact ht.trans ((hUpper r hr).trans (hH (ha i) hr' (le_max_right _ _)))
  · intro i hi
    obtain ⟨j, hj, hij, hval⟩ := lowCell_reduced_anchor i hi
    unfold floorValue
    rw [hval]
    exact (hanchor j hj).trans (hH (ha i) (ha j) (grid_mono (Nat.succ_le_succ hij)))

/-- The same 22-anchor contraction licenses the adopted scalar floor on
the full argument interval, including the sixth pair's cutoff knot. -/
theorem adopted_floor_le_from_reduced_anchors_on_Icc (H h : ℝ → ℝ)
    (hH : AntitoneOn H (Icc (1 : ℝ) 5)) (hh : AntitoneOn h (Icc (2 : ℝ) 5))
    (hH0 : ∀ s ∈ Icc (1 : ℝ) 5, 0 ≤ H s) (hh0 : ∀ s ∈ Icc (2 : ℝ) 5, 0 ≤ h s)
    (hHint : IntervalIntegrable (fun u => H u / u) volume 1 5)
    (hhint : IntervalIntegrable (fun u => h u / u) volume 2 5)
    (hLower : ∀ s ∈ Icc (2 : ℝ) 5, (∫ u in (s - 1)..5, H u / u) ≤ h s)
    (hUpper : ∀ s ∈ Icc (3 : ℝ) 5, (∫ u in (s - 1)..5, h u / u) ≤ H s)
    (hanchor : ∀ i ∈ reducedAnchorCells,
      floorValue archivedUpperNumerators i ≤ H (floorGrid (i.val + 1)))
    {s : ℝ} (hs : s ∈ Icc (2 : ℝ) 5) :
    adoptedH248Floor s ≤ h s :=
  P5OriginalU5H248ActiveCells.adopted_floor_le_on_Icc_of_right_endpoints hh
    (archived_endpoints_from_reduced_anchors H h hH hh hH0 hh0 hHint hhint hLower hUpper hanchor).2 hs

/-- The original 23-anchor interface follows from the comparison with the
smaller anchor set. -/
theorem archived_endpoints_from_anchors (H h : ℝ → ℝ)
    (hH : AntitoneOn H (Icc (1 : ℝ) 5)) (hh : AntitoneOn h (Icc (2 : ℝ) 5))
    (hH0 : ∀ s ∈ Icc (1 : ℝ) 5, 0 ≤ H s) (hh0 : ∀ s ∈ Icc (2 : ℝ) 5, 0 ≤ h s)
    (hHint : IntervalIntegrable (fun u => H u / u) volume 1 5)
    (hhint : IntervalIntegrable (fun u => h u / u) volume 2 5)
    (hLower : ∀ s ∈ Icc (2 : ℝ) 5, (∫ u in (s - 1)..5, H u / u) ≤ h s)
    (hUpper : ∀ s ∈ Icc (3 : ℝ) 5, (∫ u in (s - 1)..5, h u / u) ≤ H s)
    (hanchor : ∀ i ∈ anchorCells, floorValue archivedUpperNumerators i ≤ H (floorGrid (i.val + 1))) :
    (∀ i : Fin 200, floorValue archivedUpperNumerators i ≤ H (floorGrid (i.val + 1))) ∧
      ∀ i : Fin 200, 50 ≤ i.val → floorValue adoptedH248Numerators i ≤ h (floorGrid (i.val + 1)) :=
  archived_endpoints_from_reduced_anchors H h hH hh hH0 hh0 hHint hhint hLower hUpper
    (fun i hi => hanchor i (Finset.mem_erase.mp hi).2)

/-- Pointwise H248 licence on the actual U5 geometry from the same 23
anchor inequalities. The original knot minimum is part of the conclusion. -/
theorem adopted_floor_le_from_anchors (H h : ℝ → ℝ)
    (hH : AntitoneOn H (Icc (1 : ℝ) 5)) (hh : AntitoneOn h (Icc (2 : ℝ) 5))
    (hH0 : ∀ s ∈ Icc (1 : ℝ) 5, 0 ≤ H s) (hh0 : ∀ s ∈ Icc (2 : ℝ) 5, 0 ≤ h s)
    (hHint : IntervalIntegrable (fun u => H u / u) volume 1 5)
    (hhint : IntervalIntegrable (fun u => h u / u) volume 2 5)
    (hLower : ∀ s ∈ Icc (2 : ℝ) 5, (∫ u in (s - 1)..5, H u / u) ≤ h s)
    (hUpper : ∀ s ∈ Icc (3 : ℝ) 5, (∫ u in (s - 1)..5, h u / u) ≤ H s)
    (hanchor : ∀ i ∈ anchorCells, floorValue archivedUpperNumerators i ≤ H (floorGrid (i.val + 1)))
    {x : Fin 2 → ℝ} (hx : x ∈ triangle) : adoptedH248Floor (argument x) ≤ h (argument x) :=
  P5OriginalU5H248ActiveCells.adopted_floor_le_of_active_right_endpoints hh
    (fun i hi => (archived_endpoints_from_anchors H h hH hh hH0 hh0 hHint hhint hLower hUpper hanchor).2
      i (by omega)) hx

end

end ImbalancedChen.P2OriginalU5H248SuffixContraction
