import ImbalancedChen.P3BActualCompactWordCoefficient
import ImbalancedChen.P4AModulusSlotFourierCut
import Mathlib.Data.List.ChainOfFn

/-! Exact separated modes for the high-rank compact word in F043.
The strict order tests keep the original ordered slot labels even when
two slots belong to the same prime interval. -/
namespace ImbalancedChen.P5Z.ActualCompactWordFourier

noncomputable section
open Classical Finset ActualCompactWordCoefficient
open P4AModulusSlotFourierCut P4AExactModulusLogCut
open scoped BigOperators

abbrev WordCut (k : ℕ) := Option (Fin k ⊕ Fin k)

abbrev Mode {k : ℕ} (S : WordCut k → ℕ) (N : ℕ) :=
  ∀ r, ZMod (period k (N^(S r)))

private def slope {k : ℕ} : WordCut k → Fin k → ℚ
  | none, _ => 1
  | some (.inl i), l =>
    if i.val % 2 = 0 then (if l < i then 1 else if l = i then 3 else 0) else 0
  | some (.inr i), l =>
    if i.val + 1 < k then (if l.val = i.val + 1 then 1 else if l = i then -1 else 0) else 0

private def threshold {k : ℕ} (b : ℝ) : WordCut k → ℝ
  | none => b
  | some (.inl i) => if i.val % 2 = 0 then b else 1
  | some (.inr i) => if i.val + 1 < k then 0 else 1

private theorem all_cuts_iff {k N m : ℕ} {e : ℝ} {j : ActualExtendedThirdDyadicLabel m}
    (hN : 1 < N) (p : Fin k → ℕ) (hp : ∀ i, 0 < p i) :
    (∀ r : WordCut k, affineSum (slope r) N p <
      threshold (actualExtendedThirdPhysicalLevel e m j) r) ↔
      (List.ofFn p).Pairwise (· > ·) ∧ wordFitsCell e m N j (List.ofFn p) := by
  let L := Real.log (N : ℝ)
  let f (i : Fin k) : ℝ := Real.log (p i : ℝ)
  let b := actualExtendedThirdPhysicalLevel e m j
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  have hfull :
      affineSum (slope (none : WordCut k)) N p < threshold b (none : WordCut k) ↔
        (∑ i, f i) < b * L := by
    simp only [affineSum, slope, threshold, Rat.cast_one, one_mul, ← Finset.sum_div]
    exact div_lt_iff₀ hL
  have hcube (i : Fin k) (hi : i.val % 2 = 0) :
      affineSum (slope (some (.inl i))) N p < threshold b (some (.inl i)) ↔
        (∑ l with l < i, f l) + 3 * f i < b * L := by
    simp only [affineSum, slope, threshold, hi, if_true]
    have hs (l : Fin k) :
        ((↑(if l < i then 1 else if l = i then 3 else 0 : ℚ) : ℝ) * (f l / L)) =
          (if l < i then f l / L else 0) + (if l = i then 3 * f l / L else 0) := by
      by_cases hlt : l < i
      · have hne := ne_of_lt hlt
        norm_num [hlt, hne]
      · by_cases heq : l = i <;> simp [hlt, heq, mul_div_assoc]
    change (∑ l, (_ : ℝ) * (f l / L)) < b ↔ _
    simp_rw [hs]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ i), ← Finset.sum_div, ← add_div, div_lt_iff₀ hL]
  have horder (i : Fin k) (hi : i.val + 1 < k) :
      affineSum (slope (some (.inr i))) N p < threshold b (some (.inr i)) ↔
        p ⟨i.val + 1, hi⟩ < p i := by
    simp only [affineSum, slope, threshold, hi, if_true]
    let j' : Fin k := ⟨i.val + 1, hi⟩
    have hs (l : Fin k) :
        ((↑(if l.val = i.val + 1 then 1 else if l = i then -1 else 0 : ℚ) : ℝ) *
          (f l / L)) =
          (if l = j' then f l / L else 0) - (if l = i then f l / L else 0) := by
      have hj : (l.val = i.val + 1) ↔ l = j' :=
        ⟨fun h => Fin.ext (show l.val = j'.val from h), fun h => congrArg Fin.val h⟩
      simp only [hj]
      by_cases hl : l = j'
      · have hne : l ≠ i := by
          intro h; have := congrArg Fin.val (hl.symm.trans h); simp [j'] at this
        simp only [if_pos hl, if_neg hne, Rat.cast_one, one_mul, sub_zero]
      · by_cases heq : l = i
        · simp only [if_neg hl, if_pos heq, Rat.cast_neg, Rat.cast_one, neg_one_mul, zero_sub]
        · simp only [if_neg hl, if_neg heq, Rat.cast_zero, zero_mul, sub_zero]
    change (∑ l, (_ : ℝ) * (f l / L)) < 0 ↔ _
    simp_rw [hs]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (Finset.mem_univ i), if_pos (Finset.mem_univ j'), sub_lt_zero,
      div_lt_div_iff_of_pos_right hL]
    change Real.log (p j' : ℝ) < Real.log (p i : ℝ) ↔ _
    rw [Real.log_lt_log_iff (by exact_mod_cast hp j') (by exact_mod_cast hp i)]
    exact_mod_cast (Iff.rfl : p j' < p i ↔ p j' < p i)
  have hfit := wordFitsCell_iff_log (e := e) (m := m) (j := j) hN
    (ps := List.ofFn p) (by simpa only [List.mem_ofFn] using fun _ ⟨i, hi⟩ => hi ▸ hp i)
  rw [hfit]
  simp only [List.map_ofFn, List.sum_ofFn, List.length_ofFn, List.getElem_ofFn]
  have hpref (i : Fin k) :
      (((List.ofFn p).take i.val).map (fun x : ℕ => Real.log (x : ℝ))).sum =
        ∑ l with l < i, f l := by
    rw [List.map_take, List.map_ofFn, List.sum_take_ofFn]
    rfl
  have hpw : (List.ofFn p).Pairwise (· > ·) ↔
      ∀ (i : Fin k) (hi : i.val + 1 < k), p ⟨i.val + 1, hi⟩ < p i := by
    rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
    simp only [List.length_ofFn, List.getElem_ofFn]
    exact ⟨fun h i hi => h i hi, fun h i hi => h ⟨i, by omega⟩ hi⟩
  rw [hpw]
  constructor
  · intro hall
    refine ⟨fun i hi => (horder i hi).mp (hall _), (hfull.mp (hall none)), ?_⟩
    intro i hi hpar
    rw [hpref ⟨i, hi⟩]
    exact (hcube ⟨i, hi⟩ hpar).mp (hall _)
  · rintro ⟨ho, ha, hc⟩ r
    cases r with
    | none => exact hfull.mpr ha
    | some r =>
      cases r with
      | inl i =>
        by_cases hi : i.val % 2 = 0
        · apply (hcube i hi).mpr
          rw [← hpref i]
          exact hc i i.isLt hi
        · norm_num [affineSum, slope, threshold, hi]
      | inr i =>
        by_cases hi : i.val + 1 < k
        · exact (horder i hi).mpr (ho i hi)
        · norm_num [affineSum, slope, threshold, hi]

private theorem separated_cuts (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ S : WordCut k → ℕ, ∀ (N : ℕ), 1 < N →
      ∀ (T : Finset (Fin k → ℕ)), (∀ p ∈ T, ∀ i, 1 ≤ p i ∧ p i ≤ N) →
      ∀ b : ℝ, ∃ c : Mode S N → ℂ, ∃ g : Mode S N → Fin k → ℕ → ℂ,
      (∑ r, ‖c r‖) ≤ (C * (1 + Real.log N))^(2*k+1) ∧
      (∀ r i x, ‖g r i x‖ = 1) ∧ ∀ p ∈ T,
      (if ∀ r : WordCut k, affineSum (slope r) N p < threshold b r then (1:ℂ) else 0) =
        ∑ r, c r * ∏ i, g r i (p i) := by
  choose S hS using fun r : WordCut k => rational_row (slope r)
  let C₀ := 2 + Real.log ((k : ℝ) + 5)
  let C : ℝ := C₀ + 3 * (∑ r, S r : ℕ)
  have hC₀ : 1 ≤ C₀ := by
    dsimp [C₀]
    linarith [Real.log_nonneg (show (1:ℝ) ≤ (k:ℝ) + 5 by linarith [Nat.cast_nonneg (α := ℝ) k])]
  have hC : 1 ≤ C := hC₀.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨C, hC, S, ?_⟩
  intro N hN T hT b
  choose c hc g hg he using fun r => hS r N hN T hT (threshold b r) false
  refine ⟨fun r => ∏ t, c t (r t), fun r i x => ∏ t, g t (r t) i x, ?_, ?_, ?_⟩
  · simp_rw [norm_prod]
    rw [← Fintype.prod_sum (fun (t : WordCut k) r => ‖c t r‖)]
    have hl : 0 ≤ Real.log (N : ℝ) := (Real.log_pos (by exact_mod_cast hN)).le
    have hB (r : WordCut k) : (∑ j, ‖c r j‖) ≤ C * (1 + Real.log N) := by
      have hsum : (S r : ℝ) ≤ (∑ t, S t : ℕ) := by
        exact_mod_cast Finset.single_le_sum (f := S) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      have hterm := mul_le_mul_of_nonneg_right hsum hl
      have h₀ := mul_nonneg (show 0 ≤ C₀ from hC₀.trans' (by norm_num)) hl
      have h₁ : 0 ≤ (∑ t, S t : ℕ) := Nat.zero_le _
      refine (hc r).trans ?_
      push_cast
      dsimp only [C]
      nlinarith [show 0 ≤ ((∑ t, S t : ℕ) : ℝ) by exact_mod_cast h₁]
    calc
      _ ≤ ∏ _ : WordCut k, C * (1 + Real.log N) :=
        Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
          (fun r _ => hB r)
      _ = _ := by simp [WordCut, two_mul]
  · intro r i x
    simp [norm_prod, hg]
  · intro p hp
    have hmask :
        (if ∀ r : WordCut k, affineSum (slope r) N p < threshold b r then (1:ℂ) else 0) =
          ∏ r : WordCut k, if affineSum (slope r) N p < threshold b r then (1:ℂ) else 0 := by
      split_ifs with ha
      · simp [ha]
      · push Not at ha
        obtain ⟨r, hr⟩ := ha
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr.not_gt)
    rw [hmask]
    simp only [lowerCut, Bool.false_eq_true, if_false] at he
    simp_rw [he _ p hp]
    rw [Fintype.prod_sum (fun (t : WordCut k) r => c t r * ∏ i, g t r i (p i))]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.prod_mul_distrib, Finset.prod_comm]

/-- The exact compact cube and strict order indicator on an entire slot box.
The coefficient norm bound is uniform over the box and cell thresholds. -/
private theorem compact_word_box_modes (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ S : WordCut k → ℕ, ∀ {e : ℝ} {m N : ℕ},
      1 < N → ∀ (j : ActualExtendedThirdDyadicLabel m) (B : Fin k → Finset ℕ),
      (∀ i, ∀ p ∈ B i, 1 ≤ p ∧ p ≤ N) →
      ∃ c : Mode S N → ℂ, ∃ g : Mode S N → Fin k → ℕ → ℂ,
        (∑ r, ‖c r‖) ≤ (C * (1 + Real.log N))^(2*k+1) ∧
        (∀ r i x, ‖g r i x‖ = 1) ∧ ∀ p ∈ Fintype.piFinset B,
          (if (List.ofFn p).Pairwise (· > ·) ∧ wordFitsCell e m N j (List.ofFn p)
            then (1:ℂ) else 0) = ∑ r, c r * ∏ i, g r i (p i) := by
  obtain ⟨C, hC, S, hsep⟩ := separated_cuts k
  refine ⟨C, hC, S, ?_⟩
  intro e m N hN j B hB
  have hp (p : Fin k → ℕ) (h : p ∈ Fintype.piFinset B) (i : Fin k) :=
    hB i (p i) (Fintype.mem_piFinset.mp h i)
  obtain ⟨c, g, hnorm, hunit, heq⟩ := hsep N hN (Fintype.piFinset B) hp
    (actualExtendedThirdPhysicalLevel e m j)
  refine ⟨c, g, hnorm, hunit, ?_⟩
  intro p h
  simpa only [all_cuts_iff (e := e) (j := j) hN p (fun i => (hp p h i).1)] using heq p h

/- On an occupied box, the ownership conditions on the first three
slots use their original half-open endpoints. Strict order provides the
closed order inequalities of the owned cell. -/
private theorem owns_of_box {k m N : ℕ} (hk : 3 ≤ k) (hN : 1 < N)
    {j : ActualExtendedThirdDyadicLabel m} {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i)
    (hbox : ∀ i : Fin 3,
      Real.log (p (Fin.castLE hk i) : ℝ) / Real.log N ∈
        Set.Ico (actualExtendedThirdDyadicLo m j i) (actualExtendedThirdDyadicHi m j i))
    (hord : (List.ofFn p).Pairwise (· > ·)) :
    primeHistoryLogCoordinates N 3 (rosserAncestor 3 (List.ofFn p).reverse) ∈
      actualExtendedThirdOwnedCell m j := by
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  let t (i : Fin 3) := Real.log (p (Fin.castLE hk i) : ℝ) / Real.log N
  have ht : primeHistoryLogCoordinates N 3 (rosserAncestor 3 (List.ofFn p).reverse) = t := by
    ext i
    have hi : i.val < ((List.ofFn p).take 3).length := by
      simp only [List.length_take, List.length_ofFn, min_eq_left hk]
      exact i.isLt
    have hx : (rosserAncestor 3 (List.ofFn p).reverse).reverse = (List.ofFn p).take 3 := by
      unfold rosserAncestor
      rw [List.reverse_drop, List.reverse_reverse, List.length_reverse, List.length_ofFn]
      congr 1
      omega
    simp only [primeHistoryLogCoordinates, primeHistoryTuple, hx,
      List.getD_eq_getElem _ _ hi, List.getElem_take, List.getElem_ofFn, t, Fin.castLE]
  rw [ht]
  refine ⟨fun i _ => hbox i, ?_⟩
  change 0 ≤ t 2 ∧ t 2 ≤ t 1 ∧ t 1 ≤ t 0
  have hmono (i l : Fin 3) (hi : i < l) : t l ≤ t i := by
    have hp' := List.pairwise_ofFn.mp hord (show Fin.castLE hk i < Fin.castLE hk l from hi)
    exact div_le_div_of_nonneg_right (Real.log_le_log
      (by exact_mod_cast (hp (Fin.castLE hk l))) (by exact_mod_cast hp'.le)) hlog.le
  have hlo : 0 ≤ t 2 := (actualExtendedThirdDyadic_bounds m j 2).1.trans (hbox 2).1
  exact ⟨hlo, hmono 1 2 (by decide), hmono 0 1 (by decide)⟩

set_option maxHeartbeats 800000 in
/-- The contribution of an actual rough-word box to the signed high-rank
sum has an exact separated expansion. The original signed small-prime
coefficient and the complete count/mean kernel stay inside the mode sum. -/
theorem sum_signed_compact_word_box_modes (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ S : WordCut k → ℕ, ∀ {e epsilon : ℝ} {m N cap : ℕ},
      1 < N → ∀ (j : ActualExtendedThirdDyadicLabel m) (B : Fin k → Finset ℕ),
      let w := (N : ℝ)^epsilon^2
      let z := (N : ℝ)^thirdPrefixRho
      let L := (N : ℝ)^epsilon
      let carrier := roughPrimeUniverse N cap w z
      let T := Fintype.piFinset B
      (∀ i, ∀ p ∈ B i, p ∈ carrier) →
      (∀ i : Fin 3, ∀ p ∈ B (Fin.castLE hk i),
        Real.log (p : ℝ) / Real.log N ∈
          Set.Ico (actualExtendedThirdDyadicLo m j i) (actualExtendedThirdDyadicHi m j i)) →
      ∃ c : Mode S N → ℂ, ∃ g : Mode S N → Fin k → ℕ → ℂ,
        (∑ r, ‖c r‖) ≤ (C * (1 + Real.log N))^(2*k+1) ∧
        (∀ r i x, ‖g r i x‖ = 1) ∧ ∀ (a : ℕ) (F : ℕ → ℂ),
        let β := fun n => (signAttachedCoefficient ((-1 : ℝ)^n)
          (actualSmallRosserMinus N cap w L a) (actualSmallRosserPlus N cap w L a) : ℂ)
        (∑ ps ∈ (cellWords m N carrier j).filter (fun ps => ps ∈ T.image List.ofFn),
          if wordFitsCell e m N j ps then β ps.length * F (a*ps.prod) else 0) =
        ∑ r, c r * ∑ p ∈ T, (∏ i, g r i (p i)) * (β k * F (a * ∏ i, p i)) := by
  obtain ⟨C, hC, S, hsep⟩ := compact_word_box_modes k
  refine ⟨C, hC, S, ?_⟩
  intro e epsilon m N cap hN j B w z L carrier T hcarrier hcell
  have hb (i : Fin k) (p : ℕ) (hp : p ∈ B i) : 1 ≤ p ∧ p ≤ N := by
    have hx := mem_roughPrimeUniverse.mp (hcarrier i p hp)
    refine ⟨hx.2.1.one_le, ?_⟩
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
    have hz : z ≤ N := calc
      z ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hNr (by norm_num [thirdPrefixRho])
      _ = N := Real.rpow_one _
    exact_mod_cast hx.2.2.2.2.le.trans hz
  obtain ⟨c, g, hnorm, hunit, hmode⟩ := hsep (e := e) hN j B hb
  refine ⟨c, g, hnorm, hunit, ?_⟩
  intro a F β
  have hpt (p : Fin k → ℕ) (hp : p ∈ T) :
      List.ofFn p ∈ cellWords m N carrier j ↔ (List.ofFn p).Pairwise (· > ·) := by
    have hB := Fintype.mem_piFinset.mp hp
    constructor
    · intro h
      have hsub := List.mem_sublists.mp (List.mem_toFinset.mp (mem_filter.mp h).1)
      exact (roughPrimeUniverse_pairwise_gt N cap w z).sublist hsub
    · intro hord
      have hsubset : List.ofFn p ⊆ carrier := by
        intro x hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact hcarrier i _ (hB i)
      have hsub := List.sublist_of_subperm_of_sortedGE (List.subperm_of_subset hord.nodup hsubset)
        (List.sortedGE_iff_pairwise.mpr (hord.imp fun h => h.le))
        ((roughPrimeUniverse_sortedGT N cap w z).sortedGE)
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr hsub),
        by simpa using hk, owns_of_box hk hN (fun i => (hb i _ (hB i)).1)
          (fun i => hcell i _ (hB _)) hord⟩
  have hW : (cellWords m N carrier j).filter (fun ps => ps ∈ T.image List.ofFn) =
      (T.filter fun p => (List.ofFn p).Pairwise (· > ·)).image List.ofFn := by
    ext ps
    simp only [mem_filter, mem_image]
    exact ⟨fun ⟨hw, p, hp, he⟩ => ⟨p, ⟨hp, (hpt p hp).mp (he.symm ▸ hw)⟩, he⟩,
      fun ⟨p, ⟨hp, hord⟩, he⟩ => ⟨he ▸ (hpt p hp).mpr hord, p, hp, he⟩⟩
  rw [hW, Finset.sum_image (fun _ _ _ _ h => List.ofFn_injective h), Finset.sum_filter]
  calc
    _ = ∑ p ∈ T,
        (if (List.ofFn p).Pairwise (· > ·) ∧ wordFitsCell e m N j (List.ofFn p)
          then (1:ℂ) else 0) * (β k * F (a * ∏ i, p i)) := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [List.length_ofFn, List.prod_ofFn]
      by_cases ho : (List.ofFn p).Pairwise (· > ·)
      · by_cases hc : wordFitsCell e m N j (List.ofFn p)
        · rw [if_pos ho, if_pos hc, if_pos ⟨ho, hc⟩, one_mul]
        · rw [if_pos ho, if_neg hc, if_neg (fun h => hc h.2), zero_mul]
      · rw [if_neg ho, if_neg (fun h => ho h.1), zero_mul]
    _ = _ := by
      calc
        _ = ∑ p ∈ T, ∑ r, c r * ((∏ i, g r i (p i)) * (β k * F (a * ∏ i, p i))) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [hmode p hp, Finset.sum_mul]
          simp only [mul_assoc]
        _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

end
end ImbalancedChen.P5Z.ActualCompactWordFourier
