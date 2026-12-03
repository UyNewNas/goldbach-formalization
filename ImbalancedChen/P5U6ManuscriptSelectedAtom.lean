import ImbalancedChen.P5U6ManuscriptAdmission
import ImbalancedChen.Part3ActualCompactInitialSupport
import ImbalancedChen.ActualPrimeFineWordSlotRegrouping

/-! Fixed-label allocation for the original sixth-row selected prefix. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section
open P2PhysicalIncomingPrefixCells (CapPlan)
open P2LowerCapPlanIntegerRetention (coordinate)
open P2OriginalPairRootRoughProducer (pairPolicy)
open P2ActualPairPlanRawSupport (PlanCeiling)
open P5CausalPrimeCorrectionPayment (cutoff)
open Part3.ActualCompactInitialSupport (physical_power_eq_local physical_support_upper_local)
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation (PrefixSquareBound)

set_option maxHeartbeats 500000 in
/-- The actual retained sixth word supplies squares on the atom endpoints.
The selected and repair branches both partition the original label word,
including the marked pair. The width allowance is determined before the
rough word is chosen, using the actual attachment cutoff. -/
theorem manuscriptRows_pairPolicy_selected_atom {depth mesh : ℕ}
    (P : CapPlan depth mesh) {level : ℝ} (hP : PlanCeiling P level)
    (left right seed : ℝ) (hseed : seed ≤ level) {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {precision : ℝ} (he : 0 < precision)
    (hhalf : 1 / 2 ≤ level)
    (hfirst : coordinate N t.2 + coordinate N t.1 + 2 * a ≤ level)
    {q : ℕ} (hq : q ∈ fixedEvenRoughSupport (pairPolicy P left right seed N t)
      N (Nat.ceil (cutoff N)) (attachedSmallCutoff N precision t) (cutoff N))
    (sigma : ℝ) (hsigma : 0 ≤ sigma) {x cover A : ℝ} (hx : 1 < x) (hxN : x ≤ N)
    (hbudget : (Real.log (N : ℝ) / Real.log x) *
      (level + sigma * ((level - (coordinate N t.2 + coordinate N t.1)) /
        (2 * a * precision ^ 2) + 3)) ≤ cover)
    (hA : 1 ≤ A) (hAupper : A ≤ x ^ (1 / 3 : ℝ)) :
    ∃ primes : List ℕ, primes.prod = q ∧
      ∀ (label : ℕ) (rest : List ℕ) (slots : List (ℕ × ℕ)),
        slots.map Prod.fst = label :: rest →
        slots.map Prod.snd = t.2 :: t.1 :: primes →
        (∀ s ∈ slots, s.2 ∈ actualPrimeFineLabelFinset N sigma s.1) →
        let D := x ^ cover
        let key := fun l => (actualPrimeFineLabelIntegerUpper N sigma l : ℝ)
        let C := D / (A * key label)
        let ac := actualTwoCapacityGreedy key A rest
        let ab := actualTwoCapacityGreedy key A (label :: rest)
        (1 ≤ C ∧ (ac.1 ++ [label] ++ ac.2).Perm (label :: rest) ∧
          (ac.1.map key).prod ≤ A ∧ (ac.2.map key).prod ≤ C) ∨
        (C < 1 ∧ 1 < D / A ∧ D / A < key label ∧ (ab.1 ++ ab.2).Perm (label :: rest) ∧
          (ab.1.map key).prod ≤ A ∧ (ab.2.map key).prod ≤ D / A) := by
  obtain ⟨primes, hprod, _, hlength, hdwell⟩ :=
    manuscriptRows_pairPolicy_dwell_support P hP left right seed hseed hN ht _ hhalf hfirst hq
  refine ⟨primes, hprod, ?_⟩
  intro label rest slots hlabels hvalues hmem
  let q0 := Real.log (N : ℝ) / Real.log x
  let upper := actualPrimeFineLabelIntegerUpper N sigma
  let D := x ^ cover
  let key := fun l => (upper l : ℝ)
  let C := D / (A * key label)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hq0 : 1 ≤ q0 := (le_div_iff₀ (Real.log_pos hx)).mpr (by
    simpa only [one_mul] using Real.log_le_log (zero_lt_one.trans hx) hxN)
  have hlevel : 0 ≤ level := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hhalf
  have hτ : 0 < 2 * a * precision ^ 2 := by
    exact mul_pos (by norm_num [a]) (pow_pos he 2)
  have hcut : (N : ℝ) ^ (2 * a * precision ^ 2) ≤ attachedSmallCutoff N precision t := by
    exact Real.rpow_le_rpow_of_exponent_le hN1
      (mul_le_mul_of_nonneg_right (manuscriptRows_residual_bounds hN ht).1 (sq_nonneg precision))
  have hlen := congrArg List.length hvalues
  simp only [List.length_map, List.length_cons] at hlen
  have hslots : (slots.length : ℝ) + 1 ≤
      (level - (coordinate N t.2 + coordinate N t.1)) / (2 * a * precision ^ 2) + 3 := by
    have h := (le_div_iff₀ hτ).mpr (hlength _ hcut)
    rw [hlen]
    push_cast
    linarith only [h]
  have hwordBudget : q0 * (level + sigma * (slots.length + 1)) ≤ cover :=
    (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hslots hsigma) level)
      (zero_le_one.trans hq0)).trans hbudget
  have hcover : 1 / 2 ≤ cover := by
    calc
      _ ≤ level := hhalf
      _ ≤ level + sigma * (slots.length + 1) :=
        le_add_of_nonneg_right (mul_nonneg hsigma (by positivity))
      _ ≤ q0 * (level + sigma * (slots.length + 1)) :=
        le_mul_of_one_le_left (by positivity) hq0
      _ ≤ cover := hwordBudget
  have hApos := zero_lt_one.trans_le hA
  have hDA : 1 < D / A := by
    apply (lt_div_iff₀ hApos).mpr
    simpa only [one_mul, D] using hAupper.trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt hx (by linarith only [hcover]))
  have hsize (s : ℕ × ℕ) (hs : s ∈ slots) : (upper s.1 : ℝ) ≤ x ^ (q0 * sigma) * s.2 := by
    rw [← physical_power_eq_local hNreal hx sigma]
    calc
      _ ≤ (N : ℝ) ^ (sigma * ((s.1 : ℝ) + 1)) :=
        actualPrimeFineLabelIntegerUpper_le_power N s.1 sigma
      _ = (N : ℝ) ^ sigma * (N : ℝ) ^ (sigma * s.1) := by
        rw [← Real.rpow_add hNreal]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mem_actualPrimeFineLabelFinset.mp (hmem s hs)).2.2.1
        (Real.rpow_nonneg hNreal.le sigma)
  have hwidth : q0 * level + (q0 * sigma) * (slots.length + 1) ≤ cover := by
    rw [mul_assoc, ← mul_add]
    exact hwordBudget
  have hupper := physical_support_upper_local hNreal hx
    (mul_nonneg (zero_le_one.trans hq0) hsigma) Prod.snd (fun s : ℕ × ℕ => upper s.1)
    slots le_rfl hsize (by simpa only [hvalues] using hdwell) hwidth
  have hmap : slots.map (fun s => upper s.1) = (label :: rest).map upper := by
    rw [← hlabels, List.map_map]
    rfl
  rw [hmap] at hupper
  have hfull : PrefixSquareBound key D (label :: rest) := by
    intro i hi
    have hi' : i < ((label :: rest).map upper).length := by simpa only [List.length_map] using hi
    have hs := hupper i hi'
    simpa only [← List.map_take, List.map_map, List.getElem_map, Function.comp_def] using hs
  obtain ⟨head, hhead, heq⟩ : ∃ s ∈ slots, s.1 = label := by
    apply List.mem_map.mp
    rw [hlabels]
    exact List.mem_cons_self
  have hb : 0 < upper label := by
    rw [← heq]
    exact (mem_actualPrimeFineLabelFinset.mp (hmem head hhead)).1.pos.trans_le
      (actualPrimeFineLabelFinset_le_integerUpper (hmem head hhead))
  have hbReal : 0 < key label := by
    change (0 : ℝ) < (upper label : ℝ)
    exact_mod_cast hb
  change (1 ≤ C ∧ _ ) ∨ (C < 1 ∧ _)
  by_cases hc : 1 ≤ C
  · have hr := actualDwell_selected_prefix_budget [upper label] (rest.map upper) (by simpa using hb) hupper
    have hscale : A * C = D / key label := by
      dsimp only [C]
      field_simp [hApos.ne', hbReal.ne']
    have hsquare : PrefixSquareBound key (A * C) rest := by
      intro i hi
      rw [hscale]
      have hi' : i < (rest.map upper).length := by simpa only [List.length_map] using hi
      have hs := hr i hi'
      simpa only [← List.map_take, List.map_map, List.getElem_map, Function.comp_def,
        List.prod_cons, List.prod_nil, mul_one] using hs
    obtain ⟨hpart, hleft, hright⟩ := actualTwoCapacityGreedy_correct key hA hc rest hsquare
    refine Or.inl ⟨hc, ?_, hleft, hright⟩
    simpa only [List.append_assoc, List.singleton_append] using
      List.perm_middle.trans (hpart.perm.cons label)
  · have hsmall := lt_of_not_ge hc
    have hkey : D / A < key label := by
      apply (div_lt_iff₀ hApos).mpr
      have hD : D < A * key label := (div_lt_one (mul_pos hApos hbReal)).mp hsmall
      simpa only [mul_comm] using hD
    have hscale : A * (D / A) = D := by field_simp [hApos.ne']
    obtain ⟨hpart, hleft, hright⟩ := actualTwoCapacityGreedy_correct key hA hDA.le (label :: rest)
      (by rwa [hscale])
    exact Or.inr ⟨hsmall, hDA, hkey, hpart.perm, hleft, hright⟩

end
end ImbalancedChen.P5U6CausalLevelGeometry
