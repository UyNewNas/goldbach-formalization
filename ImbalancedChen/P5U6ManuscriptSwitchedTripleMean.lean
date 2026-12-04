import ImbalancedChen.P5U6ManuscriptSwitchedTriples
import ImbalancedChen.P5U6ManuscriptSwitchHarmonic

/-! Geometric upper means for the seven original switched triples. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter MeasureTheory Wu2008DoubleSieve
open P2EnhancedTwentyOneSameQWeighted (cutoff Theta Theta_pos)
open P2EnhancedTwentyOneManuscriptWords (manuscriptBox manuscriptTuples)
open scoped Classical BigOperators Topology
open P2SeedOmegaLiteralFibre (a0 a1 a2 a3 omegaCap)
open P2SeedOmegaSwitchedGlobalCap

private abbrev TripleForm := (Fin 3 → ℝ) →L[ℝ] ℝ

private def tripleForms : Fin 8 → TripleForm :=
  let p₀ : TripleForm := ContinuousLinearMap.proj 0
  let p₁ : TripleForm := ContinuousLinearMap.proj 1
  let p₂ : TripleForm := ContinuousLinearMap.proj 2
  ![-p₀, p₀, -p₁, p₁, -p₂, p₂, p₀ - p₁, p₁ - p₂]

private def tripleBounds (j : Fin 7) : Fin 8 → ℝ :=
  ![-lowerU j, upperU j, -lowerV j, upperV j, -lowerW j, upperW j, 0, 0]

private theorem triple_forms_ne_zero (k : Fin 8) : tripleForms k ≠ 0 := by
  intro h
  have hh := congrArg (fun L : TripleForm => L (fun j : Fin 3 => (j.val : ℝ) + 1)) h
  fin_cases k <;> norm_num [tripleForms] at hh

private theorem triple_bounds_le_one (j : Fin 7) (k : Fin 8) : tripleBounds j k ≤ 1 := by
  fin_cases k <;> fin_cases j <;>
    norm_num [tripleBounds, lowerU, upperU, lowerV, upperV, lowerW, upperW,
      a0, a1, a2, a3, P2SeedOmegaLiteralFibre.b]

private theorem triple_closed_gates (j : Fin 7) (x : Fin 3 → ℝ) :
    (∀ k, tripleForms k x ≤ tripleBounds j k) ↔ OriginalTriple j (x 0) (x 1) (x 2) := by
  simp [Fin.forall_fin_succ, tripleForms, tripleBounds, OriginalTriple, and_assoc]

private theorem triple_box (j : Fin 7) {x : Fin 3 → ℝ} (hx : OriginalTriple j (x 0) (x 1) (x 2)) :
    ∀ k, (50 / 227 : ℝ) ≤ x k ∧ x k ≤ 5 / 11 := by
  have h₀ : (50 / 227 : ℝ) ≤ lowerU j ∧ upperU j ≤ 5 / 11 := by
    fin_cases j <;> norm_num [lowerU, upperU, a0, a1, a2, a3]
  have h₁ : (50 / 227 : ℝ) ≤ lowerV j ∧ upperV j ≤ 5 / 11 := by
    fin_cases j <;> norm_num [lowerV, upperV, a0, a1, a2, a3, P2SeedOmegaLiteralFibre.b]
  have h₂ : (50 / 227 : ℝ) ≤ lowerW j ∧ upperW j ≤ 5 / 11 := by
    fin_cases j <;> norm_num [lowerW, upperW, a0, a1, a2, a3, P2SeedOmegaLiteralFibre.b]
  intro k
  fin_cases k
  · exact ⟨h₀.1.trans hx.1.1, hx.1.2.trans h₀.2⟩
  · exact ⟨h₁.1.trans hx.2.1.1, hx.2.1.2.trans h₁.2⟩
  · exact ⟨h₂.1.trans hx.2.2.1.1, hx.2.2.1.2.trans h₂.2⟩

/-- The original closed triple domain is compact inside its positive
coordinate cube. -/
theorem isCompact_manuscriptWSeedSwitchTripleDomain (j : Fin 7) :
    IsCompact {x : Fin 3 → ℝ | OriginalTriple j (x 0) (x 1) (x 2)} := by
  have hclosed : IsClosed {x : Fin 3 → ℝ | OriginalTriple j (x 0) (x 1) (x 2)} := by
    rw [show {x : Fin 3 → ℝ | OriginalTriple j (x 0) (x 1) (x 2)} =
      ⋂ k, {x | tripleForms k x ≤ tripleBounds j k} by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, triple_closed_gates]]
    exact isClosed_iInter fun k => isClosed_le (tripleForms k).continuous continuous_const
  refine (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc (a := (50 / 227 : ℝ)) (b := 5 / 11))).of_isClosed_subset
    hclosed ?_
  intro x hx
  exact Set.mem_univ_pi.mpr (triple_box j hx)

/-- The exact geometric kernel of the closed original three-slot box
with the middle exponent as the extra denominator. -/
def manuscriptWSeedSwitchTripleIntegral (j : Fin 7) : ℝ :=
  ∫ x in {x : Fin 3 → ℝ | OriginalTriple j (x 0) (x 1) (x 2)},
    1 / (x 0 * x 1 ^ 2 * x 2)

private theorem triple_integral_eq_gates (j : Fin 7) :
    (∫ x in logPrimeBox (fun _ : Fin 3 => (1 / 5 : ℝ)) (fun _ => 1 / 2) ∩
      primeAffineGateRegion tripleForms (tripleBounds j), (1 / x 1) * ∏ k, 1 / x k) =
        manuscriptWSeedSwitchTripleIntegral j := by
  have hsets : (logPrimeBox (fun _ : Fin 3 => (1 / 5 : ℝ)) (fun _ => 1 / 2) ∩
      primeAffineGateRegion tripleForms (tripleBounds j) : Set (Fin 3 → ℝ)) =ᵐ[volume]
      {x : Fin 3 → ℝ | OriginalTriple j (x 0) (x 1) (x 2)} := by
    filter_upwards [ae_primeAffineGate_no_wall tripleForms (tripleBounds j) triple_forms_ne_zero]
      with x hx
    apply propext
    change (x ∈ logPrimeBox _ _ ∧ ∀ k, tripleForms k x < tripleBounds j k) ↔ _
    constructor
    · exact fun h => (triple_closed_gates j x).mp (fun k => (h.2 k).le)
    · intro h
      have hbox := triple_box j h
      refine ⟨mem_logPrimeBox.mpr (fun k => ⟨(by norm_num : (1 / 5 : ℝ) ≤ 50 / 227).trans (hbox k).1,
        (hbox k).2.trans_lt (by norm_num)⟩), ?_⟩
      intro k
      exact lt_of_le_of_ne ((triple_closed_gates j x).mpr h k) (hx k)
  rw [setIntegral_congr_set hsets, manuscriptWSeedSwitchTripleIntegral]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mul_one]
  rw [pow_two]
  ring

theorem manuscriptWSeedSwitchTripleIntegral_nonneg (j : Fin 7) :
    0 ≤ manuscriptWSeedSwitchTripleIntegral j := by
  rw [← triple_integral_eq_gates]
  apply setIntegral_nonneg ((measurableSet_logPrimeBox _ _).inter (measurableSet_primeAffineGateRegion _ _))
  intro x hx
  have hb (k : Fin 3) : 0 ≤ x k := (by norm_num : (0 : ℝ) ≤ 1 / 5).trans
    ((mem_logPrimeBox.mp hx.1) k).1
  exact mul_nonneg (one_div_nonneg.mpr (hb 1)) (Finset.prod_nonneg (fun k _ => one_div_nonneg.mpr (hb k)))

/-- At the actual residual level the selected-slot harmonic sum has
the geometric upper coefficient of its own original ordered box. -/
theorem exists_switch_triple_harmonic_le (j : Fin 7) (epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ (Q : ℝ) (b : ℕ), T ≤ Q / (b : ℝ) →
      let U := Q / (b : ℝ)
      let z := cutoff Q b
      ∀ A : Finset (List ℕ), A ⊆ manuscriptTuples (z (227 / 50)) (z (353 / 100))
        (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) (9 + j.val) →
        (∑ l ∈ A, 1 / ((l.prod : ℝ) * manuscriptWSeedSwitchTriplePoint U l 1)) ≤
          manuscriptWSeedSwitchTripleIntegral j + epsilon := by
  obtain ⟨T, hT, hmean⟩ := exists_affine_switch_harmonic_upper (1 : Fin 3)
    tripleForms (tripleBounds j) triple_forms_ne_zero (triple_bounds_le_one j) epsilon heps
  refine ⟨T, hT, ?_⟩
  intro Q b hTU U z A hA
  have hU : 1 < U := hT.trans_le hTU
  let f (l : List ℕ) (k : Fin 3) := l.getD k.val 0
  let P := A.image f
  have hword (l : List ℕ) (hl : l ∈ A) : List.ofFn (f l) = l := by
    have hlen : l.length = 3 := by
      rw [(manuscript_switch_tuple_mem (hA hl)).1]
      fin_cases j <;> decide
    obtain ⟨p, q, r, rfl⟩ := List.length_eq_three.mp hlen
    rfl
  have hinj : Set.InjOn f (A : Set (List ℕ)) := by
    intro l hl l' hl' h
    rw [← hword l hl, ← hword l' hl', h]
  have hP (p : Fin 3 → ℕ) (hp : p ∈ P) : (∀ k, (p k).Prime) ∧
      (∀ k, (50 / 227 : ℝ) ≤ Real.log (p k : ℝ) / Real.log U ∧
        Real.log (p k : ℝ) / Real.log U ≤ 5 / 11) ∧
      (∀ k, tripleForms k (fun j => Real.log (p j : ℝ) / Real.log U) ≤ tripleBounds j k) := by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
    have h := switch_triple_mem_original j (hA hl) hU
    refine ⟨fun k => ((manuscript_switch_tuple_mem (hA hl)).2.2 _ ?_).1, triple_box j h,
      (triple_closed_gates j _).mpr h⟩
    have hk : f l k ∈ List.ofFn (f l) := List.mem_ofFn.mpr ⟨k, rfl⟩
    exact hword l hl ▸ hk
  have hu := hmean U hTU P hP
  rw [triple_integral_eq_gates j, Finset.sum_image (fun l hl l' hl' hh => hinj hl hl' hh)] at hu
  convert hu using 1
  apply Finset.sum_congr rfl
  intro l hl
  have hprod : (∏ k, (f l k : ℝ)) = (l.prod : ℝ) := by
    exact_mod_cast (List.prod_ofFn (f := f l)).symm.trans (congrArg List.prod (hword l hl))
  change 1 / ((l.prod : ℝ) * manuscriptWSeedSwitchTriplePoint U l 1) =
    (∏ k, 1 / (f l k : ℝ)) * (1 / manuscriptWSeedSwitchTriplePoint U l 1)
  rw [Finset.prod_div_distrib, Finset.prod_const_one, hprod, one_div_mul_one_div]

theorem eventually_manuscriptWSeed_switch_triple_harmonic_le (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop, ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t, ∀ j : Fin 7,
      let U := manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)
      (∑ l ∈ manuscriptWSeedSwitchTuples N t q (9 + j.val),
        1 / ((l.prod : ℝ) * manuscriptWSeedSwitchTriplePoint U l 1)) ≤
      manuscriptWSeedSwitchTripleIntegral j + epsilon := by
  choose T hT hmean using fun j => exists_switch_triple_harmonic_le j epsilon heps
  have hUa : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [a])).comp tendsto_natCast_atTop_atTop
  have hEv := (eventually_all_finset (Finset.univ : Finset (Fin 7))).mpr (fun j _ =>
    hUa.eventually (eventually_ge_atTop (T j)))
  filter_upwards [hEv, eventually_ge_atTop (2 : ℕ)] with N hEvN hN
  intro E t ht q hq j
  have hN1 : 1 < N := by omega
  exact hmean j _ _
    ((hEvN j (Finset.mem_univ j)).trans (manuscriptWSeed_parent_rough_geometry hN1 ht hq).1.le) _ Subset.rfl

/-- The frozen triple kernel applies uniformly to subfamilies of the
same closed windows on any parent satisfying the original rough argument. -/
theorem eventually_switch_triple_bulk_le_theta (j : Fin 7) (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : ℝ) (b : ℕ), 0 < b → 1 < Q / (b : ℝ) →
      (N : ℝ) ^ a ≤ Q / (b : ℝ) → 2 ≤ Real.log ((N : ℝ) / (b : ℝ)) / Real.log (Q / b) →
      let z := cutoff Q b
      ∀ L : Finset (List ℕ), L ⊆ manuscriptTuples (z (227 / 50)) (z (353 / 100))
        (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) (9 + j.val) →
        (wuSingularSeries N / Real.log N) * (∑ l ∈ L, switchRoughNonunitCount N b l) ≤
          (omegaCap * manuscriptWSeedSwitchTripleIntegral j / 4 + epsilon) * Theta N Q {b} (fun _ => 1) := by
  let J := manuscriptWSeedSwitchTripleIntegral j
  let B (r : ℝ) := (omegaCap + r) * (J + r) * ((1 + r) / 4)
  have hB : ContinuousAt B 0 := by unfold B; fun_prop
  obtain ⟨d, hd, hnear⟩ := Metric.continuousAt_iff.mp hB epsilon heps
  let r := d / 2
  have hr : 0 < r := half_pos hd
  have hp := hnear (x := r) (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact half_lt_self hd)
  have hbudget : B r ≤ omegaCap * J / 4 + epsilon := by
    rw [Real.dist_eq, show B 0 = omegaCap * J / 4 by dsimp only [B]; ring] at hp
    linarith only [(abs_lt.mp hp).2]
  obtain ⟨T, _, hmean⟩ := exists_switch_triple_harmonic_le j r hr
  have hT : ∀ᶠ N : ℕ in atTop, T ≤ (N : ℝ) ^ a :=
    ((tendsto_rpow_atTop (by norm_num [a] : 0 < a)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hT, eventually_switchRoughNonunitCount_le r hr,
    eventually_corner_parent_scale_le_theta r hr, eventually_ge_atTop (4 : ℕ)] with N hTₙ hrough hnorm hN
  intro Q b hb hU hUa ha z L hL
  have hN1 : 1 < N := by omega
  let U := Q / (b : ℝ)
  let V := ∑ l ∈ L, 1 / ((l.prod : ℝ) * manuscriptWSeedSwitchTriplePoint U l 1)
  let scale := (N : ℝ) / b / Real.log U
  let C := wuSingularSeries N / Real.log N
  let theta := Theta N Q {b} (fun _ => 1)
  have hC : 0 ≤ C := div_nonneg (wuSingularSeries_pos N (by omega)).le
    (Real.log_pos (by exact_mod_cast hN1 : (1 : ℝ) < N)).le
  have hscale : 0 ≤ scale := div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Real.log_pos hU).le
  have hΩ : 0 ≤ omegaCap + r :=
    (add_pos P2SeedOmegaGlobalEnvelope.omegaCap_positive hr).le
  have hV : 0 ≤ V := by
    apply Finset.sum_nonneg
    intro l hl
    have hx := switch_triple_mem_original j (hL hl) hU
    have hv := (original_minima_properties j).2.2.trans_le hx.2.1.1
    exact one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hv.le)
  have hVr : V ≤ J + r := hmean Q b (hTₙ.trans hUa) L hL
  have htheta : 0 ≤ theta :=
    (Theta_pos hN Q {b} (fun _ => 1)
      (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hb) (fun _ _ => zero_le_one)
      (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hU)
      ⟨b, Finset.mem_singleton_self _, zero_lt_one⟩).le
  have hbulk : (∑ l ∈ L, switchRoughNonunitCount N b l) ≤ (omegaCap + r) * scale * V := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    have hi : 9 + j.val ∈ secondFunctionalMotherPrefixIndices := by
      have hj := j.isLt
      simp only [secondFunctionalMotherPrefixIndices, List.mem_cons, List.not_mem_nil, or_false]
      omega
    exact switch_triple_bulk_atom_le hN1 hb hU j (hL hl) ha r _
      (hrough Q b _ hb hUa hi l (hL hl))
  change C * _ ≤ (omegaCap * J / 4 + epsilon) * theta
  calc
    _ ≤ C * ((omegaCap + r) * scale * V) := mul_le_mul_of_nonneg_left (hbulk) hC
    _ ≤ C * ((omegaCap + r) * scale * (J + r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVr (mul_nonneg hΩ hscale)) hC
    _ = ((omegaCap + r) * (J + r)) * (C * scale) := by ring
    _ ≤ ((omegaCap + r) * (J + r)) * (((1 + r) / 4) * theta) :=
      mul_le_mul_of_nonneg_left (hnorm b Q hb hU) (mul_nonneg hΩ (hV.trans hVr))
    _ = B r * theta := by dsimp only [B]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget htheta

theorem eventually_manuscriptWSeed_switch_triple_bulk_le_theta
    (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop, ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t, ∀ j : Fin 7,
      let b := t.1 * t.2 * q
      (wuSingularSeries N / Real.log N) *
        (∑ l ∈ manuscriptWSeedSwitchTuples N t q (9 + j.val),
          (((manuscriptWSeedSwitchCofactors N t q l).erase 1).card : ℝ)) ≤
      (omegaCap * manuscriptWSeedSwitchTripleIntegral j / 4 + epsilon) *
        Theta N (manuscriptPrimeLevel N t) {b} (fun _ => 1) := by
  have hAll := (eventually_all_finset (Finset.univ : Finset (Fin 7))).mpr (fun j _ =>
    eventually_switch_triple_bulk_le_theta j epsilon heps)
  filter_upwards [hAll, eventually_ge_atTop (4 : ℕ)] with N h hN
  intro E t ht q hq j
  have hN1 : 1 < N := by omega
  obtain ⟨hb, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
  have hrough := manuscriptWSeed_parent_rough_geometry hN1 ht hq
  have hC : 0 ≤ wuSingularSeries N / Real.log N := by
    exact div_nonneg (wuSingularSeries_pos N (by omega)).le
      (Real.log_pos (by exact_mod_cast hN1 : (1 : ℝ) < N)).le
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l _ => ?_)) hC).trans
    (h j (Finset.mem_univ j) _ _ hb hU hrough.1.le hrough.2 _ Subset.rfl)
  unfold switchRoughNonunitCount manuscriptWSeedSwitchCofactors manuscriptCleanPositiveCofactors
  exact_mod_cast Finset.card_le_card (Finset.erase_subset_erase 1 (Finset.filter_subset _ _))

end

end ImbalancedChen.P5U6CausalLevelGeometry
