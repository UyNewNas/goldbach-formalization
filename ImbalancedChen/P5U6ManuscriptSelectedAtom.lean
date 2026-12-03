import ImbalancedChen.P5U6ManuscriptAdmission
import ImbalancedChen.Part3ActualCompactInitialSupport
import ImbalancedChen.ActualPrimeFineWordSlotRegrouping
import ImbalancedChen.ActualSelectedPairFactorization

/-! Fixed-label allocation for the original sixth-row selected prefix. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section
open P2PhysicalIncomingPrefixCells (CapPlan)
open P2LowerCapPlanIntegerRetention (coordinate coordinate_power)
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
      N (Nat.ceil (cutoff N)) (manuscriptBetaCutoff N precision) (cutoff N))
    (sigma : ℝ) (hsigma : 0 ≤ sigma) {x cover A : ℝ} (hx : 1 < x) (hxN : x ≤ N)
    (hbudget : (Real.log (N : ℝ) / Real.log x) *
      (level + sigma * ((level - (coordinate N t.2 + coordinate N t.1)) /
        precision ^ 2 + 3)) ≤ cover)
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
  have hq0 : 1 ≤ q0 := (le_div_iff₀ (Real.log_pos hx)).mpr (by
    simpa only [one_mul] using Real.log_le_log (zero_lt_one.trans hx) hxN)
  have hlevel : 0 ≤ level := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hhalf
  have hτ : 0 < precision ^ 2 := pow_pos he 2
  have hlen := congrArg List.length hvalues
  simp only [List.length_map, List.length_cons] at hlen
  have hslots : (slots.length : ℝ) + 1 ≤
      (level - (coordinate N t.2 + coordinate N t.1)) / precision ^ 2 + 3 := by
    have h := (le_div_iff₀ hτ).mpr (hlength _ le_rfl)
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

/-- Choose a common fine width before the marked rows and boxes. One half
of the original two-part cap margin pays the rounded slots, and the other
half remains below the original physical level. The beta precision is
small enough for the same local scale in every row. -/
theorem exists_manuscriptRows_atom_reserves {e zeta precision : ℝ}
    (he : 0 < e) (heSmall : e ≤ 1 / 1000)
    (hp : 0 < precision) (hp8 : precision < 1 / 8) (hprec : precision ≤ zeta / 4) :
    ∃ sigma : ℝ, 0 < sigma ∧ sigma ≤ e / 32 ∧
      (∀ {N : ℕ}, 1 < N → ∀ {E : ℕ × ℕ → Prop} {t : ℕ × ℕ},
          t ∈ manuscriptRows N E → ∀ {level : ℝ},
        let x := currentChenUpsilon6LogCoordinates N t
        level + 2 * e ≤ physicalLevel (x 0) (x 1) →
          level + sigma * ((level - (coordinate N t.2 + coordinate N t.1)) /
            precision ^ 2 + 3) ≤ physicalLevel (x 0) (x 1) - e) ∧
      (∀ {q0 kappa : ℝ}, kappa ≤ e / 8 → q0 ≤ 1 + kappa → q0 * precision ≤ zeta / 2) := by
  let sigma := e * (precision ^ 2 / 2)
  have hp2 : precision ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ hp.le hp8.le 2
  have hσ : 0 < sigma := mul_pos he (half_pos (pow_pos hp 2))
  have hσle : sigma ≤ e / 32 := by
    simpa only [sigma, mul_one_div, mul_one] using
      mul_le_mul_of_nonneg_left (show precision ^ 2 / 2 ≤ (1 / 32 : ℝ) by linarith only [hp2]) he.le
  refine ⟨sigma, hσ, hσle, ?_, ?_⟩
  · intro N hN E t ht level
    dsimp only
    intro hgap
    let x := currentChenUpsilon6LogCoordinates N t
    have hx := mem_currentChenUpsilon6LogRectangle.mp (manuscriptRows_mem_domain hN ht).1
    have ha : 0 ≤ a := by norm_num [a]
    have hcoords : 0 ≤ coordinate N t.2 + coordinate N t.1 :=
      add_nonneg ((by norm_num : (0 : ℝ) ≤ 19 / 125).trans hx.2.2.1) (ha.trans hx.1)
    have hlevel : level ≤ 1 := by
      linarith only [hgap, he, P5CausalPrimeCorrectionPayment.original_U6_level_le_cap x]
    have hwidth : sigma * ((level - (coordinate N t.2 + coordinate N t.1)) /
        precision ^ 2 + 3) ≤ e := calc
      _ ≤ sigma * (1 / precision ^ 2 + 3) := by
        have hres : level - (coordinate N t.2 + coordinate N t.1) ≤ 1 := by
          linarith only [hlevel, hcoords]
        exact mul_le_mul_of_nonneg_left
          (add_le_add_left (div_le_div_of_nonneg_right hres (sq_nonneg precision)) 3) hσ.le
      _ = e * ((1 + 3 * precision ^ 2) / 2) := by
        dsimp only [sigma]
        field_simp [hp.ne']
      _ ≤ e := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (show (1 + 3 * precision ^ 2) / 2 ≤ 1 by linarith only [hp2]) he.le
    linarith only [hgap, hwidth]
  · intro q0 kappa hk hq
    have htwo : q0 ≤ 2 := by linarith only [heSmall, hk, hq]
    exact (mul_le_mul_of_nonneg_right htwo hp.le).trans (by linarith only [hprec])

set_option maxHeartbeats 800000 in
/-- The original selected slot and the full-word repair both meet the
four strict medium size tests after attaching the actual Rosser factor
to group three. The small-factor ceiling is uniform over the rows. -/
theorem manuscriptRows_pairPolicy_attached_atom {depth mesh : ℕ}
    (P : CapPlan depth mesh) {level : ℝ} (hP : PlanCeiling P level)
    (left right seed : ℝ) (hseed : seed ≤ level) {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E)
    {precision : ℝ} (he : 0 < precision) (hhalf : 1 / 2 ≤ level)
    (hfirst : coordinate N t.2 + coordinate N t.1 + 2 * a ≤ level)
    {k : ℕ} (hk : k ∈ P5CausalRhoQuotientBridge.active (pairPolicy P left right seed N t)
      N (Nat.ceil (cutoff N)) (manuscriptBetaCutoff N precision) (cutoff N)
        (manuscriptBetaLevel N precision))
    {e kappa zeta sigma x cover A : ℝ} (hx : 1 < x) (hxN : x ≤ N)
    (he0 : 0 < e) (heSmall : e ≤ 1 / 1000) (hkappa : kappa ≤ e / 8)
    (hzeta : 0 < zeta) (hzetaSmall : zeta ≤ e / 16)
    (hsigma : 0 ≤ sigma) (hsigmaSmall : sigma ≤ e / 32)
    (hscale : Real.log (N : ℝ) / Real.log x ≤ 1 + kappa)
    (hcover : cover ≤ physicalLevel (currentChenUpsilon6LogCoordinates N t 0)
        (currentChenUpsilon6LogCoordinates N t 1) - e)
    (hwidth : level + sigma * ((level - (coordinate N t.2 + coordinate N t.1)) /
        precision ^ 2 + 3) ≤ cover)
    (hbeta : Real.log (N : ℝ) / Real.log x * precision ≤ zeta / 2)
    (hA : 1 ≤ A) (hAupper : A ≤ x ^ (1 / 3 - zeta)) :
    ∃ j ∈ actualSmallRosserSupport N (Nat.ceil (cutoff N)) (manuscriptBetaCutoff N precision),
      ∃ primes : List ℕ, k = j * primes.prod ∧ (j : ℝ) < (N : ℝ) ^ precision ∧
        ∀ (label : ℕ) (rest : List ℕ) (slots : List (ℕ × ℕ)),
          slots.map Prod.fst = label :: rest →
          slots.map Prod.snd = t.2 :: t.1 :: primes →
          (∀ s ∈ slots, s.2 ∈ actualPrimeFineLabelFinset N sigma s.1) →
          let q0 := Real.log (N : ℝ) / Real.log x
          let D := x ^ (q0 * cover)
          let key := fun l => (actualPrimeFineLabelIntegerUpper N sigma l : ℝ)
          let C := D / (A * key label)
          let groups : List ℕ × List ℕ × List ℕ :=
            if 1 ≤ C then
              let ac := actualTwoCapacityGreedy key A rest
              (ac.1, [label], ac.2)
            else
              let ab := actualTwoCapacityGreedy key A (label :: rest)
              (ab.1, ab.2, [])
          let B₁ := (groups.1.map key).prod
          let B₂ := (groups.2.1.map key).prod
          let B₃ := (N : ℝ) ^ precision * (groups.2.2.map key).prod
          let U := A * x ^ zeta
          let sigmaMedium := zeta / 2000
          (groups.1 ++ groups.2.1 ++ groups.2.2).Perm (label :: rest) ∧
            B₁ < U * x ^ (-sigmaMedium) ∧ U ^ 2 * B₂ * B₃ ^ 2 < x ^ (1 - 8 * sigmaMedium) ∧
            (N : ℝ) ^ (7 / 32 : ℝ) * U * B₁ * B₂ ^ 5 * B₃ ^ 2 < x ^ (2 - 15 * sigmaMedium) ∧
            U ^ (1 + 2 * (7 / 32 : ℝ)) * B₁ * B₂ ^ (5 - 2 * (7 / 32 : ℝ)) *
              B₃ ^ (2 + 2 * (7 / 32 : ℝ)) < x ^ (2 - 15 * sigmaMedium) := by
  let q0 := Real.log (N : ℝ) / Real.log x
  let ell := q0 * precision
  let delta := zeta - ell / 2
  let theta := q0 * cover + 2 * zeta
  let D := x ^ (q0 * cover)
  let S := x ^ ell
  let key := fun l => (actualPrimeFineLabelIntegerUpper N sigma l : ℝ)
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  have hxp := zero_lt_one.trans hx
  have hq0 : 1 ≤ q0 := (le_div_iff₀ (Real.log_pos hx)).mpr (by
    simpa only [one_mul] using Real.log_le_log hxp hxN)
  have hell : 0 ≤ ell := mul_nonneg (zero_le_one.trans hq0) (by positivity)
  have hellLe : ell ≤ zeta / 2 := hbeta
  have hdelta : 3 * zeta / 4 ≤ delta := by dsimp only [delta]; linarith only [hellLe]
  have hdeltaLe : delta ≤ zeta := by dsimp only [delta]; linarith only [hell]
  have hS : (N : ℝ) ^ precision = S := physical_power_eq_local hNp hx _
  have hSpos : 0 < S := Real.rpow_pos_of_pos hxp _
  have hcap : D * S = x ^ (theta - 2 * delta) := by
    dsimp only [D, S, theta, delta]
    rw [← Real.rpow_add hxp]
    congr 1
    ring
  have hApos := zero_lt_one.trans_le hA
  have hAweak : A ≤ x ^ (1 / 3 : ℝ) := hAupper.trans
    (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hzeta]))
  have htheta : theta ≤ 5 / 8 := by
    have hlev := P5CausalPrimeCorrectionPayment.original_U6_level_le_cap
      (currentChenUpsilon6LogCoordinates N t)
    have hc : cover ≤ 1 := by linarith only [hcover, hlev, he0]
    have hshift : (q0 - 1) * cover ≤ kappa :=
      (mul_le_of_le_one_right (sub_nonneg.mpr hq0) hc).trans (by linarith only [hscale])
    dsimp only [theta]
    linarith only [hcover, hlev, hshift, hzetaSmall, hkappa, he0]
  obtain ⟨j, hj, r, hr, hkprod, hjSize, _⟩ :=
    P5CausalRhoQuotientBridge.active_small_factor _ _ _ _ _ _ hk
  obtain ⟨primes, hp, hallocate⟩ := manuscriptRows_pairPolicy_selected_atom P hP left right seed
    hseed hN ht he hhalf hfirst hr sigma hsigma hx hxN
    (mul_le_mul_of_nonneg_left hwidth (zero_le_one.trans hq0)) hA hAweak
  refine ⟨j, hj, primes, hkprod.trans (congrArg (j * ·) hp.symm), hjSize, ?_⟩
  intro label rest slots hlabels hvalues hmem
  have hslot : t.2 ∈ actualPrimeFineLabelFinset N sigma label := by
    cases slots with
    | nil => simp at hlabels
    | cons s slots =>
      have hl := (List.cons.inj hlabels).1
      have hv := (List.cons.inj hvalues).1
      simpa only [hl, hv] using hmem s (List.mem_cons_self ..)
  have hp2 := (mem_actualPrimeFineLabelFinset.mp hslot).1.pos
  have hkeyNat := hp2.trans_le (actualPrimeFineLabelFinset_le_integerUpper hslot)
  let u := coordinate N (actualPrimeFineLabelIntegerUpper N sigma label)
  have hu : (N : ℝ) ^ u = key label := coordinate_power hNr hkeyNat
  have huLow : currentChenUpsilon6LogCoordinates N t 1 ≤ u := by
    apply (Real.rpow_le_rpow_left_iff hNr).mp
    change (N : ℝ) ^ coordinate N t.2 ≤ (N : ℝ) ^ u
    rw [coordinate_power hNr hp2, hu]
    change (t.2 : ℝ) ≤ (actualPrimeFineLabelIntegerUpper N sigma label : ℝ)
    exact_mod_cast actualPrimeFineLabelFinset_le_integerUpper hslot
  have huHigh : u ≤ currentChenUpsilon6LogCoordinates N t 1 + e / 32 := by
    apply (Real.rpow_le_rpow_left_iff hNr).mp
    change (N : ℝ) ^ u ≤ (N : ℝ) ^ (coordinate N t.2 + e / 32)
    rw [hu, Real.rpow_add hNp, coordinate_power hNr hp2]
    calc
      _ ≤ (N : ℝ) ^ (sigma * ((label : ℝ) + 1)) :=
        actualPrimeFineLabelIntegerUpper_le_power N label sigma
      _ = (N : ℝ) ^ (sigma * label) * (N : ℝ) ^ sigma := by
        rw [← Real.rpow_add hNp]; congr 1; ring
      _ ≤ _ := mul_le_mul (mem_actualPrimeFineLabelFinset.mp hslot).2.2.1
        (Real.rpow_le_rpow_of_exponent_le hNr.le hsigmaSmall) (by positivity) (by positivity)
  obtain ⟨hlo, hhi⟩ := manuscriptRows_selected_critical_interval hN ht he0 heSmall hkappa
    hzetaSmall hq0 hscale hcover huLow huHigh
  have hkey := hu.symm.trans (physical_power_eq_local hNp hx u)
  have hBmin : x ^ (2 * theta - 1) ≤ key label := by
    rw [hkey]
    exact Real.rpow_le_rpow_of_exponent_le hx.le hlo
  have hBmax : key label ≤ x ^ actualSelectedSubproductUpper (1 + 3 * kappa) theta := by
    rw [hkey]
    exact Real.rpow_le_rpow_of_exponent_le hx.le hhi
  have hpositive (word : List ℕ) (hword : ∀ l ∈ word, l ∈ label :: rest) :
      0 < (word.map key).prod := by
    apply List.prod_pos
    intro y hy
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ slots, s.1 = l :=
      List.mem_map.mp (hlabels ▸ hword l hl)
    change (0 : ℝ) < (actualPrimeFineLabelIntegerUpper N sigma s.1 : ℝ)
    exact_mod_cast (mem_actualPrimeFineLabelFinset.mp (hmem s hs)).1.pos.trans_le
      (actualPrimeFineLabelFinset_le_integerUpper (hmem s hs))
  let groups : List ℕ × List ℕ × List ℕ :=
    if 1 ≤ D / (A * key label) then
      let ac := actualTwoCapacityGreedy key A rest
      (ac.1, [label], ac.2)
    else
      let ab := actualTwoCapacityGreedy key A (label :: rest)
      (ab.1, ab.2, [])
  let B₁ := (groups.1.map key).prod
  let B₂ := (groups.2.1.map key).prod
  let B₃ := S * (groups.2.2.map key).prod
  let U := A * x ^ zeta
  let sigmaMedium := zeta / 2000
  rw [hS]
  change (groups.1 ++ groups.2.1 ++ groups.2.2).Perm (label :: rest) ∧
    B₁ < U * x ^ (-sigmaMedium) ∧ U ^ 2 * B₂ * B₃ ^ 2 < x ^ (1 - 8 * sigmaMedium) ∧
    (N : ℝ) ^ (7 / 32 : ℝ) * U * B₁ * B₂ ^ 5 * B₃ ^ 2 < x ^ (2 - 15 * sigmaMedium) ∧
    U ^ (1 + 2 * (7 / 32 : ℝ)) * B₁ * B₂ ^ (5 - 2 * (7 / 32 : ℝ)) *
      B₃ ^ (2 + 2 * (7 / 32 : ℝ)) < x ^ (2 - 15 * sigmaMedium)
  suffices hbounds : (groups.1 ++ groups.2.1 ++ groups.2.2).Perm (label :: rest) ∧ B₁ ≤ A ∧
      A ^ 2 * B₂ * B₃ ^ 2 ≤ x ^ (1 - 3 * zeta) ∧
      x ^ (7 * (1 + 3 * kappa) / 32) * A * B₁ * B₂ ^ 5 * B₃ ^ 2 ≤ x ^ (2 - 3 * zeta) ∧
      (A * B₃ / B₂) ^ (7 / 16 : ℝ) * A * B₁ * B₂ ^ 5 * B₃ ^ 2 ≤ x ^ (2 - 117 * zeta / 32) by
    obtain ⟨hperm, hleft, hfirstBound, hsecondBound, hthirdBound⟩ := hbounds
    have hB₁ : 0 < B₁ := hpositive _ (fun l hl =>
      hperm.subset (List.mem_append_left _ (List.mem_append_left _ hl)))
    have hB₂ : 0 < B₂ := hpositive _ (fun l hl =>
      hperm.subset (List.mem_append_left _ (List.mem_append_right _ hl)))
    have hB₃ : 0 < B₃ := mul_pos hSpos (hpositive _ (fun l hl =>
      hperm.subset (List.mem_append_right _ hl)))
    have hU : 0 < U := mul_pos hApos (Real.rpow_pos_of_pos hxp _)
    have hlogU : Real.log U = Real.log A + zeta * Real.log x := by
      rw [show U = A * x ^ zeta from rfl,
        Real.log_mul hApos.ne' (Real.rpow_pos_of_pos hxp zeta).ne', Real.log_rpow hxp]
    have hNpower : (N : ℝ) ^ (7 / 32 : ℝ) ≤ x ^ (7 * (1 + 3 * kappa) / 32) := by
      rw [physical_power_eq_local hNp hx]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hq0, hscale])
    refine ⟨hperm, hleft.trans_lt ?_, ?_, ?_, ?_⟩
    · change A < A * x ^ zeta * x ^ (-sigmaMedium)
      rw [mul_assoc, ← Real.rpow_add hxp]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (Real.one_lt_rpow hx (by
        dsimp only [sigmaMedium]; linarith only [hzeta] : 0 < zeta + -sigmaMedium)) hApos
    · have hpower : (x ^ zeta) ^ (2 : ℕ) = x ^ (2 * zeta) := by
        rw [← Real.rpow_mul_natCast hxp.le]; congr 1; norm_num; ring
      calc
        _ = x ^ (2 * zeta) * (A ^ 2 * B₂ * B₃ ^ 2) := by
          rw [← hpower]; dsimp only [U]; ring
        _ ≤ x ^ (2 * zeta) * x ^ (1 - 3 * zeta) :=
          mul_le_mul_of_nonneg_left hfirstBound (Real.rpow_nonneg hxp.le _)
        _ = x ^ (1 - zeta) := by rw [← Real.rpow_add hxp]; congr 1; ring
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx (by
          dsimp only [sigmaMedium]; linarith only [hzeta])
    · calc
        _ ≤ x ^ (7 * (1 + 3 * kappa) / 32) * U * B₁ * B₂ ^ 5 * B₃ ^ 2 := by gcongr
        _ = x ^ zeta * (x ^ (7 * (1 + 3 * kappa) / 32) * A * B₁ * B₂ ^ 5 * B₃ ^ 2) := by
          dsimp only [U]; ring
        _ ≤ x ^ zeta * x ^ (2 - 3 * zeta) :=
          mul_le_mul_of_nonneg_left hsecondBound (Real.rpow_nonneg hxp.le _)
        _ = x ^ (2 - 2 * zeta) := by rw [← Real.rpow_add hxp]; congr 1; ring
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx (by
          dsimp only [sigmaMedium]; linarith only [hzeta])
    · have hl := (Real.le_rpow_iff_log_le (by positivity : 0 <
          (A * B₃ / B₂) ^ (7 / 16 : ℝ) * A * B₁ * B₂ ^ 5 * B₃ ^ 2) hxp).mp hthirdBound
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hB₁.ne',
        Real.log_mul (by positivity) hApos.ne', Real.log_rpow (by positivity),
        Real.log_div (by positivity) hB₂.ne', Real.log_mul hApos.ne' hB₃.ne'] at hl
      simp only [Real.log_pow] at hl
      apply (Real.lt_rpow_iff_log_lt (by positivity) hxp).mpr
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hB₁.ne',
        Real.log_rpow hU, Real.log_rpow hB₂, Real.log_rpow hB₃, hlogU]
      have hsave := mul_pos hzeta (Real.log_pos hx)
      dsimp only [sigmaMedium]
      nlinarith only [hl, hsave]
  dsimp only [groups, B₁, B₂, B₃]
  rcases hallocate label rest slots hlabels hvalues hmem with hsel | hrep
  · obtain ⟨hC, hperm, ha, hc⟩ := hsel
    change 1 ≤ D / (A * key label) at hC
    simp only [if_pos hC, List.map_singleton, List.prod_singleton]
    let ac := actualTwoCapacityGreedy key A rest
    have hapos : 0 < (ac.1.map key).prod := hpositive _
      (fun l hl => hperm.subset (List.mem_append_left _ (List.mem_append_left _ hl)))
    have hcpos : 0 < (ac.2.map key).prod := hpositive _
      (fun l hl => hperm.subset (List.mem_append_right _ hl))
    have hbpos : 0 < key label := by dsimp only [key]; exact_mod_cast hkeyNat
    have hABC : A * key label * (S * (ac.2.map key).prod) ≤ x ^ (theta - 2 * delta) := by
      rw [← hcap]
      calc
        _ = (A * key label * (ac.2.map key).prod) * S := by ring
        _ ≤ D * S := mul_le_mul_of_nonneg_right
          ((le_div_iff₀' (mul_pos hApos hbpos)).mp hc) hSpos.le
    obtain ⟨h1, h2, h3⟩ := selectedPair_monomials hx hApos hapos hbpos (mul_pos hSpos hcpos)
      hABC hBmin hBmax ha
    exact ⟨hperm, ha,
      h1.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hdelta])),
      h2.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hdelta])),
      h3.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hdelta]))⟩
  · obtain ⟨hC, hDA, hmid, hperm, ha, hb⟩ := hrep
    change D / (A * key label) < 1 at hC
    simp only [if_neg hC.not_ge, List.append_nil, List.map_nil, List.prod_nil, mul_one]
    let ab := actualTwoCapacityGreedy key A (label :: rest)
    have hapos : 0 < (ab.1.map key).prod := hpositive _
      (fun l hl => hperm.subset (List.mem_append_left _ hl))
    have hbpos : 0 < (ab.2.map key).prod := hpositive _
      (fun l hl => hperm.subset (List.mem_append_right _ hl))
    have hAS : A * S ≤ x ^ (1 / 3 - zeta + ell) := by
      rw [Real.rpow_add hxp]
      exact mul_le_mul_of_nonneg_right hAupper hSpos.le
    have hAB : (A * S) * (D / A) = x ^ (theta - 2 * delta) := by
      rw [← hcap]
      field_simp
    obtain ⟨_, h2, h3⟩ := twoFactorRepair_monomials hx
      (by linarith only [hdeltaLe, hzetaSmall, heSmall] : delta ≤ 1 / 12) htheta
      (mul_pos hApos hSpos) (zero_lt_one.trans hDA) (mul_pos hapos hSpos) hbpos hAB
      (hAS.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by
        dsimp only [delta]; linarith only [hellLe, hzeta])))
      (hmid.le.trans hBmax) (mul_le_mul_of_nonneg_right ha hSpos.le) hb
    refine ⟨hperm, ha, ?_, ?_, ?_⟩
    · have hprod := mul_le_mul_of_nonneg_left hb (show 0 ≤ A * S by positivity)
      calc
        _ = (A * S) * ((A * S) * (ab.2.map key).prod) := by ring
        _ ≤ x ^ (1 / 3 - zeta + ell) * x ^ (theta - 2 * delta) :=
          mul_le_mul hAS (hprod.trans_eq hAB) (by positivity) (by positivity)
        _ = x ^ (1 / 3 - zeta + ell + (theta - 2 * delta)) := (Real.rpow_add hxp _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le (by
          dsimp only [delta]; linarith only [htheta, hellLe, hzetaSmall, heSmall])
    · have hbound : 2 - 4 * delta ≤ 2 - 3 * zeta := by linarith only [hdelta]
      calc
        _ = x ^ (7 * (1 + 3 * kappa) / 32) * (A * S) * ((ab.1.map key).prod * S) *
              (ab.2.map key).prod ^ 5 := by dsimp only [ab, key]; ring
        _ ≤ _ := h2.trans (Real.rpow_le_rpow_of_exponent_le hx.le hbound)
    · have hbound : 2 - 39 * delta / 8 ≤ 2 - 117 * zeta / 32 := by linarith only [hdelta]
      calc
        _ = (A * S / (ab.2.map key).prod) ^ (7 / 16 : ℝ) * (A * S) *
              ((ab.1.map key).prod * S) * (ab.2.map key).prod ^ 5 := by
          dsimp only [ab, key]
          ring
        _ ≤ _ := h3.trans (Real.rpow_le_rpow_of_exponent_le hx.le hbound)

end
end ImbalancedChen.P5U6CausalLevelGeometry
