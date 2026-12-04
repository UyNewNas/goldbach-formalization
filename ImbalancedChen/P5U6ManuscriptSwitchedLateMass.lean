import ImbalancedChen.P5U6ManuscriptSwitchedTripleMean
import ImbalancedChen.Part3BrunWeights
import MathlibNt.SieveTheory.Arithmetic.PrimeReciprocalLogScale

/-! The six later original switched boxes with their exact bulk factorials
and the two retained unit-cofactor faces. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve LiLiuPrereqBuchstab
open scoped Classical BigOperators Topology
open MathlibNt.SieveTheory.PrimeReciprocalLogScale
open P2EnhancedTwentyOneManuscriptWords (manuscriptBox edge manuscriptTuples)
open P2EnhancedTwentyOneSameQWeighted (cutoff Theta Theta_pos)
open P2SeedOmegaLiteralFibre (a1 a2 a3 b phi2 phi3)
open P2SeedOmegaLiteralFunctional (l12 l23 l3b)

private theorem exists_closed_power_band_upper {u v : ℝ} (hu : 0 < u) (huv : u < v)
    {epsilon : ℝ} (heps : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ U : ℝ, T ≤ U →
      (∑ p ∈ primesIcc (U ^ u) (U ^ v), 1 / (p : ℝ)) ≤ Real.log (v / u) + epsilon := by
  let F (d : ℝ) := Real.log ((v + d) / (u - d))
  have hF : ContinuousAt F 0 := by
    unfold F
    fun_prop (disch := simp [hu.ne', (hu.trans huv).ne'])
  obtain ⟨d, hd, hnear⟩ := Metric.continuousAt_iff.mp hF (epsilon / 2) (half_pos heps)
  let e := min (u / 2) (d / 2)
  have he : 0 < e := lt_min (half_pos hu) (half_pos hd)
  have hue : 0 < u - e := by
    have := min_le_left (u / 2) (d / 2)
    linarith only [this, hu]
  have hbounds : F e ≤ Real.log (v / u) + epsilon / 2 := by
    have hh := hnear (x := e) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos he]
      exact (min_le_right _ _).trans_lt (half_lt_self hd))
    rw [Real.dist_eq, show F 0 = Real.log (v / u) by simp [F]] at hh
    linarith only [(abs_lt.mp hh).2]
  obtain ⟨M, hM⟩ := exists_abs_primeReciprocalLogInterval_sub_lt hue
    (show u - e < v + e by linarith only [huv, he]) (half_pos heps)
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hpow.eventually (eventually_ge_atTop ((2 : ℝ) ^ v)))
  let R := max 2 (max M K)
  have hR : (2 : ℝ) ≤ R := by exact_mod_cast le_max_left 2 (max M K)
  refine ⟨2 * (R : ℝ), by linarith only [hR], ?_⟩
  intro U hU
  have hU1 : 1 < U := by linarith only [hU, hR]
  let n := dyadicFloor U
  obtain ⟨hnU, hUn⟩ := dyadicFloor_bounds hU1
  have hRn : R ≤ n := by exact_mod_cast (show (R : ℝ) ≤ n by linarith only [hU, hUn])
  have hn1 : (1 : ℝ) < n := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    (hR.trans (by exact_mod_cast hRn))
  have hupper : U ^ v ≤ (n : ℝ) ^ (v + e) := calc
    _ ≤ (2 * (n : ℝ)) ^ v := Real.rpow_le_rpow (zero_lt_one.trans hU1).le hUn.le (hu.trans huv).le
    _ = (2 : ℝ) ^ v * (n : ℝ) ^ v := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ (n : ℝ) ^ e * (n : ℝ) ^ v := mul_le_mul_of_nonneg_right
      (hK _ ((le_max_right M K).trans ((le_max_right 2 _).trans hRn))) (by positivity)
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans hn1), add_comm e v]
  have hlower : (n : ℝ) ^ (u - e) < U ^ u :=
    (Real.rpow_lt_rpow_of_exponent_lt hn1 (sub_lt_self _ he)).trans_le
      (Real.rpow_le_rpow (by positivity) hnU hu.le)
  have hM' := hM n ((le_max_left M K).trans ((le_max_right 2 _).trans hRn))
  calc
    _ ≤ primeReciprocalLogInterval n (u - e) (v + e) := by
      unfold primeReciprocalLogInterval
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      obtain ⟨hpP, hpL, hpU⟩ := (mem_primesIcc (by positivity)).mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),
        hpP, hlower.trans_le hpL, hpU.trans hupper⟩
      exact (Nat.le_floor_iff (by positivity)).mpr (hpU.trans hupper)
    _ ≤ F e + epsilon / 2 := by
      dsimp only [F]
      linarith only [(abs_lt.mp hM').2]
    _ ≤ _ := by linarith only [hbounds]

private theorem ordered_two_band_mass_le (L : Finset (List ℕ)) (S T : Finset ℕ) (m n : ℕ)
    (hL : ∀ l ∈ L, l.length = m + n ∧ l.Pairwise (· < ·) ∧
      (∀ p ∈ l.take m, p ∈ S) ∧ (∀ p ∈ l.drop m, p ∈ T)) :
    (∑ l ∈ L, 1 / (l.prod : ℝ)) ≤
      ((∑ p ∈ S, 1 / (p : ℝ)) ^ m / m.factorial) *
        ((∑ p ∈ T, 1 / (p : ℝ)) ^ n / n.factorial) := by
  let f (l : List ℕ) := ((l.take m).toFinset, (l.drop m).toFinset)
  let A := S.powersetCard m
  let B := T.powersetCard n
  let w (p : ℕ) := 1 / (p : ℝ)
  let W (p : Finset ℕ) := ∏ q ∈ p, w q
  have hsort1 (l : List ℕ) (hl : l ∈ L) := ((hL l hl).2.1).sublist (List.take_sublist m l)
  have hsort2 (l : List ℕ) (hl : l ∈ L) := ((hL l hl).2.1).sublist (List.drop_sublist m l)
  have hn1 (l : List ℕ) (hl : l ∈ L) : (l.take m).Nodup := (hsort1 l hl).imp Nat.ne_of_lt
  have hn2 (l : List ℕ) (hl : l ∈ L) : (l.drop m).Nodup := (hsort2 l hl).imp Nat.ne_of_lt
  have hsub : L.image f ⊆ A ×ˢ B := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hlen, _, hS, hT⟩ := hL l hl
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun p hp => hS p (List.mem_toFinset.mp hp), ?_⟩,
      Finset.mem_powersetCard.mpr ⟨fun p hp => hT p (List.mem_toFinset.mp hp), ?_⟩⟩
    · rw [List.toFinset_card_of_nodup (hn1 l hl), List.length_take, hlen, min_eq_left (by omega)]
    · rw [List.toFinset_card_of_nodup (hn2 l hl), List.length_drop, hlen, Nat.add_sub_cancel_left]
  have hkey {l l' : List ℕ} (hl : l.Nodup) (hl' : l'.Nodup)
      (hs : l.Pairwise (· < ·)) (hs' : l'.Pairwise (· < ·))
      (hh : l.toFinset = l'.toFinset) : l = l' := by
    have hp : l.Perm l' := by
      exact List.perm_of_nodup_nodup_toFinset_eq hl hl' hh
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ hx hy => (Nat.lt_asymm hx hy).elim) hs hs' hp
  have hinj (l : List ℕ) (hl : l ∈ L) (l' : List ℕ) (hl' : l' ∈ L) (h : f l = f l') : l = l' := by
    have h1 := hkey (hn1 l hl) (hn1 l' hl') (hsort1 l hl) (hsort1 l' hl') (congrArg Prod.fst h)
    have h2 := hkey (hn2 l hl) (hn2 l' hl') (hsort2 l hl) (hsort2 l' hl') (congrArg Prod.snd h)
    rw [← List.take_append_drop m l, ← List.take_append_drop m l', h1, h2]
  have hW (l : List ℕ) (h : l.Nodup) : W l.toFinset = 1 / (l.prod : ℝ) := by
    rw [show W l.toFinset = (l.map w).prod from List.prod_toFinset w h]
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.prod_cons, ih h.2, List.prod_cons, Nat.cast_mul]
      exact one_div_mul_one_div _ _
  calc
    _ = ∑ y ∈ L.image f, W y.1 * W y.2 := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro l hl
      change 1 / (l.prod : ℝ) = W (l.take m).toFinset * W (l.drop m).toFinset
      rw [hW _ (hn1 l hl), hW _ (hn2 l hl), one_div_mul_one_div, ← Nat.cast_mul,
        ← List.prod_append, List.take_append_drop]
    _ ≤ ∑ y ∈ A ×ˢ B, W y.1 * W y.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by
        dsimp only [W, w]
        positivity)
    _ = (∑ x ∈ A, W x) * (∑ y ∈ B, W y) := by rw [Finset.sum_product, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul
      (Part3.sum_powersetCard_product_le_pow_div_factorial _ _ (fun _ _ => by positivity) _)
      (Part3.sum_powersetCard_product_le_pow_div_factorial _ _ (fun _ _ => by positivity) _)
      (by dsimp only [W, w]; positivity) (by positivity)

private def lateRank (j : Fin 6) : ℕ := ![4, 4, 4, 4, 5, 6] j

private def lateLowCount (j : Fin 6) : ℕ := ![4, 3, 2, 1, 1, 0] j

private def lateLowStart (j : Fin 6) : ℝ := if j.val = 3 then a1 else a2

private def lateLowEnd (j : Fin 6) : ℝ := if j.val = 3 then a2 else a3

private def lateCutoffFloor (j : Fin 6) : ℝ := if j.val < 2 then a2 else a3

private theorem switch_late_slot_bounds {Q : ℝ} {B : ℕ} (j : Fin 6)
    (hU : 0 ≤ Q / (B : ℝ)) {l : List ℕ}
    (hl : l ∈ manuscriptTuples (cutoff Q B (227 / 50)) (cutoff Q B (353 / 100))
      (cutoff Q B (29 / 10)) (cutoff Q B (61 / 25)) (cutoff Q B (11 / 5)) (16 + j.val)) :
    let U := Q / (B : ℝ)
    l.length = lateRank j ∧ l.Pairwise (· < ·) ∧
      (∀ p ∈ l.take (lateLowCount j), p ∈ primesIcc (U ^ lateLowStart j) (U ^ lateLowEnd j)) ∧
      (∀ p ∈ l.drop (lateLowCount j), p ∈ primesIcc (U ^ a3) (U ^ b)) ∧
      U ^ lateCutoffFloor j ≤ (l.getD (l.length - 2) 0 : ℝ) := by
  dsimp only
  let U := Q / (B : ℝ)
  obtain ⟨hlen, hsort, hprime⟩ := manuscript_switch_tuple_mem hl
  have hlen' : l.length = lateRank j := by
    rw [hlen]
    fin_cases j <;> decide
  have hbands := (Finset.mem_filter.mp hl).2
  have hs (k : ℕ) (hk : k < l.length) :
      U ^ (if k < lateLowCount j then lateLowStart j else a3) ≤ (l[k] : ℝ) ∧
        (l[k] : ℝ) ≤ U ^ (if k < lateLowCount j then lateLowEnd j else b) := by
    have hk' : k < (manuscriptBox (16 + j.val)).length := hlen ▸ hk
    have h := hbands.get hk hk'
    rw [if_neg (show ¬16 + j.val ≤ 8 by omega)] at h
    have hkJ : k < lateRank j := hlen' ▸ hk
    fin_cases j
    all_goals
      first | change k < 4 at hkJ | change k < 5 at hkJ | change k < 6 at hkJ
      interval_cases k <;>
      norm_num [manuscriptBox, edge, cutoff, U, lateLowCount, lateLowStart, lateLowEnd,
        a1, a2, a3, b, Matrix.cons_val_succ] at h ⊢ <;> exact h
  refine ⟨hlen', hsort, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk' : k < l.length := by
      rw [List.length_take] at hk
      omega
    have hk'' : k < lateLowCount j := by
      rw [List.length_take] at hk
      omega
    have hh := hs k hk'
    rw [if_pos hk'', if_pos hk''] at hh
    rw [List.getElem_take]
    exact (mem_primesIcc (Real.rpow_nonneg hU _)).mpr ⟨(hprime _ (List.getElem_mem hk')).1, hh⟩
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk' : lateLowCount j + k < l.length := by
      rw [List.length_drop] at hk
      omega
    have hh := hs (lateLowCount j + k) hk'
    simp only [show ¬ lateLowCount j + k < lateLowCount j by omega, if_false] at hh
    rw [List.getElem_drop]
    exact (mem_primesIcc (Real.rpow_nonneg hU _)).mpr ⟨(hprime _ (List.getElem_mem hk')).1, hh⟩
  · have hk : l.length - 2 < l.length := by
      rw [hlen']
      fin_cases j <;> decide
    rw [List.getD_eq_getElem _ _ hk]
    have hh := (hs _ hk).1
    have he : (if l.length - 2 < lateLowCount j then lateLowStart j else a3) = lateCutoffFloor j := by
      rw [hlen']
      fin_cases j <;> rfl
    rwa [he] at hh


private theorem late_slot_bounds {N q : ℕ} {t : ℕ × ℕ} (j : Fin 6)
    {l : List ℕ} (hl : l ∈ manuscriptWSeedSwitchTuples N t q (16 + j.val)) :
    let U := manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)
    l.length = lateRank j ∧ l.Pairwise (· < ·) ∧
      (∀ p ∈ l.take (lateLowCount j), p ∈ primesIcc (U ^ lateLowStart j) (U ^ lateLowEnd j)) ∧
      (∀ p ∈ l.drop (lateLowCount j), p ∈ primesIcc (U ^ a3) (U ^ b)) ∧
      U ^ lateCutoffFloor j ≤ (l.getD (l.length - 2) 0 : ℝ) :=
  switch_late_slot_bounds j (div_nonneg (by unfold manuscriptPrimeLevel; positivity) (Nat.cast_nonneg _)) hl


/-- The six bulk coefficients in the frozen switched-mass budget.
The last two coefficients here account for the nonunit cofactors. -/
def manuscriptWSeedSwitchLateBulkMass (j : Fin 6) : ℝ :=
  ![phi2 * l23 ^ 4 / 24, phi2 * l23 ^ 3 * l3b / 6,
    phi3 * l23 ^ 2 * l3b ^ 2 / 4, phi3 * l12 * l3b ^ 3 / 6,
    phi3 * l23 * l3b ^ 4 / 24, phi3 * l3b ^ 6 / 720] j

/-- The frozen entries for the final two boxes include their unit faces. -/
theorem switchedMass_eq_late_bulk_add_unit (j : Fin 6) :
    P2SeedOmegaLiteralFunctional.switchedMass ⟨7 + j.val, by omega⟩ =
      manuscriptWSeedSwitchLateBulkMass j +
        (if j.val = 4 then phi2 * l3b ^ 4 / 24 else if j.val = 5 then phi3 * l3b ^ 5 / 120 else 0) := by
  fin_cases j <;>
    norm_num [P2SeedOmegaLiteralFunctional.switchedMass, manuscriptWSeedSwitchLateBulkMass,
      Matrix.cons_val_succ]

private def lateReciprocalMass (j : Fin 6) (r : ℝ) : ℝ :=
  let m := lateLowCount j
  let n := lateRank j - m
  ((Real.log (lateLowEnd j / lateLowStart j) + r) ^ m / m.factorial) *
    ((Real.log (b / a3) + r) ^ n / n.factorial)

private theorem lateBulkMass_eq (j : Fin 6) :
    (lateCutoffFloor j)⁻¹ * lateReciprocalMass j 0 = manuscriptWSeedSwitchLateBulkMass j := by
  fin_cases j <;>
    norm_num [lateReciprocalMass, lateCutoffFloor, lateRank, lateLowCount, lateLowStart, lateLowEnd,
      manuscriptWSeedSwitchLateBulkMass, l12, l23, l3b, a1, a2, a3, b, phi2, phi3,
      P2SeedOmegaLiteralFibre.phi1, P2SeedOmegaLiteralFibre.s,
      Matrix.cons_val_succ, Nat.factorial] <;> ring

private theorem late_reciprocal_mass_le {Q : ℝ} {B : ℕ} (j : Fin 6) (r : ℝ)
    (hU : 0 ≤ Q / (B : ℝ)) (L : Finset (List ℕ))
    (hL : L ⊆ manuscriptTuples (cutoff Q B (227 / 50)) (cutoff Q B (353 / 100))
      (cutoff Q B (29 / 10)) (cutoff Q B (61 / 25)) (cutoff Q B (11 / 5)) (16 + j.val))
    (h : let U := Q / (B : ℝ)
      (∑ p ∈ primesIcc (U ^ lateLowStart j) (U ^ lateLowEnd j), 1 / (p : ℝ)) ≤
        Real.log (lateLowEnd j / lateLowStart j) + r ∧
      (∑ p ∈ primesIcc (U ^ a3) (U ^ b), 1 / (p : ℝ)) ≤ Real.log (b / a3) + r) :
    (∑ l ∈ L, 1 / (l.prod : ℝ)) ≤ lateReciprocalMass j r := by
  let U := Q / (B : ℝ)
  let S := primesIcc (U ^ lateLowStart j) (U ^ lateLowEnd j)
  let T := primesIcc (U ^ a3) (U ^ b)
  let m := lateLowCount j
  let n := lateRank j - m
  have hmn : m + n = lateRank j := by fin_cases j <;> decide
  refine (ordered_two_band_mass_le _ S T m n (fun l hl => ?_)).trans ?_
  · obtain ⟨hlen, hs, hS, hT, _⟩ := switch_late_slot_bounds j hU (hL hl)
    exact ⟨hlen.trans hmn.symm, hs, hS, hT⟩
  · let A := ∑ p ∈ S, 1 / (p : ℝ)
    let B := ∑ p ∈ T, 1 / (p : ℝ)
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hA' := hA.trans h.1
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hA h.1 _) (by positivity))
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hB h.2 _) (by positivity))
      (div_nonneg (pow_nonneg hB _) (by positivity))
      (div_nonneg (pow_nonneg hA' _) (by positivity))

private theorem late_bulk_atom_le {N B : ℕ} {Q : ℝ} (j : Fin 6) {l : List ℕ}
    (hl : l ∈ manuscriptTuples (cutoff Q B (227 / 50)) (cutoff Q B (353 / 100))
      (cutoff Q B (29 / 10)) (cutoff Q B (61 / 25)) (cutoff Q B (11 / 5)) (16 + j.val))
    {r : ℝ} (hr : 0 < r) (mass : ℝ)
    (hU : 1 < Q / (B : ℝ))
    (hrough : let X := (N : ℝ) / ((B * l.prod : ℕ) : ℝ)
      let z := (l.getD (l.length - 2) 0 : ℝ)
      mass ≤
        if z ≤ X then (buchstab (Real.log X / Real.log z) + r) * X / Real.log z else 0) :
    let U := Q / (B : ℝ)
    mass ≤
      (1 + r) * (lateCutoffFloor j)⁻¹ * ((N : ℝ) / B / Real.log U) * (1 / (l.prod : ℝ)) := by
  let U := Q / (B : ℝ)
  let X := (N : ℝ) / ((B * l.prod : ℕ) : ℝ)
  let z := (l.getD (l.length - 2) 0 : ℝ)
  let c := lateCutoffFloor j
  have hc : 0 < c := by dsimp [c, lateCutoffFloor]; split_ifs <;> norm_num [a2, a3]
  have hU0 : 0 < U := zero_lt_one.trans hU
  have hlogU : 0 < Real.log U := Real.log_pos hU
  have hz : U ^ c ≤ z := (switch_late_slot_bounds j hU0.le hl).2.2.2.2
  have hz1 : 1 < z := (Real.one_lt_rpow hU hc).trans_le hz
  have hlogz := Real.log_pos hz1
  have hcz := Real.log_le_log (Real.rpow_pos_of_pos hU0 c) hz
  rw [Real.log_rpow hU0] at hcz
  have hX0 : 0 ≤ X := by dsimp only [X]; positivity
  change _ ≤ if z ≤ X then (buchstab (Real.log X / Real.log z) + r) * X / Real.log z else 0 at hrough
  change _ ≤ (1 + r) * c⁻¹ * ((N : ℝ) / B / Real.log U) * (1 / (l.prod : ℝ))
  by_cases hzx : z ≤ X
  · rw [if_pos hzx] at hrough
    have hω := buchstab_le_one ((one_le_div hlogz).mpr (Real.log_le_log (zero_lt_one.trans hz1) hzx))
    refine hrough.trans ?_
    calc
      _ ≤ ((1 + r) * X) / (c * Real.log U) := by
        apply (div_le_div_iff₀ hlogz (mul_pos hc hlogU)).mpr
        have hωr : buchstab (Real.log X / Real.log z) + r ≤ 1 + r := by linarith only [hω]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hωr hX0) hcz
          (mul_nonneg hc.le hlogU.le)
          (mul_nonneg (by linarith only [hr]) hX0)
      _ = _ := by
        dsimp only [X]
        rw [Nat.cast_mul]
        simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
        ring
  · rw [if_neg hzx] at hrough
    exact hrough.trans (by positivity)

/-- The six original late bulk bounds hold on the same windows of each
parent with the residual floor used by the uniform rough-count estimate. -/
theorem eventually_switch_late_bulk_le_frozen (j : Fin 6) (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q : ℝ) (B : ℕ), 0 < B → 1 < Q / (B : ℝ) →
      (N : ℝ) ^ a ≤ Q / (B : ℝ) →
      let z := cutoff Q B
      ∀ L : Finset (List ℕ), L ⊆ manuscriptTuples (z (227 / 50)) (z (353 / 100))
        (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) (16 + j.val) →
        (wuSingularSeries N / Real.log N) * (∑ l ∈ L, switchRoughNonunitCount N B l) ≤
          (manuscriptWSeedSwitchLateBulkMass j / 4 + epsilon) * Theta N Q {B} (fun _ => 1) := by
  let F (r : ℝ) := ((1 + r) * (lateCutoffFloor j)⁻¹ * lateReciprocalMass j r) * ((1 + r) / 4)
  have hF : ContinuousAt F 0 := by unfold F lateReciprocalMass; fun_prop
  obtain ⟨d, hd, hnear⟩ := Metric.continuousAt_iff.mp hF epsilon heps
  let r := d / 2
  have hr : 0 < r := half_pos hd
  have hvalue : F 0 = manuscriptWSeedSwitchLateBulkMass j / 4 := by
    dsimp only [F]
    rw [add_zero, one_mul, lateBulkMass_eq]
    ring
  have hbudget : F r ≤ manuscriptWSeedSwitchLateBulkMass j / 4 + epsilon := by
    have hh := hnear (x := r) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr]
      exact half_lt_self hd)
    rw [Real.dist_eq, hvalue] at hh
    linarith only [(abs_lt.mp hh).2]
  have hlo : 0 < lateLowStart j := by unfold lateLowStart; split_ifs <;> norm_num [a1, a2]
  have hhi : lateLowStart j < lateLowEnd j := by
    unfold lateLowStart lateLowEnd
    split_ifs <;> norm_num [a1, a2, a3]
  have hc : 0 < lateCutoffFloor j := by unfold lateCutoffFloor; split_ifs <;> norm_num [a2, a3]
  obtain ⟨T₁, _, hT₁⟩ := exists_closed_power_band_upper hlo hhi hr
  obtain ⟨T₂, _, hT₂⟩ := exists_closed_power_band_upper
    (by norm_num [a3] : 0 < a3) (by norm_num [a3, b] : a3 < b) hr
  have hT : ∀ᶠ N : ℕ in atTop, max T₁ T₂ ≤ (N : ℝ) ^ a :=
    ((tendsto_rpow_atTop (by norm_num [a] : 0 < a)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hT, eventually_switchRoughNonunitCount_le r hr,
    eventually_corner_parent_scale_le_theta r hr, eventually_ge_atTop (4 : ℕ)]
    with N hT hrough hnorm hN
  intro Q B hB hU hUa z L hL
  let U := Q / (B : ℝ)
  let V := ∑ l ∈ L, 1 / (l.prod : ℝ)
  let scale := (N : ℝ) / B / Real.log U
  let C := wuSingularSeries N / Real.log N
  let theta := Theta N Q {B} (fun _ => 1)
  have hN1 : 1 < N := by omega
  have hTU : max T₁ T₂ ≤ U := hT.trans hUa
  have hj : 16 + j.val ∈ secondFunctionalMotherPrefixIndices := by
    have hj := j.isLt
    simp only [secondFunctionalMotherPrefixIndices, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hVr : V ≤ lateReciprocalMass j r := late_reciprocal_mass_le j r (zero_lt_one.trans hU).le L hL
    ⟨hT₁ U ((le_max_left _ _).trans hTU), hT₂ U ((le_max_right _ _).trans hTU)⟩
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hr1 : 0 ≤ 1 + r := by linarith only [hr]
  have hscale : 0 ≤ scale := div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Real.log_pos hU).le
  have hC : 0 ≤ C := div_nonneg (wuSingularSeries_pos N (by omega)).le
    (Real.log_pos (by exact_mod_cast hN1 : (1 : ℝ) < N)).le
  have htheta : 0 ≤ theta :=
    (Theta_pos hN Q {B} (fun _ => 1)
      (fun p hp => (Finset.mem_singleton.mp hp).symm ▸ hB) (fun _ _ => zero_le_one)
      (fun p hp => (Finset.mem_singleton.mp hp).symm ▸ hU)
      ⟨B, Finset.mem_singleton_self _, zero_lt_one⟩).le
  have hbulk : (∑ l ∈ L, switchRoughNonunitCount N B l) ≤
      (1 + r) * (lateCutoffFloor j)⁻¹ * scale * V := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl => late_bulk_atom_le j (hL hl) hr _ hU (hrough Q B _ hB hUa hj l (hL hl))
  change C * _ ≤ _ * theta
  calc
    _ ≤ C * ((1 + r) * (lateCutoffFloor j)⁻¹ * scale * V) :=
      mul_le_mul_of_nonneg_left hbulk hC
    _ ≤ C * ((1 + r) * (lateCutoffFloor j)⁻¹ * scale * lateReciprocalMass j r) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hVr (mul_nonneg (mul_nonneg hr1 (inv_nonneg.mpr hc.le)) hscale)) hC
    _ = ((1 + r) * (lateCutoffFloor j)⁻¹ * lateReciprocalMass j r) * (C * scale) := by ring
    _ ≤ _ * (((1 + r) / 4) * theta) :=
      mul_le_mul_of_nonneg_left (hnorm B Q hB hU)
        (mul_nonneg (mul_nonneg hr1 (inv_nonneg.mpr hc.le)) (hV.trans hVr))
    _ = F r * theta := by dsimp only [F]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget htheta
/-- The original Gamma16--Gamma21 nonunit cofactors obey the frozen
bulk coefficients uniformly in all retained parent rows. -/
theorem eventually_manuscriptWSeed_switch_late_bulk_le_frozen
    (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop, ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t, ∀ j : Fin 6,
      let B := t.1 * t.2 * q
      (wuSingularSeries N / Real.log N) *
        (∑ l ∈ manuscriptWSeedSwitchTuples N t q (16 + j.val),
          (((manuscriptWSeedSwitchCofactors N t q l).erase 1).card : ℝ)) ≤
      (manuscriptWSeedSwitchLateBulkMass j / 4 + epsilon) *
        Theta N (manuscriptPrimeLevel N t) {B} (fun _ => 1) := by
  have hAll := (eventually_all_finset (Finset.univ : Finset (Fin 6))).mpr (fun j _ =>
    eventually_switch_late_bulk_le_frozen j epsilon heps)
  filter_upwards [hAll, eventually_ge_atTop (4 : ℕ)] with N h hN
  intro E t ht q hq j
  have hN1 : 1 < N := by omega
  obtain ⟨hB, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
  have hUa := (manuscriptWSeed_parent_rough_geometry hN1 ht hq).1.le
  have hC : 0 ≤ wuSingularSeries N / Real.log N :=
    div_nonneg (wuSingularSeries_pos N (by omega)).le
      (Real.log_pos (by exact_mod_cast hN1 : (1 : ℝ) < N)).le
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l _ => ?_)) hC).trans
    (h j (Finset.mem_univ j) _ _ hB hU hUa _ Subset.rfl)
  unfold switchRoughNonunitCount manuscriptWSeedSwitchCofactors manuscriptCleanPositiveCofactors
  exact_mod_cast Finset.card_le_card (Finset.erase_subset_erase 1 (Finset.filter_subset _ _))


private theorem unit_completion_mass_le (L : Finset (List ℕ))
    (rest : List ℕ → List ℕ) (picked : List ℕ → ℕ)
    {U c Z r Y : ℝ} (hU : 1 < U) (hc : 0 < c) (hZ : Z ≤ U ^ c) (hr : 0 < r) (hY : 0 ≤ Y)
    (hprime : ∀ x ≥ Z, primePi x ≤ (1 + r) * x / Real.log x)
    (hdata : ∀ l ∈ L, (picked l).Prime ∧ U ^ c ≤ (picked l : ℝ) ∧
      (picked l : ℝ) ≤ Y / ((rest l).prod : ℝ))
    (hinj : ∀ l ∈ L, ∀ l' ∈ L, rest l = rest l' → picked l = picked l' → l = l') :
    (L.card : ℝ) ≤ (1 + r) * c⁻¹ * (Y / Real.log U) *
      (∑ s ∈ L.image rest, 1 / (s.prod : ℝ)) := by
  have hlogU := Real.log_pos hU
  have hcU := mul_pos hc hlogU
  have hr1 : 0 ≤ 1 + r := by linarith only [hr]
  rw [Finset.card_eq_sum_card_image rest L, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  let X := Y / (s.prod : ℝ)
  let P := L.filter fun l => rest l = s
  obtain ⟨l, hl, heq⟩ := Finset.mem_image.mp hs
  have hlX := (hdata l hl).2.2
  rw [heq] at hlX
  have hX : U ^ c ≤ X := (hdata l hl).2.1.trans hlX
  have hlogX : c * Real.log U ≤ Real.log X := by
    have hU0 := zero_lt_one.trans hU
    simpa only [Real.log_rpow hU0] using Real.log_le_log (Real.rpow_pos_of_pos hU0 c) hX
  have hP : P.card ≤ (Nat.primesLE ⌊X⌋₊).card := by
    apply Finset.card_le_card_of_injOn picked
    · intro p hp
      obtain ⟨hpL, hpRest⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpP, _, hpX⟩ := hdata p hpL
      rw [hpRest] at hpX
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hpX, hpP⟩
    · intro p hp p' hp' heq
      obtain ⟨hpL, hpRest⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpL', hpRest'⟩ := Finset.mem_filter.mp hp'
      exact hinj p hpL p' hpL' (hpRest.trans hpRest'.symm) heq
  rw [Nat.primesLE_card_eq_primeCounting] at hP
  change (P.card : ℝ) ≤ _
  calc
    _ ≤ primePi X := by unfold primePi; exact_mod_cast hP
    _ ≤ (1 + r) * X / Real.log X := hprime X (hZ.trans hX)
    _ ≤ (1 + r) * X / (c * Real.log U) :=
      div_le_div_of_nonneg_left (mul_nonneg hr1 (div_nonneg hY (Nat.cast_nonneg _))) hcU hlogX
    _ = _ := by
      dsimp only [X]
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring

private def unitRest (j : Fin 2) (l : List ℕ) : List ℕ :=
  if j.val = 0 then l.drop 1 else l.dropLast

private def unitPicked (j : Fin 2) (l : List ℕ) : ℕ :=
  if j.val = 0 then l.headD 0 else l.getLastD 0

private def unitFloor (j : Fin 2) : ℝ := if j.val = 0 then a2 else a3

private theorem late_unit_slots {N q : ℕ} {t : ℕ × ℕ} (j : Fin 2) {l : List ℕ}
    (hl : l ∈ manuscriptWSeedSwitchTuples N t q (20 + j.val)) :
    let U := manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)
    let s := unitRest j l
    let p := unitPicked j l
    (if j.val = 0 then p :: s else s ++ [p]) = l ∧
      s.length = 4 + j.val ∧ s.Pairwise (· < ·) ∧
      (∀ x ∈ s, x ∈ primesIcc (U ^ a3) (U ^ b)) ∧
      p.Prime ∧ U ^ unitFloor j ≤ (p : ℝ) := by
  have hU0 : 0 ≤ manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ) :=
    div_nonneg (by unfold manuscriptPrimeLevel; positivity) (Nat.cast_nonneg _)
  fin_cases j
  · have hh := late_slot_bounds (4 : Fin 6) hl
    have hlen : l.length = 5 := hh.1
    cases l with
    | nil => simp at hlen
    | cons p s =>
      change p :: s = p :: s ∧ s.length = 4 ∧ s.Pairwise (· < ·) ∧ _ ∧ p.Prime ∧ _
      have hp := hh.2.2.1 p (by simp [lateLowCount])
      have hp' := (mem_primesIcc (Real.rpow_nonneg hU0 _)).mp hp
      change s.length + 1 = 5 at hlen
      exact ⟨rfl, by omega, (List.pairwise_cons.mp hh.2.1).2, hh.2.2.2.1, hp'.1, hp'.2.1⟩
  · have hh := late_slot_bounds (5 : Fin 6) hl
    have hlen : l.length = 6 := hh.1
    have hne : l ≠ [] := by intro h; simp [h] at hlen
    have hp : l.getLastD 0 = l.getLast hne := by simp [List.getLast?_eq_some_getLast hne]
    have hmem (p : ℕ) (hp : p ∈ l) := hh.2.2.2.1 p (by simpa [lateLowCount, Matrix.cons_val_succ])
    have hlast := (mem_primesIcc (Real.rpow_nonneg hU0 _)).mp (hmem _ (List.getLast_mem hne))
    change l.dropLast ++ [l.getLastD 0] = l ∧ l.dropLast.length = 5 ∧ l.dropLast.Pairwise (· < ·) ∧
      _ ∧ (l.getLastD 0).Prime ∧ _
    refine ⟨?_, by simp [hlen], hh.2.1.sublist l.dropLast_sublist,
      fun p h => hmem p (l.dropLast_sublist.subset h), hp.symm ▸ hlast.1, ?_⟩
    · rw [hp, List.dropLast_append_getLast hne]
    · change _ ^ a3 ≤ (l.getLastD 0 : ℝ)
      rw [hp]
      exact hlast.2.1

private theorem high_unit_list_mass_le {N q : ℕ} {t : ℕ × ℕ} (j : Fin 2) {Z r : ℝ}
    (hr : 0 < r) (hprime : ∀ x ≥ Z, primePi x ≤ (1 + r) * x / Real.log x)
    (hB : 0 < t.1 * t.2 * q)
    (hU : 1 < manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ))
    (hZ : Z ≤ (manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)) ^ unitFloor j)
    (hband : let U := manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)
      (∑ p ∈ primesIcc (U ^ a3) (U ^ b), 1 / (p : ℝ)) ≤ l3b + r) :
    let B := t.1 * t.2 * q
    let U := manuscriptPrimeLevel N t / (B : ℝ)
    let L := (manuscriptWSeedSwitchTuples N t q (20 + j.val)).filter
      (fun l => 1 ∈ manuscriptWSeedSwitchCofactors N t q l)
    (L.card : ℝ) ≤ (1 + r) * (unitFloor j)⁻¹ * ((N : ℝ) / B / Real.log U) *
      ((l3b + r) ^ (4 + j.val) / (4 + j.val).factorial) := by
  let B := t.1 * t.2 * q
  let U := manuscriptPrimeLevel N t / (B : ℝ)
  let L := (manuscriptWSeedSwitchTuples N t q (20 + j.val)).filter
    (fun l => 1 ∈ manuscriptWSeedSwitchCofactors N t q l)
  let c := unitFloor j
  let F := (1 + r) * c⁻¹ * ((N : ℝ) / B / Real.log U)
  let S := primesIcc (U ^ a3) (U ^ b)
  let n := 4 + j.val
  have hc : 0 < c := by dsimp [c, unitFloor]; split_ifs <;> norm_num [a2, a3]
  have hF : 0 ≤ F := by
    exact mul_nonneg (mul_nonneg (by linarith only [hr]) (inv_nonneg.mpr hc.le))
      (div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_pos hU).le)
  have hprod (l : List ℕ) (hl : l ∈ L) : l.prod = unitPicked j l * (unitRest j l).prod := by
    have hh := (late_unit_slots j (Finset.mem_filter.mp hl).1).1
    calc
      _ = (if j.val = 0 then unitPicked j l :: unitRest j l else unitRest j l ++ [unitPicked j l]).prod :=
        congrArg List.prod hh.symm
      _ = _ := by split_ifs <;> simp [List.prod_append, mul_comm]
  have hdata (l : List ℕ) (hl : l ∈ L) : (unitPicked j l).Prime ∧ U ^ c ≤ (unitPicked j l : ℝ) ∧
      (unitPicked j l : ℝ) ≤ ((N : ℝ) / B) / ((unitRest j l).prod : ℝ) := by
    obtain ⟨hL, hunit⟩ := Finset.mem_filter.mp hl
    have hprimeL := (manuscriptWSeed_switch_tuple_mem hL).2.2
    have hl0 : 0 < l.prod := List.prod_pos (fun p hp => (hprimeL p hp).1.pos)
    have hsize := (manuscriptWSeed_switch_unit_mem (Nat.mul_pos hB hl0)).mp hunit |>.1
    obtain ⟨_, _, _, _, hpp, hpU⟩ := late_unit_slots j hL
    have hR : (0 : ℝ) < (unitRest j l).prod := by
      have hsub : List.Sublist (unitRest j l) l := by
        unfold unitRest
        split_ifs
        · exact List.drop_sublist ..
        · exact l.dropLast_sublist
      exact_mod_cast List.prod_pos (fun p hp => (hprimeL p (hsub.subset hp)).1.pos)
    refine ⟨hpp, hpU, (le_div_iff₀ hR).mpr ((le_div_iff₀ (by exact_mod_cast hB)).mpr ?_)⟩
    rw [hprod l hl] at hsize
    calc
      _ = ((B * (unitPicked j l * (unitRest j l).prod) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (N : ℝ) := by exact_mod_cast hsize.le
  have hinj (l : List ℕ) (hl : l ∈ L) (l' : List ℕ) (hl' : l' ∈ L)
      (hs : unitRest j l = unitRest j l') (hp : unitPicked j l = unitPicked j l') : l = l' := by
    have h₁ := (late_unit_slots j (Finset.mem_filter.mp hl).1).1
    have h₂ := (late_unit_slots j (Finset.mem_filter.mp hl').1).1
    rw [hs, hp, h₂] at h₁
    exact h₁.symm
  have hmass := unit_completion_mass_le L (unitRest j) (unitPicked j) hU hc hZ hr (by positivity)
    hprime hdata hinj
  have hrecip : (∑ s ∈ L.image (unitRest j), 1 / (s.prod : ℝ)) ≤
      (∑ p ∈ S, 1 / (p : ℝ)) ^ n / n.factorial := by
    have hh := ordered_two_band_mass_le (L.image (unitRest j)) ∅ S 0 n (by
      intro s hs
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨_, hn, hsort, hmem, _, _⟩ := late_unit_slots j (Finset.mem_filter.mp hl).1
      simpa using ⟨hn, hsort, hmem⟩)
    simpa using hh
  change (L.card : ℝ) ≤ F * _
  refine hmass.trans (mul_le_mul_of_nonneg_left (hrecip.trans ?_) hF)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hband _) (by positivity)

/-- The actual unit-cofactor faces of Gamma20 and Gamma21 have the two
frozen prime-completion coefficients. -/
theorem eventually_manuscriptWSeed_switch_high_unit_le_frozen
    (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop, ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t, ∀ j : Fin 2,
      let B := t.1 * t.2 * q
      let L := (manuscriptWSeedSwitchTuples N t q (20 + j.val)).filter
        (fun l => 1 ∈ manuscriptWSeedSwitchCofactors N t q l)
      (wuSingularSeries N / Real.log N) * (L.card : ℝ) ≤
        ((if j.val = 0 then phi2 * l3b ^ 4 / 24 else phi3 * l3b ^ 5 / 120) / 4 + epsilon) *
          Theta N (manuscriptPrimeLevel N t) {B} (fun _ => 1) := by
  have hper (j : Fin 2) :
      ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop, ∀ t ∈ manuscriptRows N E,
        ∀ q ∈ manuscriptWSeedPrimes N t,
        let B := t.1 * t.2 * q
        let L := (manuscriptWSeedSwitchTuples N t q (20 + j.val)).filter
          (fun l => 1 ∈ manuscriptWSeedSwitchCofactors N t q l)
        (wuSingularSeries N / Real.log N) * (L.card : ℝ) ≤
          ((if j.val = 0 then phi2 * l3b ^ 4 / 24 else phi3 * l3b ^ 5 / 120) / 4 + epsilon) *
            Theta N (manuscriptPrimeLevel N t) {B} (fun _ => 1) := by
    let c := unitFloor j
    let n := 4 + j.val
    let J := if j.val = 0 then phi2 * l3b ^ 4 / 24 else phi3 * l3b ^ 5 / 120
    let F (r : ℝ) := ((1 + r) * c⁻¹ * ((l3b + r) ^ n / n.factorial)) * ((1 + r) / 4)
    have hF : ContinuousAt F 0 := by unfold F; fun_prop
    obtain ⟨d, hd, hnear⟩ := Metric.continuousAt_iff.mp hF epsilon heps
    let r := d / 2
    have hr : 0 < r := half_pos hd
    have hvalue : F 0 = J / 4 := by
      fin_cases j <;> norm_num [F, J, c, n, unitFloor, a2, a3, phi2, phi3, Nat.factorial] <;> ring
    have hbudget : F r ≤ J / 4 + epsilon := by
      have hh := hnear (x := r) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr]
        exact half_lt_self hd)
      rw [Real.dist_eq, hvalue] at hh
      linarith only [(abs_lt.mp hh).2]
    have hc : 0 < c := by dsimp [c, unitFloor]; split_ifs <;> norm_num [a2, a3]
    obtain ⟨Z, _, hprime⟩ := NonunitRoughUniform.exists_primePi_upper hr
    obtain ⟨T, _, hband⟩ := exists_closed_power_band_upper
      (by norm_num [a3] : 0 < a3) (by norm_num [a3, b] : a3 < b) hr
    have ha : 0 < a := by norm_num [a]
    have hT : ∀ᶠ N : ℕ in atTop, T ≤ (N : ℝ) ^ a :=
      ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
    have hZ : ∀ᶠ N : ℕ in atTop, Z ≤ (N : ℝ) ^ (a * c) :=
      ((tendsto_rpow_atTop (mul_pos ha hc)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop _)
    filter_upwards [hT, hZ, eventually_manuscriptWSeed_parent_scale_le_theta r hr,
      eventually_ge_atTop (4 : ℕ)] with N hT hZ hnorm hN
    intro E t ht q hq
    let B := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    let U := Q / (B : ℝ)
    let L := (manuscriptWSeedSwitchTuples N t q (20 + j.val)).filter
      (fun l => 1 ∈ manuscriptWSeedSwitchCofactors N t q l)
    let C := wuSingularSeries N / Real.log N
    let scale := (N : ℝ) / B / Real.log U
    let theta := Theta N Q {B} (fun _ => 1)
    have hN1 : 1 < N := by omega
    obtain ⟨hB, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
    have hUa : (N : ℝ) ^ a ≤ U := (manuscriptWSeed_parent_rough_geometry hN1 ht hq).1.le
    have hZU : Z ≤ U ^ c := hZ.trans (by
      rw [Real.rpow_mul (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) hUa hc.le)
    have hR := hband U (hT.trans hUa)
    have hlog : Real.log (b / a3) = l3b := by norm_num [b, a3, l3b, phi3, P2SeedOmegaLiteralFibre.s]
    rw [hlog] at hR
    have hUcount := high_unit_list_mass_le j hr hprime hB hU hZU hR
    have hR0 : 0 ≤ l3b + r := (show (0 : ℝ) ≤ ∑ p ∈ primesIcc (U ^ a3) (U ^ b), 1 / (p : ℝ)
      by positivity).trans hR
    have hC : 0 ≤ C := div_nonneg (wuSingularSeries_pos N (by omega)).le
      (Real.log_pos (by exact_mod_cast hN1 : (1 : ℝ) < N)).le
    have htheta : 0 ≤ theta :=
      (Theta_pos hN Q {B} (fun _ => 1)
        (fun p hp => (Finset.mem_singleton.mp hp).symm ▸ hB) (fun _ _ => zero_le_one)
        (fun p hp => (Finset.mem_singleton.mp hp).symm ▸ hU)
        ⟨B, Finset.mem_singleton_self _, zero_lt_one⟩).le
    change C * (L.card : ℝ) ≤ (J / 4 + epsilon) * theta
    calc
      _ ≤ C * ((1 + r) * c⁻¹ * scale * ((l3b + r) ^ n / n.factorial)) :=
        mul_le_mul_of_nonneg_left hUcount hC
      _ = ((1 + r) * c⁻¹ * ((l3b + r) ^ n / n.factorial)) * (C * scale) := by ring
      _ ≤ _ * (((1 + r) / 4) * theta) :=
        mul_le_mul_of_nonneg_left (hnorm E t ht q hq) (by positivity)
      _ = F r * theta := by dsimp only [F]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbudget htheta
  have hAll := (eventually_all_finset (Finset.univ : Finset (Fin 2))).mpr (fun j _ => hper j)
  filter_upwards [hAll] with N h
  exact fun E t ht q hq j => h j (Finset.mem_univ j) E t ht q hq

end

end ImbalancedChen.P5U6CausalLevelGeometry
