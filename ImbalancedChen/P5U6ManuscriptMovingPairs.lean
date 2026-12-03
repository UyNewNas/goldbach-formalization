import ImbalancedChen.P5U6ManuscriptPairShort
import ImbalancedChen.P5U6ManuscriptSwitchedProduct
import ImbalancedChen.P5U6ManuscriptCornerGeometry
import ImbalancedChen.P2EnhancedSeedPairD7Integral
import ImbalancedChen.P2EnhancedSeedPairD8Integral

/-! The ordinary upper sieve for Gamma7 and Gamma8 on their actual
open pair domains, with the smaller prime as the original cutoff. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve
open scoped Classical BigOperators
open P2EnhancedTwentyOneManuscriptWords (manuscriptBox manuscriptGamma edge)
open P2EnhancedTwentyOneSameQWeighted (cutoff Theta Theta_pos)
open P2EnhancedTwentyOneTrimError (cleanCount)
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418 (logarithmicIntegral)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne (jr1965F_eq_of_le_three)
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

private theorem moving_pair_slots {N q : ℕ} {t : ℕ × ℕ} (j : Fin 2) {l : List ℕ}
    (hl : l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val)) :
    let z := cutoff (manuscriptPrimeLevel N t) (t.1 * t.2 * q)
    ∃ p r : ℕ, l = [p, r] ∧ p.Prime ∧ r.Prime ∧ p < r ∧ z (227 / 50) < (p : ℝ) ∧
      (if j.val = 0 then (r : ℝ) < z (353 / 100)
       else (p : ℝ) < z (353 / 100) ∧ z (353 / 100) < (r : ℝ) ∧ (r : ℝ) < z (29 / 10)) := by
  obtain ⟨hlen, hord, hp⟩ := manuscriptWSeed_switch_tuple_mem hl
  have hlen' : l.length = 2 := by rw [hlen]; fin_cases j <;> decide
  obtain ⟨p, r, rfl⟩ := List.length_eq_two.mp hlen'
  refine ⟨p, r, rfl, (hp p (by simp)).1, (hp r (by simp)).1, List.pairwise_pair.mp hord, ?_⟩
  have hw := (Finset.mem_filter.mp hl).2
  fin_cases j
  · have hf := hw.get (i := 0) (by simp) (by decide)
    have hs := hw.get (i := 1) (by simp) (by decide)
    exact ⟨hf.1, hs.2⟩
  · have hf := hw.get (i := 0) (by simp) (by decide)
    have hs := hw.get (i := 1) (by simp) (by decide)
    exact ⟨hf.1, hf.2, hs.1, hs.2⟩

/-- The actual tuples lie in the original strict D7 and D8 domains.
The marked pair retains its increasing order and its first-prime cutoff. -/
theorem manuscriptWSeed_moving_pair_mem_domain {N q : ℕ} {t : ℕ × ℕ} (j : Fin 2)
    {l : List ℕ} (hl : l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val))
    (hU : 1 < manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)) :
    let U := manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)
    ∃ p r : ℕ, l = [p, r] ∧ p.Prime ∧ r.Prime ∧ p < r ∧
      pairPointAt U (p, r) ∈ manuscriptWSeedMovingPairDomain j := by
  let U := manuscriptPrimeLevel N t / ((t.1 * t.2 * q : ℕ) : ℝ)
  let z := cutoff (manuscriptPrimeLevel N t) (t.1 * t.2 * q)
  obtain ⟨p, r, rfl, hp, hr, hpr, hpz, hj⟩ := moving_pair_slots j hl
  have hU0 : 0 < U := zero_lt_one.trans hU
  have hlog : 0 < Real.log U := Real.log_pos hU
  have hbelow {s : ℝ} {x : ℕ} (h : z s < (x : ℝ)) :
      1 / s < Real.log (x : ℝ) / Real.log U := by
    apply (lt_div_iff₀ hlog).mpr
    have hh := Real.log_lt_log (Real.rpow_pos_of_pos hU0 (1 / s)) h
    rwa [Real.log_rpow hU0] at hh
  have habove {s : ℝ} {x : ℕ} (hx : x.Prime) (h : (x : ℝ) < z s) :
      Real.log (x : ℝ) / Real.log U < 1 / s := by
    apply (div_lt_iff₀ hlog).mpr
    change (x : ℝ) < U ^ (1 / s) at h
    have hh := Real.log_lt_log (Nat.cast_pos.mpr hx.pos) h
    rwa [Real.log_rpow hU0] at hh
  have hp0 := hbelow hpz
  refine ⟨p, r, rfl, hp, hr, hpr, ?_⟩
  fin_cases j
  · change (![Real.log (p : ℝ) / Real.log U, Real.log (r : ℝ) / Real.log U] : Fin 2 → ℝ) ∈ P2EnhancedSeedPairD7Domain.D7
    rw [P2EnhancedSeedPairD7Domain.D7_dictionary]
    have hpq := Real.log_lt_log (Nat.cast_pos.mpr hp.pos) (by exact_mod_cast hpr : (p : ℝ) < r)
    exact ⟨by simpa [P2EnhancedSeedPairD7Domain.uLo] using hp0, div_lt_div_of_pos_right hpq hlog,
      by simpa [P2EnhancedSeedPairD7Domain.uHi] using habove hr hj⟩
  · change (![Real.log (p : ℝ) / Real.log U, Real.log (r : ℝ) / Real.log U] : Fin 2 → ℝ) ∈ P2EnhancedSeedPairD8Geometry.D8
    rw [P2EnhancedSeedPairD8Geometry.D8_dictionary]
    exact ⟨by simpa [P2EnhancedSeedPairD8Geometry.uLo] using hp0,
      by simpa [P2EnhancedSeedPairD8Geometry.uHi] using habove hp hj.1,
      by simpa [P2EnhancedSeedPairD8Geometry.vLo] using hbelow hj.2.1,
      by simpa [P2EnhancedSeedPairD8Geometry.vHi] using habove hr hj.2.2⟩


/-- The ordinary Rosser upper comparison keeps the full child level and
uses a lower cutoff only when needed to reach argument two. -/
def manuscriptWSeedMovingPairUpperCutoff (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) : ℝ :=
  let d := t.1 * t.2 * q * l.prod
  min (l.getD (l.length - 2) 0 : ℝ)
    ((manuscriptPrimeLevel N t / (d : ℝ)) ^ (1 / 2 : ℝ))

private theorem moving_pair_sieve_geometry {N q : ℕ} {E : ℕ × ℕ → Prop} {t : ℕ × ℕ}
    (hN : 1 < N) (ht : t ∈ manuscriptRows N E) (hq : q ∈ manuscriptWSeedPrimes N t)
    (j : Fin 2) {l : List ℕ} (hl : l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val)) :
    let d := t.1 * t.2 * q * l.prod
    let R := manuscriptPrimeLevel N t / (d : ℝ)
    let z := (l.getD (l.length - 2) 0 : ℝ)
    let y := manuscriptWSeedMovingPairUpperCutoff N t q l
    0 < d ∧ d ≤ N ∧ 1 < R ∧ R ≤ N ∧ (N : ℝ) ^ (a / 20) ≤ y ∧ y ≤ z ∧
      y ≤ N ∧ y ≤ R ∧ 2 ≤ Real.log R / Real.log y ∧ Real.log R / Real.log y ≤ 3 := by
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let U := Q / (B : ℝ)
  obtain ⟨hB, hU, hQN, _, hbase, _⟩ := manuscriptWSeed_comparison_admitted hN ht hq
  obtain ⟨p, r, rfl, hp, hr, hpr, hsmall, hj⟩ := moving_pair_slots j hl
  let D := B * (p * r)
  let R := Q / (D : ℝ)
  let y := min (p : ℝ) (R ^ (1 / 2 : ℝ))
  have hU1 : 1 < U := hU
  have hu := zero_lt_one.trans hU1
  have hNp := zero_lt_one.trans (by exact_mod_cast hN : (1 : ℝ) < N)
  have hlogU := Real.log_pos hU1
  have hlogN := Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < N)
  have hUfloor : a * Real.log N ≤ Real.log U := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hNp _)
      (manuscriptWSeed_parent_rough_geometry hN ht hq).1.le
    rwa [Real.log_rpow hNp] at hh
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr.pos
  have hprR : (p : ℝ) ≤ r := by exact_mod_cast hpr.le
  have hrtop : (r : ℝ) ≤ U ^ (10 / 29 : ℝ) := by
    fin_cases j
    · refine hj.le.trans ?_
      change U ^ (1 / (353 / 100 : ℝ)) ≤ _
      exact Real.rpow_le_rpow_of_exponent_le hU1.le (by norm_num)
    · simpa only [cutoff, U, Q, B, show (1 / (29 / 10 : ℝ)) = 10 / 29 by norm_num] using hj.2.2.le
  have hplo : U ^ (50 / 227 : ℝ) ≤ (p : ℝ) := by
    simpa only [cutoff, U, Q, B, show (1 / (227 / 50 : ℝ)) = 50 / 227 by norm_num] using hsmall.le
  have hplog := Real.log_le_log (Real.rpow_pos_of_pos hu _) hplo
  have hrlog := Real.log_le_log (Real.rpow_pos_of_pos hu _) (hplo.trans hprR)
  have hphi := Real.log_le_log hp0 (hprR.trans hrtop)
  have hrhi := Real.log_le_log hr0 hrtop
  rw [Real.log_rpow hu] at hplog hrlog hphi hrhi
  have hD : 0 < D := Nat.mul_pos hB (Nat.mul_pos hp.pos hr.pos)
  have hRdiv : R = U / (p : ℝ) / (r : ℝ) := by simp only [R, D, U, Nat.cast_mul, div_div, mul_assoc]
  have hR0 : 0 < R := by rw [hRdiv]; exact div_pos (div_pos hu hp0) hr0
  have hRlog : Real.log R = Real.log U - Real.log (p : ℝ) - Real.log (r : ℝ) := by
    rw [hRdiv, Real.log_div (div_pos hu hp0).ne' hr0.ne', Real.log_div hu.ne' hp0.ne']
  have hRlo : (9 / 29 : ℝ) * Real.log U ≤ Real.log R := by
    rw [hRlog]
    linarith only [hphi, hrhi]
  have hRhi : Real.log R ≤ (127 / 227 : ℝ) * Real.log U := by
    rw [hRlog]
    linarith only [hplog, hrlog]
  have hR : 1 < R := (Real.log_pos_iff hR0.le).mp
    ((by positivity : 0 < (9 / 29 : ℝ) * Real.log U).trans_le hRlo)
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hDN : D ≤ N := by
    have hh := (lt_div_iff₀ hD0).mp hR
    rw [one_mul] at hh
    exact_mod_cast hh.le.trans hQN
  have hRN : R ≤ N := P2EnhancedCollisionThetaPayment.residual_level_le_N hD hQN
  have hyp : y ≤ (p : ℝ) := min_le_left _ _
  have hyR : y ≤ R ^ (1 / 2 : ℝ) := min_le_right _ _
  have hyfloor : (N : ℝ) ^ (a / 20) ≤ y := by
    apply le_min
    · exact ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le)
        (by norm_num [a] : a / 20 ≤ a / (227 / 50))).trans hbase).trans hsmall.le
    · apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hNp _)
        (Real.rpow_pos_of_pos hR0 _)).mp
      rw [Real.log_rpow hNp, Real.log_rpow hR0]
      linarith only [hRlo, hUfloor, mul_pos (by norm_num [a] : 0 < a) hlogN]
  have hy1 : 1 < y := (Real.one_lt_rpow (by exact_mod_cast hN) (by norm_num [a])).trans_le hyfloor
  have hlogy := Real.log_pos hy1
  have hpD : p ≤ D := (Nat.le_mul_of_pos_right _ hr.pos).trans (Nat.le_mul_of_pos_left _ hB)
  have hyN : y ≤ (N : ℝ) := hyp.trans (by exact_mod_cast hpD.trans hDN)
  have hy2 : 2 ≤ Real.log R / Real.log y := by
    have hh := Real.log_le_log (zero_lt_one.trans hy1) hyR
    rw [Real.log_rpow hR0] at hh
    exact (le_div_iff₀ hlogy).mpr (by linarith only [hh])
  have hy3 : Real.log R / Real.log y ≤ 3 := by
    apply (div_le_iff₀ hlogy).mpr
    rcases min_cases (p : ℝ) (R ^ (1 / 2 : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩
    · change y = (p : ℝ) at h
      rw [h]
      linarith only [hRhi, hplog, hlogU]
    · change y = R ^ (1 / 2 : ℝ) at h
      rw [h, Real.log_rpow hR0]
      linarith only [Real.log_pos hR]
  simp only [manuscriptWSeedMovingPairUpperCutoff, List.prod_cons, List.prod_nil, mul_one]
  change 0 < D ∧ D ≤ N ∧ 1 < R ∧ R ≤ N ∧ (N : ℝ) ^ (a / 20) ≤ y ∧
    y ≤ (p : ℝ) ∧ y ≤ N ∧ y ≤ R ∧ 2 ≤ Real.log R / Real.log y ∧ Real.log R / Real.log y ≤ 3
  exact ⟨hD, hDN, hR, hRN, hyfloor, hyp, hyN,
    hyR.trans (Real.rpow_le_self_of_one_le hR.le (by norm_num)), hy2, hy3⟩

/-- Each actual Gamma7 or Gamma8 clean count admits the ordinary main
term and the signed native upper error on the complete child modulus. -/
theorem eventually_manuscriptWSeed_moving_pair_upper (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop, ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t, ∀ j : Fin 2,
        ∀ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val),
          let B := t.1 * t.2 * q
          let Q := manuscriptPrimeLevel N t
          let d := B * l.prod
          let R := Q / (d : ℝ)
          let z := (l.getD (l.length - 2) 0 : ℝ)
          let y := manuscriptWSeedMovingPairUpperCutoff N t q l
          cleanCount N B d z ≤ (1 + epsilon) * Theta N Q {d} (fun _ => 1) +
            nativeUpperRemainder N d N y R := by
  obtain ⟨T, _, hden⟩ := nativeUpperDensity_bound (eta := a / 20) (by norm_num [a]) heps
  filter_upwards [eventually_ge_atTop (max 4 T)] with N hN
  intro he E t ht q hq j l hl
  have hN4 := (le_max_left 4 T).trans hN
  have hN1 : 1 < N := by omega
  have hli : 0 ≤ logarithmicIntegral N :=
    (by positivity : (0 : ℝ) ≤ N / (2 * Real.log (N : ℝ))).trans (box_trueLi_lower hN4)
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let d := B * l.prod
  let R := Q / (d : ℝ)
  let z := (l.getD (l.length - 2) 0 : ℝ)
  let y := manuscriptWSeedMovingPairUpperCutoff N t q l
  let s := Real.log R / Real.log y
  obtain ⟨hd, hdN, hR, hRN, hyfloor, hyz, hycap, hyR, hslo, hshi⟩ :=
    moving_pair_sieve_geometry hN1 ht hq j hl
  have hone : wuUpperCoefficient s = 1 := by
    have hs : 0 < s := zero_lt_two.trans_le hslo
    rw [wuUpperCoefficient, jr1965F_eq_of_le_three (show s ≤ 3 from hshi)]
    field_simp [hs.ne', (Real.exp_pos _).ne']
  have hupper := hden N d N ((le_max_right 4 T).trans hN) he hd hdN y R s
    hyfloor hycap hR hRN rfl hslo (hshi.trans (by norm_num))
  rw [hone] at hupper
  change cleanCount N B d z ≤ (1 + epsilon) * Theta N Q {d} (fun _ => 1) +
    nativeUpperRemainder N d N y R
  calc
    _ ≤ logarithmicIntegral N / (Nat.totient d : ℝ) * actualSmallRosserPlusDensity (d * N) N y R +
        nativeUpperRemainder N d N y R := cleanCount_le_nativeUpper N B d N hyz hycap hR hyR
    _ ≤ logarithmicIntegral N / (Nat.totient d : ℝ) *
        ((1 + epsilon) * (4 * wuSingularSeries (d * N) / Real.log R)) + nativeUpperRemainder N d N y R :=
      add_le_add (mul_le_mul_of_nonneg_left hupper (div_nonneg hli (Nat.cast_nonneg _))) le_rfl
    _ = _ := by
      simp only [Theta, Finset.sum_singleton, one_mul, R, div_eq_mul_inv, mul_inv_rev]
      ring


/-- The actual coprime Gamma7 and Gamma8 means are bounded by the two
ordinary integrals in the same original parent Theta units. -/
theorem eventually_manuscriptWSeed_moving_pair_theta_le (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop, ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t, ∀ j : Fin 2,
      let B := t.1 * t.2 * q
      let Q := manuscriptPrimeLevel N t
      (∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val),
        if (B * l.prod).Coprime N then Theta N Q {B * l.prod} (fun _ => 1) else 0) ≤
        (manuscriptWSeedMovingPairIntegral j + epsilon) * Theta N Q {B} (fun _ => 1) := by
  choose T hT hmean using fun j : Fin 2 => exists_manuscriptWSeedMovingPairHarmonic_upper j epsilon heps
  have hTa :
      ∀ᶠ N : ℕ in atTop, ∀ j ∈ (Finset.univ : Finset (Fin 2)), T j ≤ (N : ℝ) ^ a := by
    apply (eventually_all_finset _).mpr
    intro j _
    exact ((tendsto_rpow_atTop (by norm_num [a] : 0 < a)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (T j))
  have hNeta : ∀ᶠ N : ℕ in atTop, (3 : ℝ) ≤ (N : ℝ) ^ (a / (227 / 50)) :=
    ((tendsto_rpow_atTop (by norm_num [a] : 0 < a / (227 / 50))).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [hTa, hNeta, eventually_ge_atTop (4 : ℕ)] with N hTa hNeta hN
  intro E t ht q hq j
  let B := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let U := Q / (B : ℝ)
  let L := (manuscriptWSeedSwitchTuples N t q (7 + j.val)).filter (fun l => (B * l.prod).Coprime N)
  let f (l : List ℕ) : ℕ × ℕ := (l.getD 0 0, l.getD 1 0)
  let P := L.image f
  let H := Theta N Q {B} (fun _ => 1)
  have hN1 : 1 < N := by omega
  obtain ⟨hB, hU, _, _, hfloor, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
  have hTU : T j ≤ U := (hTa j (Finset.mem_univ j)).trans
    (manuscriptWSeed_parent_rough_geometry hN1 ht hq).1.le
  have hword (l : List ℕ) (hl : l ∈ L) : [(f l).1, (f l).2] = l := by
    obtain ⟨p, r, rfl, _⟩ := moving_pair_slots j (Finset.mem_filter.mp hl).1
    rfl
  have hinj : Set.InjOn f (L : Set (List ℕ)) := by
    intro l hl l' hl' h
    rw [← hword l hl, h, hword l' hl']
  have hlocal (p : ℕ × ℕ) (hp : p ∈ P) :
      p.1.Prime ∧ p.2.Prime ∧ pairPointAt U p ∈ manuscriptWSeedMovingPairDomain j ∧
        2 < p.1 ∧ 2 < p.2 ∧ (B * p.1 * p.2).Coprime N := by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hl', hcop⟩ := Finset.mem_filter.mp hl
    obtain ⟨p, r, rfl, hp, hr, hpr, hdom⟩ := manuscriptWSeed_moving_pair_mem_domain j hl' hU
    have hz := ((manuscriptWSeed_switch_tuple_mem hl').2.2 p (by simp)).2
    have hp3 : (3 : ℝ) ≤ p := hNeta.trans (hfloor.trans hz)
    change p.Prime ∧ r.Prime ∧ _ ∧ 2 < p ∧ 2 < r ∧ (B * p * r).Coprime N
    refine ⟨hp, hr, hdom, ?_, ?_, ?_⟩
    · exact_mod_cast (show (2 : ℝ) < p by linarith only [hp3])
    · have hh : 2 < p := by exact_mod_cast (show (2 : ℝ) < p by linarith only [hp3])
      exact hh.trans hpr
    · simpa only [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hcop
  have hH : 0 ≤ H :=
    (Theta_pos hN Q {B} (fun _ => 1)
      (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hB) (fun _ _ => zero_le_one)
      (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hU)
      ⟨B, Finset.mem_singleton_self _, zero_lt_one⟩).le
  have hmean' := hmean j U hTU P (fun p hp =>
    ⟨(hlocal p hp).1, (hlocal p hp).2.1, (hlocal p hp).2.2.1⟩)
  change (∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val),
      if (B * l.prod).Coprime N then _ else _) ≤ _ * H
  rw [← Finset.sum_filter]
  calc
    _ = ∑ p ∈ P, Theta N Q {B * p.1 * p.2} (fun _ => 1) := by
      rw [show P = L.image f by rfl, Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro l hl
      have hprod : B * (f l).1 * (f l).2 = B * l.prod := by
        have hh := congrArg List.prod (hword l hl)
        simp only [List.prod_cons, List.prod_nil, mul_one] at hh
        rw [mul_assoc, hh]
      rw [hprod]
    _ ≤ ∑ p ∈ P, H * ordinaryPairWeight U p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp₁, hp₂, hdom, h₂₁, h₂₂, hcop⟩ := hlocal p hp
      obtain ⟨_, _, h₁, h₂⟩ := manuscriptWSeedMovingPairDomain_bounds hdom
      exact ordinaryPairTheta_le hN hB hU hp₁ hp₂ h₂₁ h₂₂ hcop (by linarith only [h₁, h₂])
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm H]
      exact mul_le_mul_of_nonneg_right hmean' hH


open MeasureTheory Set
open scoped Interval
open P2SeedOmegaLiteralFibre (a0 a1 a2 ordinaryTriangle ordinaryRectangle)

/-- Write the original ordinary pair kernel on an open domain as its
iterated integral over the same fibres. -/
theorem manuscriptWSeed_pair_integral_eq_fibres
    (D : Set (Fin 2 → ℝ)) (lo hi : ℝ → ℝ) {left right : ℝ}
    (hD : MeasurableSet D) (hK : IntegrableOn P2EnhancedSeedPairD6Primitive.pairKernel D)
    (hleft : left ≤ right)
    (hmem : ∀ u v : ℝ, (![u, v] : Fin 2 → ℝ) ∈ D ↔ u ∈ Ioo left right ∧ v ∈ Ioo (lo u) (hi u))
    (horder : ∀ u ∈ Ioo left right, lo u ≤ hi u) :
    (∫ x in D, P2EnhancedSeedPairD6Primitive.pairKernel x) =
      ∫ u in left..right, ∫ v in lo u..hi u, P2SeedOmegaLiteralFibre.pairKernel u v := by
  let F := D.indicator P2EnhancedSeedPairD6Primitive.pairKernel
  have hF : Integrable F := hK.integrable_indicator hD
  have hinner (u : ℝ) : (∫ v : ℝ, F ![u, v]) = (Ioo left right).indicator
      (fun u => ∫ v in Ioo (lo u) (hi u), P2SeedOmegaLiteralFibre.pairKernel u v) u := by
    by_cases hu : u ∈ Ioo left right
    · rw [Set.indicator_of_mem hu, ← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : v ∈ Ioo (lo u) (hi u)
      · dsimp only [F]
        rw [Set.indicator_of_mem ((hmem u v).mpr ⟨hu, hv⟩), Set.indicator_of_mem hv]
        rfl
      · dsimp only [F]
        rw [Set.indicator_of_notMem (fun h => hv ((hmem u v).mp h).2), Set.indicator_of_notMem hv]
    · have hz : (fun v : ℝ => F ![u, v]) = 0 := by
        funext v
        exact Set.indicator_of_notMem (fun h => hu ((hmem u v).mp h).1) _
      rw [hz, Set.indicator_of_notMem hu]
      exact integral_zero _ _
  calc
    _ = ∫ x, F x := (integral_indicator hD).symm
    _ = ∫ u : ℝ, ∫ v : ℝ, F ![u, v] := by
      rw [integral_fin_pair F hF]
      apply integral_congr_ae
      filter_upwards with u
      apply integral_congr_ae
      filter_upwards with v
      rw [integral_fin_zero]
      rfl
    _ = ∫ u in Ioo left right, ∫ v in Ioo (lo u) (hi u), P2SeedOmegaLiteralFibre.pairKernel u v := by
      simp_rw [hinner]
      rw [integral_indicator measurableSet_Ioo]
    _ = ∫ u in left..right, ∫ v in lo u..hi u, P2SeedOmegaLiteralFibre.pairKernel u v := by
      rw [intervalIntegral.integral_of_le hleft,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      have hh := horder u hu
      dsimp only
      rw [intervalIntegral.integral_of_le hh, setIntegral_congr_set Ioo_ae_eq_Ioc]

/-- The open D7 and D8 integrals equal the two ordinary frozen costs.
Only the measure-zero endpoints change when writing the iterated integrals. -/
theorem manuscriptWSeedMovingPairIntegral_eq_frozen (j : Fin 2) :
    manuscriptWSeedMovingPairIntegral j =
      if j.val = 0 then ordinaryTriangle a1 else ordinaryRectangle a1 a2 := by
  let D := manuscriptWSeedMovingPairDomain j
  let lo (u : ℝ) := if j.val = 0 then u else a1
  let hi := if j.val = 0 then a1 else a2
  have hD : MeasurableSet D := by
    fin_cases j
    · exact P2EnhancedSeedPairD7Domain.measurableSet_D7
    · exact P2EnhancedSeedPairD8Geometry.measurableSet_D8
  have hK : IntegrableOn P2EnhancedSeedPairD6Primitive.pairKernel D := by
    fin_cases j
    · exact P2EnhancedSeedPairD7Integral.integrableOn_pairKernel_D7
    · exact P2EnhancedSeedPairD8Integral.integrableOn_pairKernel_D8
  have hmem (u v : ℝ) : (![u, v] : Fin 2 → ℝ) ∈ D ↔ u ∈ Ioo a0 a1 ∧ v ∈ Ioo (lo u) hi := by
    fin_cases j
    · change (![u, v] : Fin 2 → ℝ) ∈ P2EnhancedSeedPairD7Domain.D7 ↔ _
      rw [P2EnhancedSeedPairD7Domain.D7_dictionary]
      norm_num [lo, hi, a0, a1, P2EnhancedSeedPairD7Domain.uLo, P2EnhancedSeedPairD7Domain.uHi,
        Set.mem_Ioo, and_assoc]
      intro _ h₂ h₃
      exact h₂.trans h₃
    · change (![u, v] : Fin 2 → ℝ) ∈ P2EnhancedSeedPairD8Geometry.D8 ↔ _
      rw [P2EnhancedSeedPairD8Geometry.D8_dictionary]
      norm_num [lo, hi, a0, a1, a2, P2EnhancedSeedPairD8Geometry.uLo, P2EnhancedSeedPairD8Geometry.uHi,
        P2EnhancedSeedPairD8Geometry.vLo, P2EnhancedSeedPairD8Geometry.vHi, Set.mem_Ioo, and_assoc]
  have horder (u : ℝ) (hu : u ∈ Ioo a0 a1) : lo u ≤ hi := by
    fin_cases j
    · exact hu.2.le
    · norm_num [lo, hi, a1, a2]
  calc
    _ = ∫ u in a0..a1, ∫ v in lo u..hi, P2SeedOmegaLiteralFibre.pairKernel u v :=
      manuscriptWSeed_pair_integral_eq_fibres D lo (fun _ => hi) hD hK
        (by norm_num [a0, a1]) hmem horder
    _ = _ := by fin_cases j <;> rfl

private theorem eventually_moving_pair_centre_paid (delta : ℝ) (hdelta : 0 < delta) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, ∑ j : Fin 2,
        ∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val),
          let B := t.1 * t.2 * q
          let d := B * l.prod
          if ¬ d.Coprime N then cleanCount N B d (l.getD (l.length - 2) 0 : ℝ) else 0) ≤
        delta * singularNormalization N := by
  let R := Finset.range (⌊(a / (227 / 50))⁻¹⌋₊ + 1)
  let C : ℝ := ∑ k ∈ R, (k ^ k : ℕ)
  let A := 2 * C / Real.log 2
  have hpower := eventually_powerLog_le_singularNormalization A 0 1 (by norm_num) delta hdelta
  filter_upwards [hpower, eventually_ge_atTop (4 : ℕ)] with N hpower hN
  intro he E
  have hN1 : 1 < N := by omega
  let M := N.primeFactors.image (fun p => N - p)
  let F (m : ℕ) : ℝ := if m ∈ M then 1 else 0
  have hFn (m : ℕ) : 0 ≤ F m := by unfold F; split_ifs <;> norm_num
  have hcount (i k : ℕ) :
      (∑ w ∈ Part3.labelledPrimeTuples k N,
        manuscriptWSeedSwitchRankWeight N E i k w * F (Part3.labelledProduct w)) ≤
        ((k ^ k : ℕ) : ℝ) * (M.card : ℝ) := by
    let S := (Part3.labelledPrimeTuples k N).filter (fun w => Part3.labelledProduct w ∈ M)
    have hS := manuscriptCorner_labelled_card_le_of_product_mem S (Finset.filter_subset _ _) M
      (fun w hw => (Finset.mem_filter.mp hw).2)
    simp only [F, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    calc
      _ ≤ ∑ _w ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro w _
        unfold manuscriptWSeedSwitchRankWeight
        split_ifs <;> norm_num
      _ = (S.card : ℝ) := by simp
      _ ≤ _ := by rw [mul_comm]; exact_mod_cast hS
  have hlocal (t : ℕ × ℕ) (ht : t ∈ manuscriptRows N E) (q : ℕ) (hq : q ∈ manuscriptWSeedPrimes N t)
      (j : Fin 2) (l : List ℕ) (hl : l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val)) :
      let B := t.1 * t.2 * q
      let d := B * l.prod
      (if ¬ d.Coprime N then cleanCount N B d (l.getD (l.length - 2) 0 : ℝ) else 0) ≤
        ∑ r ∈ manuscriptWSeedSwitchCofactors N t q l, F (d * r) := by
    let B := t.1 * t.2 * q
    let d := B * l.prod
    let S := manuscriptWSeedSwitchCofactors N t q l
    have hB : 0 < B := (manuscriptWSeed_comparison_admitted hN1 ht hq).1
    have hpro : 0 < l.prod :=
      List.prod_pos (fun p hp => ((manuscriptWSeed_switch_tuple_mem hl).2.2 p hp).1.pos)
    change (if ¬ d.Coprime N then _ else _) ≤ ∑ r ∈ S, F (d * r)
    by_cases hd : d.Coprime N
    · rw [if_neg (not_not_intro hd)]
      exact Finset.sum_nonneg (fun r _ => hFn (d * r))
    · rw [if_pos hd, manuscriptCleanCount_eq_prime_complements hN he hB hpro]
      change ((S.filter (fun r => (N - d * r).Prime)).card : ℝ) ≤ ∑ r ∈ S, F (d * r)
      simp only [F, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      apply Nat.cast_le.mpr (Finset.card_le_card ?_)
      intro r hr
      obtain ⟨hrS, hp⟩ := Finset.mem_filter.mp hr
      have hsize : d * r < N := (Finset.mem_filter.mp hrS).2.1
      obtain ⟨p, hpP, hpd, hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hd
      have hpr : p ∣ N - d * r := Nat.dvd_sub hpN (hpd.trans (dvd_mul_right _ _))
      have hpeq : p = N - d * r := ((Nat.dvd_prime hp).mp hpr).resolve_left hpP.ne_one
      refine Finset.mem_filter.mpr ⟨hrS, Finset.mem_image.mpr ⟨p, ?_, ?_⟩⟩
      · exact Nat.mem_primeFactors.mpr ⟨hpP, hpN, by omega⟩
      · omega
  have hj (j : Fin 2) : 7 + j.val ∈ secondFunctionalMotherPrefixIndices := by
    fin_cases j <;> decide
  have hpref (j : Fin 2) :
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val), ∑ r ∈ manuscriptWSeedSwitchCofactors N t q l,
          F (t.1 * t.2 * q * l.prod * r)) ≤ C * (M.card : ℝ) := by
    rw [← manuscriptWSeed_switch_product_sum hN1 (hj j) E F]
    dsimp only [C]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun k _ => hcount _ k)
  have hM : M.card ≤ N.primeFactors.card := Finset.card_image_le
  have hNf := (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    (primeFactors_card_mul_log_two_le N (by omega))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  calc
    _ ≤ ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, ∑ j : Fin 2,
        ∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val), ∑ r ∈ manuscriptWSeedSwitchCofactors N t q l,
          F (t.1 * t.2 * q * l.prod * r) :=
      Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun q hq => Finset.sum_le_sum (fun j _ =>
        Finset.sum_le_sum (fun l hl => hlocal t ht q hq j l hl))))
    _ ≤ ∑ _j : Fin 2, C * (M.card : ℝ) := by
      simp_rw [Finset.sum_comm (s := manuscriptWSeedPrimes N _) (t := (Finset.univ : Finset (Fin 2)))]
      rw [Finset.sum_comm (s := manuscriptRows N E) (t := (Finset.univ : Finset (Fin 2)))]
      exact Finset.sum_le_sum (fun j _ => hpref j)
    _ = (2 * C) * (M.card : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    _ ≤ (2 * C) * (Real.log N / Real.log 2) :=
      mul_le_mul_of_nonneg_left ((show (M.card : ℝ) ≤ N.primeFactors.card by exact_mod_cast hM).trans hNf)
        (mul_nonneg (by norm_num) hC)
    _ = A * Real.log N := by unfold A; ring
    _ ≤ _ := by simpa only [Real.rpow_zero, mul_one, pow_one] using hpower


/-- The actual ordinary upper AP remainder of the two moving-cutoff
pairs. Every term keeps its five marked primes and full modulus. -/
def manuscriptWSeedMovingPairRemainder (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  ∑ j : Fin 2, ∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val),
    let d := t.1 * t.2 * q * l.prod
    let R := manuscriptPrimeLevel N t / (d : ℝ)
    let y := manuscriptWSeedMovingPairUpperCutoff N t q l
    if d.Coprime N then nativeUpperRemainder N d N y R else 0

/-- The actual Gamma7 and Gamma8 counts use the frozen ordinary triangle
and rectangle, with the signed native AP sum and the paid centre error. -/
theorem eventually_manuscriptWSeed_moving_pair_count_le_frozen
    (epsilon delta : ℝ) (heps : 0 < epsilon) (hdelta : 0 < delta) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        let B := t.1 * t.2 * q
        let z := cutoff (manuscriptPrimeLevel N t) B
        manuscriptGamma N B (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) 7 +
        manuscriptGamma N B (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) 8) ≤
        (ordinaryTriangle a1 + ordinaryRectangle a1 a2 + epsilon) *
          (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
            Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, manuscriptWSeedMovingPairRemainder N t q) +
        delta * singularNormalization N := by
  let J := ordinaryTriangle a1 + ordinaryRectangle a1 a2
  let F (r : ℝ) := (1 + r) * (J + 2 * r)
  have hcont : ContinuousAt F 0 := by unfold F; fun_prop
  obtain ⟨D, hD, hnear⟩ := Metric.continuousAt_iff.mp hcont epsilon heps
  let r := D / 2
  have hr : 0 < r := half_pos hD
  have hbudget : F r ≤ J + epsilon := by
    have hh := hnear (x := r) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr]
      exact half_lt_self hD)
    rw [Real.dist_eq, (show F 0 = J by simp [F])] at hh
    linarith only [(abs_lt.mp hh).2]
  filter_upwards [eventually_manuscriptWSeed_moving_pair_upper r hr,
    eventually_manuscriptWSeed_moving_pair_theta_le r hr,
    eventually_moving_pair_centre_paid delta hdelta,
    eventually_ge_atTop (4 : ℕ)] with N hn htheta hcentre hN
  intro he E
  let B (t : ℕ × ℕ) (q : ℕ) := t.1 * t.2 * q
  let Q (t : ℕ × ℕ) := manuscriptPrimeLevel N t
  let T (t : ℕ × ℕ) (q : ℕ) := Theta N (Q t) {B t q} (fun _ => 1)
  let M (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) := B t q * l.prod
  let Count (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) :=
    cleanCount N (B t q) (M t q l) (l.getD (l.length - 2) 0 : ℝ)
  let Main (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) :=
    if (M t q l).Coprime N then Theta N (Q t) {M t q l} (fun _ => 1) else 0
  let AP (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) :=
    if (M t q l).Coprime N then
      nativeUpperRemainder N (M t q l) N (manuscriptWSeedMovingPairUpperCutoff N t q l)
        (Q t / (M t q l : ℝ)) else 0
  let Bad (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) :=
    if ¬ (M t q l).Coprime N then Count t q l else 0
  have hterm (t : ℕ × ℕ) (ht : t ∈ manuscriptRows N E) (q : ℕ) (hq : q ∈ manuscriptWSeedPrimes N t)
      (j : Fin 2) (l : List ℕ) (hl : l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val)) :
      Count t q l ≤ (1 + r) * Main t q l + AP t q l + Bad t q l := by
    by_cases hcop : (M t q l).Coprime N
    · simpa only [Main, AP, Bad, if_pos hcop, if_neg (not_not_intro hcop), add_zero] using
        hn he E t ht q hq j l hl
    · simp only [Main, AP, Bad, if_neg hcop, if_pos hcop, mul_zero, add_zero, zero_add, le_refl]
  have hM (t : ℕ × ℕ) (ht : t ∈ manuscriptRows N E) (q : ℕ) (hq : q ∈ manuscriptWSeedPrimes N t) :
      (∑ j : Fin 2, ∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val), Main t q l) ≤
        (J + 2 * r) * T t q := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2)))
      (fun j _ => htheta E t ht q hq j)
    simp only [Fin.sum_univ_two, manuscriptWSeedMovingPairIntegral_eq_frozen,
      Fin.val_zero, Fin.val_one, if_true, Nat.one_ne_zero, if_false, Main, J, T, ← add_mul, M, B, Q] at hh ⊢
    linarith only [hh]
  have hT (t : ℕ × ℕ) (ht : t ∈ manuscriptRows N E) (q : ℕ) (hq : q ∈ manuscriptWSeedPrimes N t) :
      0 ≤ T t q := by
    obtain ⟨hb, hr, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted (by omega : 1 < N) ht hq
    exact (Theta_pos hN (Q t) {B t q} (fun _ => 1)
      (fun _ hl => (Finset.mem_singleton.mp hl).symm ▸ hb) (fun _ _ => zero_le_one)
      (fun _ hl => (Finset.mem_singleton.mp hl).symm ▸ hr)
      ⟨B t q, Finset.mem_singleton_self _, zero_lt_one⟩).le
  have hrow (t : ℕ × ℕ) (ht : t ∈ manuscriptRows N E) (q : ℕ) (hq : q ∈ manuscriptWSeedPrimes N t) :
      (∑ j : Fin 2, ∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val), Count t q l) ≤
        (J + epsilon) * T t q + manuscriptWSeedMovingPairRemainder N t q +
          ∑ j : Fin 2, ∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val), Bad t q l := by
    have hfin := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) (fun j _ =>
      Finset.sum_le_sum (fun l hl => hterm t ht q hq j l hl))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hfin
    have hpay := mul_le_mul_of_nonneg_left (hM t ht q hq) (by positivity : 0 ≤ 1 + r)
    have hc := mul_le_mul_of_nonneg_right hbudget (hT t ht q hq)
    change _ ≤ _ + _ + _ at hfin
    dsimp only [F] at hc
    change (∑ j : Fin 2, ∑ l ∈ _, Count t q l) ≤ (J + epsilon) * T t q +
      (∑ j : Fin 2, ∑ l ∈ _, AP t q l) + _
    linarith only [hfin, hpay, hc]
  have htotal := Finset.sum_le_sum (s := manuscriptRows N E) (fun t ht =>
    Finset.sum_le_sum (s := manuscriptWSeedPrimes N t) (fun q hq => hrow t ht q hq))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htotal
  have hc := hcentre he E
  have heq (t : ℕ × ℕ) (q : ℕ) :
      (∑ j : Fin 2, ∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val), Count t q l) =
        let b := t.1 * t.2 * q
        let z := cutoff (manuscriptPrimeLevel N t) b
        manuscriptGamma N b (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) 7 +
        manuscriptGamma N b (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) 8 := by
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.add_zero]
    rfl
  simp_rw [heq] at htotal
  have hbad : (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
      ∑ j : Fin 2, ∑ l ∈ manuscriptWSeedSwitchTuples N t q (7 + j.val), Bad t q l) ≤
      delta * singularNormalization N := hc
  exact htotal.trans (add_le_add le_rfl hbad)


private abbrev MovingPairLabel := Σ _ : ℕ × ℕ, Σ _ : ℕ, Σ _ : Fin 2, List ℕ

private def movingPairLabels (N : ℕ) (E : ℕ × ℕ → Prop) : Finset MovingPairLabel :=
  (manuscriptRows N E).sigma fun t => (manuscriptWSeedPrimes N t).sigma fun q =>
    (Finset.univ : Finset (Fin 2)).sigma fun j => manuscriptWSeedSwitchTuples N t q (7 + j.val)

private def movingPairSlot (j : MovingPairLabel) : Fin 5 → ℕ :=
  ![j.1.1, j.1.2, j.2.1, j.2.2.2.getD 0 0, j.2.2.2.getD 1 0]

private def movingPairPrefix (j : MovingPairLabel) : ℕ :=
  j.1.1 * j.1.2 * j.2.1 * j.2.2.2.getD 0 0 * j.2.2.2.getD 1 0

private theorem movingPairPrefix_eq_prod (j : MovingPairLabel) :
    (∏ i, movingPairSlot j i) = movingPairPrefix j := by
  simp only [movingPairSlot, movingPairPrefix, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one, mul_assoc]

private theorem moving_pair_label_word {N : ℕ} {E : ℕ × ℕ → Prop} {j : MovingPairLabel}
    (hj : j ∈ movingPairLabels N E) :
    [movingPairSlot j 3, movingPairSlot j 4] = j.2.2.2 := by
  have hl := (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hj).2).2).2
  obtain ⟨p, r, h, _⟩ := moving_pair_slots j.2.2.1 hl
  change [j.2.2.2.getD 0 0, j.2.2.2.getD 1 0] = j.2.2.2
  rw [h]
  rfl

private theorem movingPairPrefix_eq {N : ℕ} {E : ℕ × ℕ → Prop} {j : MovingPairLabel}
    (hj : j ∈ movingPairLabels N E) :
    movingPairPrefix j = j.1.1 * j.1.2 * j.2.1 * j.2.2.2.prod := by
  have h := congrArg List.prod (moving_pair_label_word hj)
  change (j.2.2.2.getD 0 0 * (j.2.2.2.getD 1 0 * 1)) = j.2.2.2.prod at h
  rw [mul_one] at h
  unfold movingPairPrefix
  rw [mul_assoc (j.1.1 * j.1.2 * j.2.1), h]

private theorem movingPairLabel_eq_of_tag_slot {N : ℕ} {E : ℕ × ℕ → Prop}
    {j k : MovingPairLabel} (hj : j ∈ movingPairLabels N E) (hk : k ∈ movingPairLabels N E)
    (hi : j.2.2.1 = k.2.2.1) (h : movingPairSlot j = movingPairSlot k) : j = k := by
  have hs (i : Fin 5) := congrFun h i
  have ht : j.1 = k.1 := Prod.ext (hs 0) (hs 1)
  have hq : j.2.1 = k.2.1 := hs 2
  have hl : j.2.2.2 = k.2.2.2 := by
    rw [← moving_pair_label_word hj, ← moving_pair_label_word hk, h]
  exact Sigma.ext ht (heq_of_eq (Sigma.ext hq (heq_of_eq (Sigma.ext hi (heq_of_eq hl)))))

private theorem movingPairLabel_prime_floor {N : ℕ} {E : ℕ × ℕ → Prop} (hN : 1 < N)
    {j : MovingPairLabel} (hj : j ∈ movingPairLabels N E) (i : Fin 5) :
    (movingPairSlot j i).Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ movingPairSlot j i := by
  obtain ⟨ht, hrest⟩ := Finset.mem_sigma.mp hj
  obtain ⟨hq, hpair⟩ := Finset.mem_sigma.mp hrest
  have hl := (Finset.mem_sigma.mp hpair).2
  have hz := (manuscriptWSeed_comparison_admitted hN ht hq).2.2.2.2.1
  have hp (p : ℕ) (hp : p ∈ j.2.2.2) : p.Prime ∧ (N : ℝ) ^ (a / (227 / 50)) ≤ p :=
    let h := (manuscriptWSeed_switch_tuple_mem hl).2.2 p hp
    ⟨h.1, hz.trans h.2⟩
  fin_cases i
  · exact manuscriptWSeed_parent_slot_prime_floor hN ht hq 0
  · exact manuscriptWSeed_parent_slot_prime_floor hN ht hq 1
  · exact manuscriptWSeed_parent_slot_prime_floor hN ht hq 2
  · exact hp _ (moving_pair_label_word hj ▸ List.mem_cons_self)
  · exact hp _ (moving_pair_label_word hj ▸ List.mem_cons_of_mem _ List.mem_cons_self)

/-- The signed native upper sum over the chosen original moving-pair
labels and the requested range of complete physical moduli. -/
def manuscriptWSeedMovingPairSubfamilyAP
    (S : ℕ → (ℕ × ℕ) → ℕ → Fin 2 → Finset (List ℕ)) (N : ℕ) (t : ℕ × ℕ) (q : ℕ)
    (keep : ℕ → Prop) [DecidablePred keep] : ℝ :=
  ∑ j : Fin 2, ∑ l ∈ S N t q j,
    let d := t.1 * t.2 * q * l.prod
    manuscriptNativePairAPPart N d N (manuscriptWSeedMovingPairUpperCutoff N t q l)
      (manuscriptPrimeLevel N t / (d : ℝ)) keep

private def movingPairAPPart (N : ℕ) (t : ℕ × ℕ) (q : ℕ)
    (keep : ℕ → Prop) [DecidablePred keep] : ℝ :=
  manuscriptWSeedMovingPairSubfamilyAP
    (fun n row p j => manuscriptWSeedSwitchTuples n row p (7 + j.val)) N t q keep

/-- The actual moving-pair remainder on the long side of the classical BV
cutoff. The same native coefficient is used at each full physical modulus. -/
def manuscriptWSeedMovingPairLong (N : ℕ) (D : ℝ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  movingPairAPPart N t q (fun m => panModulusCutoff N D < m)

private theorem movingPairRemainder_eq_parts (N : ℕ) (D : ℝ) (t : ℕ × ℕ) (q : ℕ) :
    manuscriptWSeedMovingPairRemainder N t q =
      movingPairAPPart N t q (fun m => m ≤ panModulusCutoff N D) +
      manuscriptWSeedMovingPairLong N D t q := by
  unfold manuscriptWSeedMovingPairRemainder manuscriptWSeedMovingPairLong movingPairAPPart
    manuscriptWSeedMovingPairSubfamilyAP
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  rw [← manuscriptNativePairAPPart_split, manuscriptNativePairAPPart_all]

private theorem eventually_movingPairSubfamily_short_paid
    (S : ℕ → (ℕ × ℕ) → ℕ → Fin 2 → Finset (List ℕ))
    (hS : ∀ N t q j, S N t q j ⊆ manuscriptWSeedSwitchTuples N t q (7 + j.val))
    (delta : ℝ) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      |∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        manuscriptWSeedMovingPairSubfamilyAP S N t q (fun m => m ≤ panModulusCutoff N D)| ≤ delta * singularNormalization N := by
  let labels (N : ℕ) (E : ℕ × ℕ → Prop) : Finset MovingPairLabel :=
    (manuscriptRows N E).sigma fun t => (manuscriptWSeedPrimes N t).sigma fun q =>
      (Finset.univ : Finset (Fin 2)).sigma fun i => S N t q i
  have hlabels (N : ℕ) (E : ℕ × ℕ → Prop) : labels N E ⊆ movingPairLabels N E := by
    intro j hj
    obtain ⟨ht, hj⟩ := Finset.mem_sigma.mp hj
    obtain ⟨hq, hj⟩ := Finset.mem_sigma.mp hj
    obtain ⟨hi, hp⟩ := Finset.mem_sigma.mp hj
    exact Finset.mem_sigma.mpr ⟨ht, Finset.mem_sigma.mpr
      ⟨hq, Finset.mem_sigma.mpr ⟨hi, hS _ _ _ _ hp⟩⟩⟩
  obtain ⟨D, hD, hBV⟩ := exists_manuscriptWSeed_native_pair_short_paid labels
    movingPairPrefix (fun j => j.2.2.1) movingPairSlot id
    (fun N j => manuscriptWSeedMovingPairUpperCutoff N j.1 j.2.1 j.2.2.2)
    (fun N j => manuscriptPrimeLevel N j.1 / (movingPairPrefix j : ℝ))
    movingPairPrefix_eq_prod (by
      intro N E j k hj hk hi hs
      exact movingPairLabel_eq_of_tag_slot (hlabels N E hj) (hlabels N E hk) hi hs)
    (fun N E hN _ hj => movingPairLabel_prime_floor hN (hlabels N E hj)) delta hdelta
  refine ⟨D, hD, ?_⟩
  filter_upwards [hBV] with N h
  intro E
  have hsum : (∑ j ∈ labels N E,
      manuscriptNativePairAPPart N (movingPairPrefix j) N
        (manuscriptWSeedMovingPairUpperCutoff N j.1 j.2.1 j.2.2.2)
        (manuscriptPrimeLevel N j.1 / (movingPairPrefix j : ℝ))
        (fun m => m ≤ panModulusCutoff N D)) =
      ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        manuscriptWSeedMovingPairSubfamilyAP S N t q (fun m => m ≤ panModulusCutoff N D) := by
    simp only [labels, Finset.sum_sigma, manuscriptWSeedMovingPairSubfamilyAP]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l hl
    have hj : (⟨t, q, j, l⟩ : MovingPairLabel) ∈ movingPairLabels N E :=
      Finset.mem_sigma.mpr ⟨ht, Finset.mem_sigma.mpr ⟨hq, Finset.mem_sigma.mpr ⟨Finset.mem_univ j, hS N t q j hl⟩⟩⟩
    rw [movingPairPrefix_eq hj]
  rw [← hsum]
  exact h E


private theorem eventually_movingPair_short_paid (delta : ℝ) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop,
      |∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        movingPairAPPart N t q (fun m => m ≤ panModulusCutoff N D)| ≤ delta * singularNormalization N := by
  exact eventually_movingPairSubfamily_short_paid
    (fun N t q j => manuscriptWSeedSwitchTuples N t q (7 + j.val))
    (fun _ _ _ _ => subset_rfl) delta hdelta

/-- Classical BV pays the short physical moduli in the actual Gamma7 and
Gamma8 count. Only the native signed long remainder is still charged. -/
theorem exists_manuscriptWSeed_moving_pair_count_le_frozen_with_long
    (epsilon delta : ℝ) (heps : 0 < epsilon) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        let B := t.1 * t.2 * q
        let z := cutoff (manuscriptPrimeLevel N t) B
        manuscriptGamma N B (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) 7 +
        manuscriptGamma N B (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5)) 8) ≤
        (ordinaryTriangle a1 + ordinaryRectangle a1 a2 + epsilon) *
          (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
            Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, manuscriptWSeedMovingPairLong N D t q) +
        delta * singularNormalization N := by
  obtain ⟨D, hD, hshort⟩ := eventually_movingPair_short_paid (delta / 2) (half_pos hdelta)
  refine ⟨D, hD, ?_⟩
  filter_upwards [hshort, eventually_manuscriptWSeed_moving_pair_count_le_frozen
    epsilon (delta / 2) heps (half_pos hdelta)] with N hshort hcount
  intro he E
  have h := hcount he E
  simp only [movingPairRemainder_eq_parts N D, Finset.sum_add_distrib] at h
  have hp := (le_abs_self _).trans (hshort E)
  simp only [Finset.sum_add_distrib]
  linarith only [h, hp]

/-- The ordinary main term at one retained moving-pair prefix. -/
def manuscriptWSeedMovingPairThetaTerm (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) : ℝ :=
  let d := t.1 * t.2 * q * l.prod
  if d.Coprime N then Theta N (manuscriptPrimeLevel N t) {d} (fun _ => 1) else 0

/-- The ordinary moving-pair estimate on a subfamily. The native AP
terms on both sides of the classical cutoff use exactly that subfamily. -/
theorem exists_manuscriptWSeedMovingPairSubfamily_upper
    (S : ℕ → (ℕ × ℕ) → ℕ → Fin 2 → Finset (List ℕ))
    (hS : ∀ N t q j, S N t q j ⊆ manuscriptWSeedSwitchTuples N t q (7 + j.val))
    (epsilon delta : ℝ) (heps : 0 < epsilon) (hdelta : 0 < delta) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ∑ j : Fin 2, ∑ l ∈ S N t q j,
          let B := t.1 * t.2 * q
          cleanCount N B (B * l.prod) (l.getD (l.length - 2) 0 : ℝ)) ≤
        (1 + epsilon) * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          ∑ j : Fin 2, ∑ l ∈ S N t q j, manuscriptWSeedMovingPairThetaTerm N t q l) +
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          manuscriptWSeedMovingPairSubfamilyAP S N t q (fun m => panModulusCutoff N D < m)) +
        delta * singularNormalization N := by
  obtain ⟨D, hD, hshort⟩ := eventually_movingPairSubfamily_short_paid S hS
    (delta / 2) (half_pos hdelta)
  refine ⟨D, hD, ?_⟩
  filter_upwards [hshort, eventually_manuscriptWSeed_moving_pair_upper epsilon heps,
    eventually_moving_pair_centre_paid (delta / 2) (half_pos hdelta)] with N hshort hupper hcentre
  intro he E
  let total (f : (ℕ × ℕ) → ℕ → List ℕ → ℝ) :=
    ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t, ∑ j : Fin 2, ∑ l ∈ S N t q j, f t q l
  let B (t : ℕ × ℕ) (q : ℕ) := t.1 * t.2 * q
  let d (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) := B t q * l.prod
  let Q (t : ℕ × ℕ) := manuscriptPrimeLevel N t
  let C (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) :=
    cleanCount N (B t q) (d t q l) (l.getD (l.length - 2) 0 : ℝ)
  let bad (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) :=
    if ¬ (d t q l).Coprime N then C t q l else 0
  let th := manuscriptWSeedMovingPairThetaTerm N
  let short (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) :=
    manuscriptNativePairAPPart N (d t q l) N (manuscriptWSeedMovingPairUpperCutoff N t q l)
      (Q t / (d t q l : ℝ)) (fun m => m ≤ panModulusCutoff N D)
  let long (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) :=
    manuscriptNativePairAPPart N (d t q l) N (manuscriptWSeedMovingPairUpperCutoff N t q l)
      (Q t / (d t q l : ℝ)) (fun m => panModulusCutoff N D < m)
  have hsplit (t : ℕ × ℕ) (q : ℕ) (l : List ℕ) :
      short t q l + long t q l =
        if (d t q l).Coprime N then nativeUpperRemainder N (d t q l) N
          (manuscriptWSeedMovingPairUpperCutoff N t q l) (Q t / (d t q l : ℝ)) else 0 := by
    dsimp only [short, long]
    rw [← manuscriptNativePairAPPart_split, manuscriptNativePairAPPart_all]
  have hterm (t : ℕ × ℕ) (ht : t ∈ manuscriptRows N E) (q : ℕ)
      (hq : q ∈ manuscriptWSeedPrimes N t) (j : Fin 2) (l : List ℕ) (hl : l ∈ S N t q j) :
      C t q l ≤ (1 + epsilon) * th t q l + (short t q l + long t q l) + bad t q l := by
    have hmean : th t q l =
        (if (d t q l).Coprime N then Theta N (Q t) {d t q l} (fun _ => 1) else 0) := rfl
    rw [hsplit, hmean]
    by_cases hc : (d t q l).Coprime N
    · simpa only [bad, if_pos hc, if_neg (not_not_intro hc), add_zero] using
        hupper he E t ht q hq j l (hS _ _ _ _ hl)
    · simp only [bad, if_neg hc, if_pos hc, mul_zero, add_zero, zero_add, le_refl]
  have hall : total C ≤ (1 + epsilon) * total th + (total short + total long) + total bad := by
    unfold total
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun q hq =>
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (hterm t ht q hq j))))
  have hbad : total bad ≤ delta / 2 * singularNormalization N := by
    refine le_trans ?_ (hcentre he E)
    unfold total
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro q _
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum_of_subset_of_nonneg (hS N t q j)
    intro l _ _
    unfold bad C cleanCount
    split_ifs <;> positivity
  have hs : total short ≤ delta / 2 * singularNormalization N := (abs_le.mp (hshort E)).2
  change total C ≤ (1 + epsilon) * total th + total long + delta * singularNormalization N
  linarith only [hall, hbad, hs]


end

end ImbalancedChen.P5U6CausalLevelGeometry
