import ImbalancedChen.P5U6ManuscriptPairShort
import ImbalancedChen.P2EnhancedSeedD5PlusGeometry
import ImbalancedChen.ActualPrimePolyhedralTestFunctions
import ImbalancedChen.P2EnhancedSeedPairD7Domain
import ImbalancedChen.P2EnhancedSeedPairD8Geometry

/-! Ordinary pair means at the actual residual scale of each W2 seed. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve MeasureTheory
open scoped Classical BigOperators Topology
open P2EnhancedTwentyOneSameQWeighted (Theta)
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418 (logarithmicIntegral)
open P2EnhancedSeedD5PlusGeometry (D5plus D5plus_dictionary)
open P2EnhancedSeedPairD6Primitive (D6 D6_dictionary pairKernel)

local notation "seedCutoff" => P2EnhancedTwentyOneSameQWeighted.cutoff

def pairPointAt (U : ℝ) (p : ℕ × ℕ) : Fin 2 → ℝ :=
  ![Real.log (p.1 : ℝ) / Real.log U, Real.log (p.2 : ℝ) / Real.log U]

private def pairOrdinaryDomain (i : Fin 2) : Set (Fin 2 → ℝ) := if i = 0 then D5plus else D6

/-- The two original ordinary kernels, with the entire strict D5+ region. -/
def manuscriptWSeedOrdinaryPairIntegral (i : Fin 2) : ℝ := ∫ x in pairOrdinaryDomain i, pairKernel x

private theorem pair_member_domain {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    {i : Fin 2} {p : ℕ × ℕ} (hp : p ∈ manuscriptWSeedOrdinaryPairs N t q i) :
    let U := manuscriptPrimeLevel N t / (t.1 * t.2 * q : ℕ)
    p.1.Prime ∧ p.2.Prime ∧ pairPointAt U p ∈ pairOrdinaryDomain i := by
  let b := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let U := Q / (b : ℝ)
  have hU : 1 < U := (manuscriptWSeed_comparison_admitted hN ht hq).2.1
  have hU0 := zero_lt_one.trans hU
  have hl := Real.log_pos hU
  obtain ⟨hpair, hwall⟩ := Finset.mem_filter.mp hp
  obtain ⟨hwins, hord, hs, hlarge⟩ := Finset.mem_filter.mp hpair
  obtain ⟨hswin, hlwin⟩ := Finset.mem_product.mp hwins
  obtain ⟨hps, _, _, hsTop⟩ := mem_primeWindow.mp hswin
  obtain ⟨hpl, _, _, hlTop⟩ := mem_primeWindow.mp hlwin
  have hbelow {s : ℝ} {r : ℕ} (hr : r.Prime) (h : seedCutoff Q b s < (r : ℝ)) :
      1 / s < Real.log (r : ℝ) / Real.log U := by
    apply (lt_div_iff₀ hl).mpr
    have h' := Real.log_lt_log (Real.rpow_pos_of_pos hU0 (1 / s)) h
    rwa [Real.log_rpow hU0] at h'
  have habove {s : ℝ} {r : ℕ} (hr : r.Prime) (h : (r : ℝ) < seedCutoff Q b s) :
      Real.log (r : ℝ) / Real.log U < 1 / s := by
    apply (div_lt_iff₀ hl).mpr
    change (r : ℝ) < U ^ (1 / s) at h
    have h' := Real.log_lt_log (Nat.cast_pos.mpr hr.pos) h
    rwa [Real.log_rpow hU0] at h'
  refine ⟨hps, hpl, ?_⟩
  have hx := hbelow hps hs
  fin_cases i
  · change pairPointAt U p ∈ D5plus
    rw [D5plus_dictionary]
    dsimp only [pairPointAt, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hy := habove (s := (29 / 10 : ℝ)) hpl hlTop
    have hlt := (manuscriptWSeed_pair_wall_iff hps.pos hpl.pos hU).mp
      (hwall.resolve_left (by decide))
    have huv : Real.log (p.1 : ℝ) / Real.log U < Real.log (p.2 : ℝ) / Real.log U :=
      div_lt_div_of_pos_right (Real.log_lt_log (Nat.cast_pos.mpr hps.pos) (by exact_mod_cast hord)) hl
    exact ⟨by simpa only [P2EnhancedSeedSingletonPrimitive.a0, show (1 / (227 / 50 : ℝ)) = 50 / 227 by norm_num] using hx,
      huv, by simpa only [P2EnhancedSeedD5PlusGeometry.cap, show (1 / (29 / 10 : ℝ)) = 10 / 29 by norm_num] using hy,
      hlt⟩
  · change pairPointAt U p ∈ D6
    rw [D6_dictionary]
    dsimp only [pairPointAt, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hx' := habove (s := (353 / 100 : ℝ)) hps hsTop
    have hy := hbelow (s := (29 / 10 : ℝ)) hpl hlarge
    have hy' := habove (s := (61 / 25 : ℝ)) hpl hlTop
    norm_num [P2EnhancedSeedPairD6Primitive.uLo, P2EnhancedSeedPairD6Primitive.uHi,
      P2EnhancedSeedPairD6Primitive.vLo, P2EnhancedSeedPairD6Primitive.vHi] at hx hx' hy hy' ⊢
    exact ⟨hx, hx', hy, hy'⟩

private theorem pair_domain_bounds {i : Fin 2} {x : Fin 2 → ℝ} (hx : x ∈ pairOrdinaryDomain i) :
    50 / 227 < x 0 ∧ 50 / 227 < x 1 ∧ x 0 < 25 / 61 ∧ x 1 < 25 / 61 := by
  fin_cases i
  · have h := D5plus_dictionary x |>.mp hx
    norm_num [P2EnhancedSeedSingletonPrimitive.a0, P2EnhancedSeedD5PlusGeometry.cap] at h
    exact ⟨h.1, h.1.trans h.2.1, h.2.1.trans (h.2.2.1.trans (by norm_num)), h.2.2.1.trans (by norm_num)⟩
  · have h := D6_dictionary x |>.mp hx
    norm_num [P2EnhancedSeedPairD6Primitive.uLo, P2EnhancedSeedPairD6Primitive.uHi,
      P2EnhancedSeedPairD6Primitive.vLo, P2EnhancedSeedPairD6Primitive.vHi] at h
    exact ⟨h.1, (by norm_num : (50 / 227 : ℝ) < 10 / 29).trans h.2.2.1,
      h.2.1.trans (by norm_num), h.2.2.2⟩

def ordinaryPairWeight (U : ℝ) (p : ℕ × ℕ) : ℝ :=
  (1 / ((p.1 : ℝ) - 2) * (1 / ((p.2 : ℝ) - 2))) *
    (1 / (1 - pairPointAt U p 0 - pairPointAt U p 1))

theorem pairResidualLog {b : ℕ} {Q : ℝ} {p : ℕ × ℕ}
    (hU : 1 < Q / (b : ℝ)) (hp₁ : p.1.Prime) (hp₂ : p.2.Prime) :
    Real.log (Q / ((b * p.1 * p.2 : ℕ) : ℝ)) =
      Real.log (Q / b) * (1 - pairPointAt (Q / b) p 0 - pairPointAt (Q / b) p 1) := by
  let U := Q / (b : ℝ)
  rw [show Q / ((b * p.1 * p.2 : ℕ) : ℝ) = U / (p.1 : ℝ) / (p.2 : ℝ) by
    simp only [U, Nat.cast_mul, div_div, mul_assoc]]
  have h₁p : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp₁.pos
  have h₂p : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp₂.pos
  rw [Real.log_div (div_pos (zero_lt_one.trans hU) h₁p).ne' h₂p.ne',
    Real.log_div (zero_lt_one.trans hU).ne' h₁p.ne']
  simp only [pairPointAt, Matrix.cons_val_zero, Matrix.cons_val_one]
  change Real.log U - Real.log (p.1 : ℝ) - Real.log (p.2 : ℝ) =
    Real.log U * (1 - Real.log (p.1 : ℝ) / Real.log U - Real.log (p.2 : ℝ) / Real.log U)
  have hUlog : Real.log U ≠ 0 := (Real.log_pos hU).ne'
  simp only [mul_sub, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ hUlog]

theorem ordinaryPairTheta_le {N b : ℕ} {Q : ℝ} {p : ℕ × ℕ} (hN : 4 ≤ N)
    (hb : 0 < b) (hU : 1 < Q / (b : ℝ)) (hp₁ : p.1.Prime) (hp₂ : p.2.Prime)
    (h₂₁ : 2 < p.1) (h₂₂ : 2 < p.2) (hcop : (b * p.1 * p.2).Coprime N)
    (hsum : 0 < 1 - pairPointAt (Q / b) p 0 - pairPointAt (Q / b) p 1) :
    Theta N Q {b * p.1 * p.2} (fun _ => 1) ≤
      Theta N Q {b} (fun _ => 1) * ordinaryPairWeight (Q / b) p := by
  have h₁N := hcop.of_dvd_left ((dvd_mul_left p.1 b).trans (dvd_mul_right _ _))
  have h₂N := hcop.of_dvd_left (dvd_mul_left p.2 (b * p.1))
  have h₁ := wu_inserted_arithmetic_weight_le (by omega) hb hp₁ h₂₁ h₁N
  have h₂ := wu_inserted_arithmetic_weight_le (by omega) (Nat.mul_pos hb hp₁.pos) hp₂ h₂₂ h₂N
  have hp₁r : (2 : ℝ) < p.1 := by exact_mod_cast h₂₁
  have hp₂r : (2 : ℝ) < p.2 := by exact_mod_cast h₂₂
  have hli : 0 ≤ logarithmicIntegral N :=
    (by positivity : (0 : ℝ) ≤ N / (2 * Real.log (N : ℝ))).trans (box_trueLi_lower hN)
  have hlog := pairResidualLog hU hp₁ hp₂
  have hnum := h₂.trans (div_le_div_of_nonneg_right h₁ (sub_pos.mpr hp₂r).le)
  have hout := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum
    (mul_nonneg (Real.log_pos hU).le hsum.le)) (by positivity : 0 ≤ 4 * logarithmicIntegral N)
  simp only [Theta, Finset.sum_singleton, one_mul, ordinaryPairWeight]
  change _ * (wuSingularSeries ((b * p.1 * p.2) * N) /
    ((Nat.totient (b * p.1 * p.2) : ℝ) * Real.log (Q / ((b * p.1 * p.2 : ℕ) : ℝ)))) ≤ _
  rw [hlog]
  simp only [div_eq_mul_inv, mul_inv_rev]
  simp only [div_eq_mul_inv, mul_inv_rev] at hout
  convert hout using 1 <;> first | rfl | ring

private abbrev PairPoint := Fin 2 → ℝ
private abbrev PairForm := PairPoint →L[ℝ] ℝ
private def firstCoord : PairForm := ContinuousLinearMap.proj 0
private def secondCoord : PairForm := ContinuousLinearMap.proj 1

private def pairForms (i : Fin 2) : Fin 4 → PairForm :=
  if i = 0 then ![-firstCoord, firstCoord - secondCoord, secondCoord, (2 : ℝ) • firstCoord + secondCoord]
  else ![-firstCoord, firstCoord, -secondCoord, secondCoord]

private def pairBounds (i : Fin 2) : Fin 4 → ℝ :=
  if i = 0 then ![-(50 / 227), 0, 10 / 29, 1] else ![-(50 / 227), 100 / 353, -(10 / 29), 25 / 61]

private theorem pairForms_ne_zero (i : Fin 2) (j : Fin 4) : pairForms i j ≠ 0 := by
  intro h
  have hh := congrArg (fun A : PairForm => A ![1, 2]) h
  fin_cases i <;> fin_cases j <;> norm_num [pairForms, firstCoord, secondCoord] at hh

private theorem pairBounds_le_one (i : Fin 2) (j : Fin 4) : pairBounds i j ≤ 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [pairBounds]

private theorem pairOrdinaryDomain_eq_gates (i : Fin 2) :
    pairOrdinaryDomain i = primeAffineGateRegion (pairForms i) (pairBounds i) := by
  ext x
  fin_cases i
  · change x ∈ D5plus ↔ ∀ j, pairForms 0 j x < pairBounds 0 j
    rw [D5plus_dictionary]
    norm_num [pairForms, pairBounds, firstCoord, secondCoord, Fin.forall_fin_succ,
      P2EnhancedSeedSingletonPrimitive.a0, P2EnhancedSeedD5PlusGeometry.cap]
    intros
    rw [add_comm]
  · change x ∈ D6 ↔ ∀ j, pairForms 1 j x < pairBounds 1 j
    rw [D6_dictionary]
    norm_num [pairForms, pairBounds, firstCoord, secondCoord, Fin.forall_fin_succ,
      P2EnhancedSeedPairD6Primitive.uLo, P2EnhancedSeedPairD6Primitive.uHi,
      P2EnhancedSeedPairD6Primitive.vLo, P2EnhancedSeedPairD6Primitive.vHi]

private def pairTest (x : PairPoint) : ℝ := 1 / (1 - x 0 - x 1)

private theorem pairTest_continuous : ContinuousOn pairTest
    (Set.univ.pi (fun _ : Fin 2 => Set.Icc (1 / 5 : ℝ) (9 / 20))) := by
  apply continuousOn_const.div (by fun_prop)
  intro x hx
  have h₀ := (Set.mem_univ_pi.mp hx 0).2
  have h₁ := (Set.mem_univ_pi.mp hx 1).2
  exact (by linarith only [h₀, h₁] : 0 < 1 - x 0 - x 1).ne'

private theorem pairIntegral_eq_cube (i : Fin 2) :
    (∫ x in logPrimeBox (fun _ : Fin 2 => (1 / 5 : ℝ)) (fun _ => 9 / 20) ∩
        primeAffineGateRegion (pairForms i) (pairBounds i), pairTest x * ∏ j, 1 / x j) =
      manuscriptWSeedOrdinaryPairIntegral i := by
  have hsub : pairOrdinaryDomain i ⊆ logPrimeBox (fun _ : Fin 2 => (1 / 5 : ℝ)) (fun _ => 9 / 20) := by
    intro x hx
    obtain ⟨h₀, h₁, h₂, h₃⟩ := pair_domain_bounds hx
    apply mem_logPrimeBox.mpr
    intro j
    fin_cases j
    · exact ⟨(by norm_num : (1 / 5 : ℝ) ≤ 50 / 227).trans h₀.le, h₂.trans (by norm_num)⟩
    · exact ⟨(by norm_num : (1 / 5 : ℝ) ≤ 50 / 227).trans h₁.le, h₃.trans (by norm_num)⟩
  rw [← pairOrdinaryDomain_eq_gates, Set.inter_eq_right.mpr hsub, manuscriptWSeedOrdinaryPairIntegral]
  apply integral_congr_ae
  filter_upwards with x
  simp only [pairKernel, pairTest, Fin.prod_univ_two, div_eq_mul_inv, one_mul, mul_inv_rev]
  ring

def dyadicFloor (U : ℝ) : ℕ := 2 ^ Nat.log 2 ⌊U⌋₊

theorem dyadicFloor_bounds {U : ℝ} (hU : 1 < U) :
    (dyadicFloor U : ℝ) ≤ U ∧ U < 2 * (dyadicFloor U : ℝ) := by
  have hf : 1 ≤ ⌊U⌋₊ := Nat.le_floor (by exact_mod_cast hU.le)
  have hle : (dyadicFloor U : ℝ) ≤ (⌊U⌋₊ : ℕ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show ⌊U⌋₊ ≠ 0 by omega)
  refine ⟨hle.trans (Nat.floor_le (zero_lt_one.trans hU).le), ?_⟩
  have hh := (Nat.floor_lt (zero_lt_one.trans hU).le).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊U⌋₊)
  simpa only [dyadicFloor, pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm] using hh

private def pairTuple : (ℕ × ℕ) ↪ (Fin 2 → ℕ) :=
  ⟨fun p => ![p.1, p.2], fun _ _ h => Prod.ext (congrFun h 0) (congrFun h 1)⟩

private theorem pairTest_nonneg {x : PairPoint} (h₀ : x 0 ≤ 9 / 20) (h₁ : x 1 ≤ 9 / 20) :
    0 ≤ pairTest x := one_div_nonneg.mpr (by linarith only [h₀, h₁])

private def pairCube : Set PairPoint := Set.univ.pi (fun _ : Fin 2 => Set.Icc (1 / 5 : ℝ) (9 / 20))

private theorem exists_affinePairHarmonic_upper (L : Fin 4 → PairForm) (c : Fin 4 → ℝ)
    (hL : ∀ j, L j ≠ 0) (hc : ∀ j, c j ≤ 1) (test : PairPoint → ℝ)
    (hcontTest : ContinuousOn test pairCube) (hnonneg : ∀ x ∈ pairCube, 0 ≤ test x)
    (hmonotone : ∀ x ∈ pairCube, ∀ y ∈ pairCube, (∀ k, x k ≤ y k) → test x ≤ test y)
    (shift epsilon : ℝ) (hshift : shift ≤ 2) (heps : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ U : ℝ, T ≤ U → ∀ P : Finset (ℕ × ℕ),
      (∀ p ∈ P, p.1.Prime ∧ p.2.Prime ∧
        (∀ k, (50 / 227 : ℝ) ≤ pairPointAt U p k ∧ pairPointAt U p k < 25 / 61) ∧
        (∀ j, L j (pairPointAt U p) ≤ c j)) →
      (∑ p ∈ P, (1 / ((p.1 : ℝ) - shift) * (1 / ((p.2 : ℝ) - shift))) * test (pairPointAt U p)) ≤
        (∫ x in logPrimeBox (fun _ : Fin 2 => (1 / 5 : ℝ)) (fun _ => 9 / 20) ∩ primeAffineGateRegion L c,
          test x * ∏ k, 1 / x k) + epsilon := by
  let I := ∫ x in logPrimeBox (fun _ : Fin 2 => (1 / 5 : ℝ)) (fun _ => 9 / 20) ∩ primeAffineGateRegion L c,
    test x * ∏ k, 1 / x k
  let amp (r : ℝ) := (1 + r) ^ 2 / (1 - r) ^ 4
  have hcont : ContinuousAt (fun r : ℝ => amp r * (I + epsilon / 2)) 0 := by
    unfold amp
    fun_prop (disch := norm_num)
  obtain ⟨R, hR, hnear⟩ := Metric.continuousAt_iff.mp hcont (epsilon / 2) (half_pos heps)
  let r := min (1 / 12 : ℝ) (R / 2)
  have hr : 0 < r := lt_min (by norm_num) (half_pos hR)
  have hr12 : r ≤ 1 / 12 := min_le_left _ _
  have hr1 : 0 < 1 - r := by linarith only [hr12]
  have ha : 0 ≤ amp r := by dsimp [amp]; positivity
  have hbudget : amp r * (I + epsilon / 2) ≤ I + epsilon := by
    have hh := hnear (x := r) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr]
      exact (min_le_right _ _).trans_lt (half_lt_self hR))
    simp only [Real.dist_eq, amp, add_zero, sub_zero, one_pow, div_one, one_mul] at hh
    linarith only [(abs_lt.mp hh).2]
  let J (j : ℕ) := ∫ x in logPrimeBox (fun _ : Fin 2 => (1 / 5 : ℝ)) (fun _ => 9 / 20),
    test x * affinePrimeGateRamp L c true j x * ∏ k, 1 / x k
  have hJ : Tendsto J atTop (𝓝 I) :=
    tendsto_integral_affinePrimeGateRamp (by norm_num : (0 : ℝ) < 1 / 5) L c hL test hcontTest true
  obtain ⟨j, hj⟩ := (hJ.eventually (gt_mem_nhds (by linarith : I < I + epsilon / 4))).exists
  let f (x : PairPoint) := test x * affinePrimeGateRamp L c true j x
  have hf : ContinuousOn f pairCube := hcontTest.mul (continuous_affinePrimeGateRamp L c true j).continuousOn
  let S (n : ℕ) := actualPrimeBoxTestSum n (fun _ : Fin 2 => (1 / 5 : ℝ)) (fun _ => 9 / 20) f
  have hS : Tendsto S atTop (𝓝 (J j)) := tendsto_actualPrimeBoxTestSum_cube (by norm_num) (by norm_num) f hf
  have hlogTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpowTop : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
  have hB : ∀ᶠ n : ℕ in atTop, S n < J j + epsilon / 4 ∧ 2 ≤ n ∧
      ((j : ℝ) + 1) * Real.log 2 / r ≤ Real.log (n : ℝ) ∧ 2 + 1 / r ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    exact (hS.eventually (gt_mem_nhds (by linarith : J j < J j + epsilon / 4))).and
      ((eventually_ge_atTop 2).and ((hlogTop.eventually (eventually_ge_atTop _)).and
        (hpowTop.eventually (eventually_ge_atTop _))))
  obtain ⟨B, hB⟩ := eventually_atTop.mp hB
  refine ⟨2 * (max 2 B : ℕ), by
    have hh : (2 : ℝ) ≤ (max 2 B : ℕ) := by exact_mod_cast le_max_left 2 B
    linarith only [hh], ?_⟩
  intro U hU P hP
  have hU1 : 1 < U := by
    have hh : (2 : ℝ) ≤ (max 2 B : ℕ) := by exact_mod_cast le_max_left 2 B
    linarith only [hh, hU]
  let n := dyadicFloor U
  obtain ⟨hnU, hUn⟩ := dyadicFloor_bounds hU1
  have hnB : B ≤ n := by
    have hh : (max 2 B : ℕ) < (n : ℝ) := by linarith only [hU, hUn]
    exact (le_max_right 2 B).trans (by exact_mod_cast hh.le)
  obtain ⟨hSn, hn2, hlog, hpow⟩ := hB n hnB
  have hn1 : 1 < n := by omega
  have hn0r : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln := Real.log_pos (by exact_mod_cast hn1 : (1 : ℝ) < n)
  have hlU := Real.log_pos hU1
  let cscale := Real.log U / Real.log (n : ℝ)
  have hscale1 : 1 ≤ cscale := (one_le_div hln).mpr (Real.log_le_log hn0r hnU)
  have hscaleR : cscale ≤ 1 + r / ((j : ℝ) + 1) := by
    have hj1 : 0 < (j : ℝ) + 1 := by positivity
    have hh := (div_le_iff₀ hr).mp hlog
    have hh' : Real.log 2 ≤ r * Real.log (n : ℝ) / ((j : ℝ) + 1) := by
      apply (le_div_iff₀ hj1).mpr
      nlinarith only [hh]
    have hlogUn := Real.log_lt_log (zero_lt_one.trans hU1) hUn
    rw [Real.log_mul (by norm_num) hn0r.ne'] at hlogUn
    apply (div_le_iff₀ hln).mpr
    linarith only [hh', hlogUn, show (1 + r / ((j : ℝ) + 1)) * Real.log (n : ℝ) =
      Real.log (n : ℝ) + r * Real.log (n : ℝ) / ((j : ℝ) + 1) by ring]
  have hscale : cscale ≤ 1 + r := hscaleR.trans
    (add_le_add le_rfl (div_le_self hr.le (le_add_of_nonneg_left (Nat.cast_nonneg j))))
  let A := actualPrimeBoxTuples n (fun _ : Fin 2 => (1 / 5 : ℝ)) (fun _ => 9 / 20)
  let x (p : ℕ × ℕ) := actualPrimeTupleLog n (pairTuple p)
  have hpoint (p : ℕ × ℕ) : x p = cscale • pairPointAt U p := by
    funext k
    have hh (s : ℕ) : Real.log (s : ℝ) / Real.log (n : ℝ) =
        cscale * (Real.log (s : ℝ) / Real.log U) := by
      unfold cscale
      field_simp [hlU.ne', hln.ne']
    fin_cases k
    · exact hh p.1
    · exact hh p.2
  have hcoords (p : ℕ × ℕ) (hp : p ∈ P) (k : Fin 2) := (hP p hp).2.2.1 k
  have hupper (p : ℕ × ℕ) (hp : p ∈ P) : ∀ k, x p k < 9 / 20 := by
    intro k
    obtain ⟨hl', hu⟩ := hcoords p hp k
    have hl : 0 < pairPointAt U p k := (by norm_num : (0 : ℝ) < 50 / 227).trans_le hl'
    rw [hpoint]
    change cscale * pairPointAt U p k < 9 / 20
    calc
      _ ≤ (1 + r) * pairPointAt U p k := mul_le_mul_of_nonneg_right hscale hl.le
      _ ≤ (1 + 1 / 12) * (25 / 61) := mul_le_mul (add_le_add le_rfl hr12) hu.le hl.le (by positivity)
      _ < _ := by norm_num
  have hmono (p : ℕ × ℕ) (hp : p ∈ P) (k : Fin 2) : pairPointAt U p k ≤ x p k := by
    rw [hpoint]
    exact le_mul_of_one_le_left ((by norm_num : (0 : ℝ) ≤ 50 / 227).trans (hcoords p hp k).1) hscale1
  have hlower (p : ℕ × ℕ) (hp : p ∈ P) (k : Fin 2) : (1 / 5 : ℝ) ≤ x p k := by
    exact ((by norm_num : (1 / 5 : ℝ) ≤ 50 / 227).trans (hcoords p hp k).1).trans (hmono p hp k)
  have hsmall (p : ℕ × ℕ) (hp : p ∈ P) (k : Fin 2) : (2 : ℝ) + 1 / r ≤ pairTuple p k := by
    have hprime (l : Fin 2) : (pairTuple p l).Prime := by fin_cases l; exact (hP p hp).1; exact (hP p hp).2.1
    exact hpow.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1.le) (hlower p hp k)).trans_eq
      (actualPrimeTupleLog_rpow hn1 (pairTuple p) (fun l => (hprime l).pos) k))
  have hmaps (p : ℕ × ℕ) (hp : p ∈ P) : pairTuple p ∈ A := by
    apply (mem_actualPrimeBoxTuples_log_iff hn1 _ _ _).2
    refine ⟨?_, mem_logPrimeBox.mpr (fun k => ⟨hlower p hp k, hupper p hp k⟩)⟩
    intro k
    have hprime : (pairTuple p k).Prime := by fin_cases k; exact (hP p hp).1; exact (hP p hp).2.1
    refine ⟨hprime, ?_⟩
    intro hd
    have heq := Nat.prime_eq_prime_of_dvd_pow hprime Nat.prime_two hd
    have hh := hsmall p hp k
    rw [heq, Nat.cast_ofNat] at hh
    linarith only [hh, one_div_pos.mpr hr]
  have hramp (p : ℕ × ℕ) (hp : p ∈ P) : (1 - r) ^ 4 ≤ affinePrimeGateRamp L c true j (x p) := by
    rw [show (1 - r) ^ 4 = ∏ _k : Fin 4, (1 - r) by simp, affinePrimeGateRamp]
    apply Finset.prod_le_prod (fun _ _ => hr1.le)
    intro k _
    simp only [if_true]
    apply le_max_of_le_right
    apply le_min (by linarith only [hr])
    have hh : L k (x p) ≤ c k + r / ((j : ℝ) + 1) := by
      rw [hpoint, map_smul, smul_eq_mul]
      have hkc := (hP p hp).2.2.2 k
      have hs := mul_le_mul_of_nonneg_left hkc (zero_le_one.trans hscale1)
      have hm := mul_le_mul_of_nonneg_left (hc k) (sub_nonneg.mpr hscale1)
      nlinarith only [hs, hm, hscaleR]
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ (j : ℝ) + 1 by positivity)
    have hj0 : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_add, mul_div_cancel₀ _ hj0] at hh'
    linarith only [hh']
  have hfac (a' : ℝ) (hp : 2 + 1 / r ≤ a') : 1 / (a' - shift) ≤ (1 + r) * (1 / (a' - 1)) := by
    refine (one_div_le_one_div_of_le (by linarith only [hp, one_div_pos.mpr hr])
      (sub_le_sub_left hshift _)).trans ?_
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by linarith only [hp, one_div_pos.mpr hr]) (by linarith only [hp, one_div_pos.mpr hr])).mpr
    have hh := (div_le_iff₀ hr).mp (show 1 / r ≤ a' - 2 by linarith only [hp])
    nlinarith only [hh]
  let g (v : Fin 2 → ℕ) := (∏ k, 1 / ((v k : ℝ) - 1)) * f (actualPrimeTupleLog n v)
  have hg (v : Fin 2 → ℕ) (hv : v ∈ A) : 0 ≤ g v := by
    obtain ⟨hprime, hx⟩ := (mem_actualPrimeBoxTuples_log_iff hn1 _ _ _).mp hv
    unfold g f
    exact mul_nonneg (Finset.prod_nonneg (fun k _ => one_div_nonneg.mpr (by
      exact sub_nonneg.mpr (by exact_mod_cast (hprime k).1.one_lt.le))))
      (mul_nonneg (hnonneg _ (Set.mem_univ_pi.mpr (fun k =>
        ⟨(mem_logPrimeBox.mp hx k).1, (mem_logPrimeBox.mp hx k).2.le⟩)))
        (affinePrimeGateRamp_bounds L c true j _).1)
  have hweight (p : ℕ × ℕ) (hp : p ∈ P) :
      (1 / ((p.1 : ℝ) - shift) * (1 / ((p.2 : ℝ) - shift))) * test (pairPointAt U p) ≤
        amp r * g (pairTuple p) := by
    have h₀ : (2 : ℝ) + 1 / r ≤ p.1 := hsmall p hp 0
    have h₁ : (2 : ℝ) + 1 / r ≤ p.2 := hsmall p hp 1
    have w₀ : 0 ≤ 1 / ((p.1 : ℝ) - 1) := one_div_nonneg.mpr (by linarith only [h₀, one_div_pos.mpr hr])
    have w₁ : 0 ≤ 1 / ((p.2 : ℝ) - 1) := one_div_nonneg.mpr (by linarith only [h₁, one_div_pos.mpr hr])
    have w₂ : 0 ≤ 1 / ((p.2 : ℝ) - shift) := one_div_nonneg.mpr
      (by linarith only [h₁, hshift, one_div_pos.mpr hr])
    have hpbox : pairPointAt U p ∈ pairCube := Set.mem_univ_pi.mpr (fun k =>
      ⟨(by norm_num : (1 / 5 : ℝ) ≤ 50 / 227).trans (hcoords p hp k).1,
        (hcoords p hp k).2.le.trans (by norm_num)⟩)
    have hxbox : x p ∈ pairCube := Set.mem_univ_pi.mpr (fun k => ⟨hlower p hp k, (hupper p hp k).le⟩)
    have hw := hmonotone _ hpbox _ hxbox (hmono p hp)
    have hpnon := hnonneg _ hpbox
    have hxnon := hnonneg _ hxbox
    have hs := mul_le_mul (hfac _ h₀) (hfac _ h₁) w₂ (mul_nonneg (by positivity) w₀)
    simp only [g, Fin.prod_univ_two]
    change _ ≤ amp r * ((1 / ((p.1 : ℝ) - 1) * (1 / ((p.2 : ℝ) - 1))) * f (x p))
    calc
      _ ≤ (((1 + r) * (1 / ((p.1 : ℝ) - 1))) * ((1 + r) * (1 / ((p.2 : ℝ) - 1)))) * test (x p) :=
        mul_le_mul hs hw hpnon (by positivity)
      _ = amp r * ((1 / ((p.1 : ℝ) - 1) * (1 / ((p.2 : ℝ) - 1))) * (test (x p) * (1 - r) ^ 4)) := by
        unfold amp
        field_simp [hr1.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hramp p hp) hxnon) (mul_nonneg w₀ w₁)) ha
  calc
    _ ≤ ∑ p ∈ P, amp r * g (pairTuple p) := Finset.sum_le_sum hweight
    _ = amp r * ∑ v ∈ P.map pairTuple, g v := by rw [Finset.sum_map, ← Finset.mul_sum]
    _ ≤ amp r * S n := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v hv => by obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hv; exact hmaps p hp)
      (fun v hv _ => hg v hv)) ha
    _ ≤ amp r * (I + epsilon / 2) := mul_le_mul_of_nonneg_left (by linarith only [hSn, hj]) ha
    _ ≤ _ := hbudget

/-- Closed affine gates admit the inclusive finite endpoints of the ordinary
pair windows. The associated integral remains on the original open domain. -/
def ordinaryPairClosed (i : Fin 2) (x : Fin 2 → ℝ) : Prop :=
  ∀ j, pairForms i j x ≤ pairBounds i j

theorem ordinaryPairClosed_iff (i : Fin 2) (x : Fin 2 → ℝ) :
    ordinaryPairClosed i x ↔
      if i = 0 then 50 / 227 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ 10 / 29 ∧ 2 * x 0 + x 1 ≤ 1
      else 50 / 227 ≤ x 0 ∧ x 0 ≤ 100 / 353 ∧ 10 / 29 ≤ x 1 ∧ x 1 ≤ 25 / 61 := by
  fin_cases i <;> norm_num [ordinaryPairClosed, pairForms, pairBounds, firstCoord,
    secondCoord, Fin.forall_fin_succ]

theorem exists_ordinaryPairHarmonic_upper (i : Fin 2) (epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ U : ℝ, T ≤ U → ∀ P : Finset (ℕ × ℕ),
      (∀ p ∈ P, p.1.Prime ∧ p.2.Prime ∧ ordinaryPairClosed i (pairPointAt U p) ∧
        ∀ k, pairPointAt U p k < 25 / 61) →
      ∑ p ∈ P, ordinaryPairWeight U p ≤ manuscriptWSeedOrdinaryPairIntegral i + epsilon := by
  have hn (x : PairPoint) (hx : x ∈ pairCube) : 0 ≤ pairTest x :=
    pairTest_nonneg (Set.mem_univ_pi.mp hx 0).2 (Set.mem_univ_pi.mp hx 1).2
  have hm (x : PairPoint) (_hx : x ∈ pairCube) (y : PairPoint) (hy : y ∈ pairCube)
      (hxy : ∀ k, x k ≤ y k) : pairTest x ≤ pairTest y := by
    have hy₀ := (Set.mem_univ_pi.mp hy 0).2
    have hy₁ := (Set.mem_univ_pi.mp hy 1).2
    exact one_div_le_one_div_of_le (by linarith only [hy₀, hy₁]) (by linarith only [hxy 0, hxy 1])
  obtain ⟨T, hT, h⟩ := exists_affinePairHarmonic_upper (pairForms i) (pairBounds i)
    (pairForms_ne_zero i) (pairBounds_le_one i) pairTest pairTest_continuous hn hm 2 epsilon le_rfl heps
  rw [pairIntegral_eq_cube] at h
  refine ⟨T, hT, fun U hU P hp => h U hU P ?_⟩
  intro p hmem
  obtain ⟨h₁, h₂, hgate, htop⟩ := hp p hmem
  refine ⟨h₁, h₂, fun k => ⟨?_, htop k⟩, hgate⟩
  have hg := (ordinaryPairClosed_iff i (pairPointAt U p)).mp hgate
  fin_cases i <;> fin_cases k <;> dsimp only [Fin.isValue, if_true, if_false] at hg
  · exact hg.1
  · exact hg.1.trans hg.2.1
  · exact hg.1
  · exact (by norm_num : (50 / 227 : ℝ) ≤ 10 / 29).trans hg.2.2.1

private theorem exists_pairHarmonic_upper (i : Fin 2) (epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ U : ℝ, T ≤ U → ∀ P : Finset (ℕ × ℕ),
      (∀ p ∈ P, p.1.Prime ∧ p.2.Prime ∧ pairPointAt U p ∈ pairOrdinaryDomain i) →
      ∑ p ∈ P, ordinaryPairWeight U p ≤ manuscriptWSeedOrdinaryPairIntegral i + epsilon := by
  obtain ⟨T, hT, h⟩ := exists_ordinaryPairHarmonic_upper i epsilon heps
  refine ⟨T, hT, fun U hU P hp => h U hU P ?_⟩
  intro p hmem
  obtain ⟨h₁, h₂, hx⟩ := hp p hmem
  obtain ⟨_, _, hu₁, hu₂⟩ := pair_domain_bounds hx
  rw [pairOrdinaryDomain_eq_gates] at hx
  exact ⟨h₁, h₂, fun j => (hx j).le, Fin.forall_fin_two.mpr ⟨hu₁, hu₂⟩⟩

/-- The two original open moving-cutoff domains. -/
def manuscriptWSeedMovingPairDomain (j : Fin 2) : Set PairPoint :=
  if j.val = 0 then P2EnhancedSeedPairD7Domain.D7 else P2EnhancedSeedPairD8Geometry.D8

/-- The original ordinary pair kernel integrated over D7 or D8. -/
def manuscriptWSeedMovingPairIntegral (j : Fin 2) : ℝ :=
  ∫ x in manuscriptWSeedMovingPairDomain j, pairKernel x

theorem manuscriptWSeedMovingPairDomain_bounds {j : Fin 2} {x : Fin 2 → ℝ}
    (hx : x ∈ manuscriptWSeedMovingPairDomain j) :
    (50 / 227 : ℝ) < x 0 ∧ (50 / 227 : ℝ) < x 1 ∧ x 0 ≤ 10 / 29 ∧ x 1 ≤ 10 / 29 := by
  fin_cases j
  · obtain ⟨h₀, h₁, h₂⟩ := (P2EnhancedSeedPairD7Domain.D7_dictionary x).mp hx
    exact ⟨h₀, h₀.trans h₁, h₁.le.trans (h₂.le.trans (by norm_num [P2EnhancedSeedPairD7Domain.uHi])),
      h₂.le.trans (by norm_num [P2EnhancedSeedPairD7Domain.uHi])⟩
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := (P2EnhancedSeedPairD8Geometry.D8_dictionary x).mp hx
    exact ⟨h₀, (by norm_num [P2EnhancedSeedPairD8Geometry.vLo] : (50 / 227 : ℝ) ≤
      P2EnhancedSeedPairD8Geometry.vLo).trans_lt h₂,
      h₁.le.trans (by norm_num [P2EnhancedSeedPairD8Geometry.uHi]), h₃.le⟩

private def movingPairForms (j : Fin 2) : Fin 4 → PairForm :=
  if j.val = 0 then ![-firstCoord, firstCoord - secondCoord, secondCoord, -secondCoord]
  else ![-firstCoord, firstCoord, -secondCoord, secondCoord]

private def movingPairBounds (j : Fin 2) : Fin 4 → ℝ :=
  if j.val = 0 then ![-(50 / 227), 0, 100 / 353, -(50 / 227)]
  else ![-(50 / 227), 100 / 353, -(100 / 353), 10 / 29]

private theorem movingPairDomain_eq_gates (j : Fin 2) :
    manuscriptWSeedMovingPairDomain j = primeAffineGateRegion (movingPairForms j) (movingPairBounds j) := by
  ext x
  fin_cases j
  · change x ∈ P2EnhancedSeedPairD7Domain.D7 ↔ ∀ k, movingPairForms 0 k x < movingPairBounds 0 k
    rw [P2EnhancedSeedPairD7Domain.D7_dictionary]
    norm_num [movingPairForms, movingPairBounds, firstCoord, secondCoord, Fin.forall_fin_succ,
      P2EnhancedSeedPairD7Domain.uLo, P2EnhancedSeedPairD7Domain.uHi]
    intro h₀ h₁ _
    exact h₀.trans h₁
  · change x ∈ P2EnhancedSeedPairD8Geometry.D8 ↔ ∀ k, movingPairForms 1 k x < movingPairBounds 1 k
    rw [P2EnhancedSeedPairD8Geometry.D8_dictionary]
    norm_num [movingPairForms, movingPairBounds, firstCoord, secondCoord, Fin.forall_fin_succ,
      P2EnhancedSeedPairD8Geometry.uLo, P2EnhancedSeedPairD8Geometry.uHi,
      P2EnhancedSeedPairD8Geometry.vLo, P2EnhancedSeedPairD8Geometry.vHi]

/-- Closed gates for the finite moving-cutoff windows. The integral uses
the original open D7 and D8 domains. -/
def movingPairClosed (j : Fin 2) (x : Fin 2 → ℝ) : Prop :=
  ∀ k, movingPairForms j k x ≤ movingPairBounds j k

theorem movingPairClosed_iff (j : Fin 2) (x : Fin 2 → ℝ) :
    movingPairClosed j x ↔
      if j = 0 then 50 / 227 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ 100 / 353
      else 50 / 227 ≤ x 0 ∧ x 0 ≤ 100 / 353 ∧ 100 / 353 ≤ x 1 ∧ x 1 ≤ 10 / 29 := by
  fin_cases j <;> norm_num [movingPairClosed, movingPairForms, movingPairBounds, firstCoord,
    secondCoord, Fin.forall_fin_succ]
  intro h₀ h₁ _
  exact h₀.trans h₁

theorem exists_movingPairHarmonic_upper (j : Fin 2) (epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ U : ℝ, T ≤ U → ∀ P : Finset (ℕ × ℕ),
      (∀ p ∈ P, p.1.Prime ∧ p.2.Prime ∧ movingPairClosed j (pairPointAt U p)) →
      ∑ p ∈ P, ordinaryPairWeight U p ≤ manuscriptWSeedMovingPairIntegral j + epsilon := by
  have hL (k : Fin 4) : movingPairForms j k ≠ 0 := by
    intro h
    have hh := congrArg (fun A : PairForm => A ![1, 2]) h
    fin_cases j <;> fin_cases k <;> norm_num [movingPairForms, firstCoord, secondCoord] at hh
  have hc (k : Fin 4) : movingPairBounds j k ≤ 1 := by
    fin_cases j <;> fin_cases k <;> norm_num [movingPairBounds]
  have hn (x : PairPoint) (hx : x ∈ pairCube) : 0 ≤ pairTest x :=
    pairTest_nonneg (Set.mem_univ_pi.mp hx 0).2 (Set.mem_univ_pi.mp hx 1).2
  have hm (x : PairPoint) (_hx : x ∈ pairCube) (y : PairPoint) (hy : y ∈ pairCube)
      (hxy : ∀ k, x k ≤ y k) : pairTest x ≤ pairTest y := by
    have hy₀ := (Set.mem_univ_pi.mp hy 0).2
    have hy₁ := (Set.mem_univ_pi.mp hy 1).2
    exact one_div_le_one_div_of_le (by linarith only [hy₀, hy₁]) (by linarith only [hxy 0, hxy 1])
  obtain ⟨T, hT, h⟩ := exists_affinePairHarmonic_upper (movingPairForms j)
    (movingPairBounds j) hL hc pairTest pairTest_continuous hn hm 2 epsilon le_rfl heps
  have hsub : manuscriptWSeedMovingPairDomain j ⊆ logPrimeBox
      (fun _ : Fin 2 => (1 / 5 : ℝ)) (fun _ => 9 / 20) := by
    intro x hx
    obtain ⟨h₀, h₁, h₂, h₃⟩ := manuscriptWSeedMovingPairDomain_bounds hx
    exact mem_logPrimeBox.mpr (Fin.forall_fin_two.mpr
      ⟨⟨(by norm_num : (1 / 5 : ℝ) ≤ 50 / 227).trans h₀.le, h₂.trans_lt (by norm_num)⟩,
        ⟨(by norm_num : (1 / 5 : ℝ) ≤ 50 / 227).trans h₁.le, h₃.trans_lt (by norm_num)⟩⟩)
  rw [← movingPairDomain_eq_gates, Set.inter_eq_right.mpr hsub] at h
  have hk : (∫ x in manuscriptWSeedMovingPairDomain j, pairTest x * ∏ k, 1 / x k) =
      manuscriptWSeedMovingPairIntegral j := by
    unfold manuscriptWSeedMovingPairIntegral
    apply integral_congr_ae
    filter_upwards with x
    simp only [pairKernel, pairTest, Fin.prod_univ_two, div_eq_mul_inv, one_mul, mul_inv_rev]
    ring
  rw [hk] at h
  refine ⟨T, hT, fun U hU P hp => h U hU P ?_⟩
  intro p hmem
  obtain ⟨hp₁, hp₂, hgate⟩ := hp p hmem
  have hdata := (movingPairClosed_iff j (pairPointAt U p)).mp hgate
  refine ⟨hp₁, hp₂, ?_, hgate⟩
  fin_cases j
  · obtain ⟨h₀, hord, h₁⟩ := hdata
    exact Fin.forall_fin_two.mpr ⟨⟨h₀, (hord.trans h₁).trans_lt (by norm_num)⟩,
      ⟨h₀.trans hord, h₁.trans_lt (by norm_num)⟩⟩
  · obtain ⟨h₀, hu, hv, h₁⟩ := hdata
    exact Fin.forall_fin_two.mpr ⟨⟨h₀, hu.trans_lt (by norm_num)⟩,
      ⟨(by norm_num : (50 / 227 : ℝ) ≤ 100 / 353).trans hv, h₁.trans_lt (by norm_num)⟩⟩

/-- The same two-coordinate harmonic estimate as the other ordinary
pairs, on the strict original Gamma7 and Gamma8 domains. -/
theorem exists_manuscriptWSeedMovingPairHarmonic_upper (j : Fin 2) (epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ U : ℝ, T ≤ U → ∀ P : Finset (ℕ × ℕ),
      (∀ p ∈ P, p.1.Prime ∧ p.2.Prime ∧ pairPointAt U p ∈ manuscriptWSeedMovingPairDomain j) →
      ∑ p ∈ P, ordinaryPairWeight U p ≤ manuscriptWSeedMovingPairIntegral j + epsilon := by
  obtain ⟨T, hT, h⟩ := exists_movingPairHarmonic_upper j epsilon heps
  refine ⟨T, hT, fun U hU P hp => h U hU P ?_⟩
  intro p hmem
  obtain ⟨h₁, h₂, hx⟩ := hp p hmem
  rw [movingPairDomain_eq_gates] at hx
  exact ⟨h₁, h₂, fun k => (hx k).le⟩

private def cornerForms : Fin 4 → PairForm :=
  ![-firstCoord, firstCoord - secondCoord, secondCoord, -(secondCoord + (2 : ℝ) • firstCoord)]

private def cornerBounds : Fin 4 → ℝ := ![-(50 / 227), 0, 10 / 29, -1]

def manuscriptWSeedCornerDomain : Set PairPoint := primeAffineGateRegion cornerForms cornerBounds

theorem manuscriptWSeedCornerDomain_iff (x : Fin 2 → ℝ) :
    x ∈ manuscriptWSeedCornerDomain ↔ 50 / 227 < x 0 ∧ x 0 < x 1 ∧ x 1 < 10 / 29 ∧ 1 < x 1 + 2 * x 0 := by
  change (∀ j, cornerForms j x < cornerBounds j) ↔ _
  norm_num [cornerForms, cornerBounds, firstCoord, secondCoord, Fin.forall_fin_succ]

/-- The original D5- integral. Its switching wall has zero volume. -/
def manuscriptWSeedCornerIntegral : ℝ := ∫ x in manuscriptWSeedCornerDomain, 1 / (x 0 * x 1)

theorem exists_cornerHarmonic_upper (epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ U : ℝ, T ≤ U → ∀ P : Finset (ℕ × ℕ),
      (∀ p ∈ P, p.1.Prime ∧ p.2.Prime ∧
        let u := Real.log (p.1 : ℝ) / Real.log U
        let v := Real.log (p.2 : ℝ) / Real.log U
        50 / 227 ≤ u ∧ u < v ∧ v < 10 / 29 ∧ 1 ≤ v + 2 * u) →
      ∑ p ∈ P, 1 / ((p.1 : ℝ) * p.2) ≤ manuscriptWSeedCornerIntegral + epsilon := by
  have hL (j : Fin 4) : cornerForms j ≠ 0 := by
    intro h
    have hh := congrArg (fun A : PairForm => A ![1, 2]) h
    fin_cases j <;> norm_num [cornerForms, firstCoord, secondCoord] at hh
  have hc (j : Fin 4) : cornerBounds j ≤ 1 := by fin_cases j <;> norm_num [cornerBounds]
  obtain ⟨T, hT, h⟩ := exists_affinePairHarmonic_upper cornerForms cornerBounds hL hc (fun _ => 1)
    continuousOn_const (fun _ _ => zero_le_one) (fun _ _ _ _ _ => le_rfl) 0 epsilon (by norm_num) heps
  have hsub : manuscriptWSeedCornerDomain ⊆
      logPrimeBox (fun _ : Fin 2 => (1 / 5 : ℝ)) (fun _ => 9 / 20) := by
    intro x hx
    obtain ⟨h₀, h₁, h₂, _⟩ := (manuscriptWSeedCornerDomain_iff x).mp hx
    exact mem_logPrimeBox.mpr (Fin.forall_fin_two.mpr
      ⟨⟨(by norm_num : (1 / 5 : ℝ) ≤ 50 / 227).trans h₀.le, h₁.trans (h₂.trans (by norm_num))⟩,
        ⟨(by norm_num : (1 / 5 : ℝ) ≤ 50 / 227).trans (h₀.trans h₁).le, h₂.trans (by norm_num)⟩⟩)
  have hI : (∫ x in logPrimeBox (fun _ : Fin 2 => (1 / 5 : ℝ)) (fun _ => 9 / 20) ∩
          primeAffineGateRegion cornerForms cornerBounds, (1 : ℝ) * ∏ k, 1 / x k) =
      manuscriptWSeedCornerIntegral := by
    change (∫ x in logPrimeBox (fun _ : Fin 2 => (1 / 5 : ℝ)) (fun _ => 9 / 20) ∩
          manuscriptWSeedCornerDomain, (1 : ℝ) * ∏ k, 1 / x k) = _
    rw [Set.inter_eq_right.mpr hsub, manuscriptWSeedCornerIntegral]
    apply integral_congr_ae
    filter_upwards with x
    simp [Fin.prod_univ_two, div_eq_mul_inv, mul_inv_rev, mul_comm]
  rw [hI] at h
  refine ⟨T, hT, ?_⟩
  intro U hU P hp
  have h' := h U hU P (fun p hm => by
    obtain ⟨hp₁, hp₂, hu, huv, hv, hwall⟩ := hp p hm
    change 50 / 227 ≤ pairPointAt U p 0 at hu
    change pairPointAt U p 0 < pairPointAt U p 1 at huv
    change pairPointAt U p 1 < 10 / 29 at hv
    change 1 ≤ pairPointAt U p 1 + 2 * pairPointAt U p 0 at hwall
    refine ⟨hp₁, hp₂, Fin.forall_fin_two.mpr ⟨⟨hu, huv.trans (hv.trans (by norm_num))⟩,
      ⟨hu.trans huv.le, hv.trans (by norm_num)⟩⟩, ?_⟩
    intro j
    fin_cases j <;> norm_num [cornerForms, cornerBounds, firstCoord, secondCoord] <;> linarith only [hu, huv, hv, hwall])
  simpa only [sub_zero, mul_one, one_div, mul_inv_rev, mul_comm] using h'

theorem exists_manuscriptWSeedCornerHarmonic_upper (epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ U : ℝ, T ≤ U → ∀ P : Finset (ℕ × ℕ),
      (∀ p ∈ P, p.1.Prime ∧ p.2.Prime ∧
        let u := Real.log (p.1 : ℝ) / Real.log U
        let v := Real.log (p.2 : ℝ) / Real.log U
        50 / 227 < u ∧ u < v ∧ v < 10 / 29 ∧ 1 ≤ v + 2 * u) →
      ∑ p ∈ P, 1 / ((p.1 : ℝ) * p.2) ≤ manuscriptWSeedCornerIntegral + epsilon := by
  obtain ⟨T, hT, h⟩ := exists_cornerHarmonic_upper epsilon heps
  refine ⟨T, hT, fun U hU P hP => h U hU P ?_⟩
  intro p hp
  obtain ⟨hp₁, hp₂, hu, huv, hv, hwall⟩ := hP p hp
  exact ⟨hp₁, hp₂, hu.le, huv, hv, hwall⟩

/-- The original ordinary doubleton mean is uniform over the actual
residual levels of all marked rows, before choosing the row subfamily. -/
theorem eventually_manuscriptWSeedCoprimePairTheta_le (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ (E : ℕ × ℕ → Prop), ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t,
      manuscriptWSeedCoprimePairTheta N t q ≤
        ((∑ i : Fin 2, manuscriptWSeedOrdinaryPairIntegral i) + epsilon) *
          Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1) := by
  have hT (i : Fin 2) := exists_pairHarmonic_upper i (epsilon / 2) (half_pos heps)
  choose T _ harm using hT
  have hUa : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [a])).comp tendsto_natCast_atTop_atTop
  have hEta : Tendsto (fun N : ℕ => (N : ℝ) ^ (a / (227 / 50))) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [a])).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4 : ℕ), hUa.eventually (eventually_ge_atTop (max (T 0) (T 1))),
    hEta.eventually (eventually_ge_atTop (3 : ℝ))] with N hN hNa hNeta
  intro E t ht q hq
  have hN1 : 1 < N := by omega
  let b := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let U := Q / (b : ℝ)
  let theta := Theta N Q {b} (fun _ => 1)
  obtain ⟨hb, hU, _, _, hcut, _⟩ := manuscriptWSeed_comparison_admitted hN1 ht hq
  change 1 < U at hU
  have hU0 := zero_lt_one.trans hU
  have hUfloor : (N : ℝ) ^ a ≤ U := by
    apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _) hU0.le
      (by norm_num : (0 : ℝ) < 1 / (227 / 50 : ℝ))).mp
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div]
    exact hcut
  have hli : 0 ≤ logarithmicIntegral N :=
    (by positivity : (0 : ℝ) ≤ N / (2 * Real.log (N : ℝ))).trans (box_trueLi_lower hN)
  have htheta : 0 ≤ theta := by
    have hC := (wuSingularSeries_pos _ (Nat.mul_pos hb (by omega : 0 < N))).le
    have hlog := (Real.log_pos hU).le
    simp only [theta, Theta, Finset.sum_singleton, one_mul]
    exact mul_nonneg (by positivity) (div_nonneg hC (mul_nonneg (Nat.cast_nonneg _) hlog))
  let m (p : ℕ × ℕ) := b * p.1 * p.2
  change (∑ i : Fin 2, ∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i,
      if (m p).Coprime N then Theta N Q {m p} (fun _ => 1) else 0) ≤ _
  calc
    _ ≤ ∑ i : Fin 2, theta * (manuscriptWSeedOrdinaryPairIntegral i + epsilon / 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_filter]
      let P := (manuscriptWSeedOrdinaryPairs N t q i).filter (fun p => (m p).Coprime N)
      have hdata (p : ℕ × ℕ) (hp : p ∈ P) := pair_member_domain hN1 ht hq (Finset.mem_filter.mp hp).1
      have hTU : T i ≤ U := by
        fin_cases i
        · exact ((le_max_left _ _).trans hNa).trans hUfloor
        · exact ((le_max_right _ _).trans hNa).trans hUfloor
      refine (show (∑ p ∈ P, Theta N Q {m p} (fun _ => 1)) ≤ theta * ∑ p ∈ P, ordinaryPairWeight U p from ?_).trans
        (mul_le_mul_of_nonneg_left (harm i U hTU P hdata) htheta)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp', hcop⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp₁, hp₂, hx⟩ := hdata p hp
      have hw := Finset.mem_filter.mp (Finset.mem_filter.mp hp').1
      have hsmall := (mem_primeWindow.mp (Finset.mem_product.mp hw.1).1).2.2.1
      have hp₁r : (2 : ℝ) < p.1 := (by norm_num : (2 : ℝ) < 3).trans_le (hNeta.trans (hcut.trans hsmall))
      have hp₂r : (2 : ℝ) < p.2 := hp₁r.trans (by exact_mod_cast hw.2.1)
      obtain ⟨_, _, hx₀, hx₁⟩ := pair_domain_bounds hx
      exact ordinaryPairTheta_le hN hb hU hp₁ hp₂ (by exact_mod_cast hp₁r) (by exact_mod_cast hp₂r) hcop
        (by linarith only [hx₀, hx₁])
    _ = _ := by simp only [Fin.sum_univ_two, theta]; ring

open P2EnhancedSingletonBaseIntegral (singletonBase) in
/-- The fixed ordinary integrals replace the corresponding actual row
means in the sixth-count lower estimate. The signed sums stay physical. -/
theorem exists_manuscriptRows_lower_of_ordinary_seed_integrals_with_long_remainders
    (epsilon delta betaMax : ℝ) (heps : 0 < epsilon) (hdelta : 0 < delta) (hMax : 0 < betaMax) :
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ beta < betaMax ∧ beta ^ 2 ≤ a / (227 / 50) ∧
    ∃ Dneg Dpos Dpair : ℝ, 0 < Dneg ∧ 0 < Dpos ∧ 0 < Dpair ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
      let base := 4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) -
        (∑ i, singletonBase (227 / 50) (args i))
      let J := ∑ i : Fin 2, manuscriptWSeedOrdinaryPairIntegral i
      (∑ t ∈ manuscriptRows N E,
        (sourceSieveCount N (t.1 * t.2) (t.1 * t.2 * N) (manuscriptSeedParentCutoff N t) : ℝ)) -
      ((base + J + epsilon) * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          (manuscriptWSeedPairLong N Dpair t q + manuscriptWSeedCornerAndSwitched N t q +
            manuscriptWSeedBaseLong N Dpos t q - manuscriptWSeedSingletonLong N beta Dneg t q))) / 5 -
        delta * singularNormalization N ≤ currentChenUpsilon6 N E := by
  let J := ∑ i : Fin 2, manuscriptWSeedOrdinaryPairIntegral i
  let f (r : ℝ) := r + (1 + r) * (J + r)
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  obtain ⟨R, hR, hclose⟩ := Metric.continuousAt_iff.mp hf epsilon heps
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hbudget : f r ≤ J + epsilon := by
    have h := hclose (x := r) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr]
      exact half_lt_self hR)
    simp only [Real.dist_eq, f, add_zero, one_mul, zero_add] at h
    linarith only [(abs_lt.mp h).2]
  obtain ⟨beta, hb, hb8, hbMax, hbEta, Dneg, Dpos, Dpair, hDneg, hDpos, hDpair, hseed⟩ :=
    exists_manuscriptRows_lower_of_ordinary_seed_with_long_remainders r delta betaMax hr hdelta hMax
  refine ⟨beta, hb, hb8, hbMax, hbEta, Dneg, Dpos, Dpair, hDneg, hDpos, hDpair, ?_⟩
  filter_upwards [hseed, eventually_manuscriptWSeedCoprimePairTheta_le r hr, eventually_ge_atTop (4 : ℕ)]
    with N hseedN hmean hN
  intro he E
  let mass := ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
    Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)
  have hmass : 0 ≤ mass := by
    apply Finset.sum_nonneg
    intro t ht
    apply Finset.sum_nonneg
    intro q hq
    obtain ⟨hb', hR', _, _, _, _⟩ := manuscriptWSeed_comparison_admitted (by omega : 1 < N) ht hq
    have hli : 0 ≤ logarithmicIntegral N :=
      (by positivity : (0 : ℝ) ≤ N / (2 * Real.log (N : ℝ))).trans (box_trueLi_lower hN)
    have hC := (wuSingularSeries_pos _ (Nat.mul_pos hb' (by omega : 0 < N))).le
    simp only [Theta, Finset.sum_singleton, one_mul]
    exact mul_nonneg (by positivity) (div_nonneg hC (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos hR').le))
  have hpair := Finset.sum_le_sum (s := manuscriptRows N E) (fun t ht =>
    Finset.sum_le_sum (s := manuscriptWSeedPrimes N t) (fun q hq => hmean E t ht q hq))
  simp only [← Finset.mul_sum] at hpair
  have hm := mul_le_mul_of_nonneg_left hpair (by positivity : 0 ≤ 1 + r)
  have hpaid := mul_le_mul_of_nonneg_right hbudget hmass
  have hs := hseedN he E
  dsimp only at hs ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs ⊢
  dsimp only [f, J, mass] at hpaid
  linarith only [hs, hm, hpaid]

end

end ImbalancedChen.P5U6CausalLevelGeometry
