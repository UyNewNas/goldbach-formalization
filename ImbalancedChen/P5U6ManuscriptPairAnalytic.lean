import ImbalancedChen.P5U6ManuscriptPositiveBase
import ImbalancedChen.P2SeedOmegaLiteralFibre

/-! The two fixed-cutoff pair counts of the actual W2 seed. The ordinary
upper on D5+ and D6 retains its physical modulus. The D5- cost, including
the switching equality, is kept for the positive product bound. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Finset Filter Wu2008DoubleSieve
open scoped Classical BigOperators
open P5CausalPrimeCorrectionPayment (cutoff)
open P2EnhancedTwentyOneManuscript (manuscriptPair)
open P2EnhancedTwentyOneSameQWeighted (Theta)
open P2EnhancedTwentyOneTrimError (cleanCount)
open P2EnhancedLowerPrimeChildCarriers (physicalPrime parentProduct residualLevel)
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418 (logarithmicIntegral)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne (jr1965F_eq_of_le_three)

local notation "seedCutoff" => P2EnhancedTwentyOneSameQWeighted.cutoff

/-- The full literal pair domains of Gamma5 and Gamma6, in small/large order. -/
def manuscriptWSeedPairPrimes (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (i : Fin 2) : Finset (ℕ × ℕ) :=
  let b := t.1 * t.2 * q
  let z := seedCutoff (manuscriptPrimeLevel N t) b
  let lo := z ((![227 / 50, 29 / 10] : Fin 2 → ℝ) i)
  let hi := z ((![29 / 10, 61 / 25] : Fin 2 → ℝ) i)
  let smallLo := z (227 / 50)
  let smallHi := z ((![29 / 10, 353 / 100] : Fin 2 → ℝ) i)
  ((primeWindow 1 smallLo smallHi) ×ˢ (primeWindow 1 lo hi)).filter
    (fun p => p.1 < p.2 ∧ smallLo < (p.1 : ℝ) ∧ lo < (p.2 : ℝ))

def manuscriptWSeedOrdinaryPairs (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (i : Fin 2) : Finset (ℕ × ℕ) :=
  (manuscriptWSeedPairPrimes N t q i).filter fun p =>
    i = 1 ∨ (p.1 : ℝ) ^ 2 * p.2 < manuscriptPrimeLevel N t / (t.1 * t.2 * q : ℕ)

/-- The full positive pair cost divides at the physical switching wall. -/
theorem manuscriptWSeed_pair_terms_split (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (i : Fin 2) :
    let b := t.1 * t.2 * q
    let z := seedCutoff (manuscriptPrimeLevel N t) b
    let count (p : ℕ × ℕ) := cleanCount N b (b * p.1 * p.2) (z (227 / 50))
    manuscriptPair N b (z (227 / 50)) (z ((![29 / 10, 353 / 100] : Fin 2 → ℝ) i))
      (z ((![227 / 50, 29 / 10] : Fin 2 → ℝ) i)) (z ((![29 / 10, 61 / 25] : Fin 2 → ℝ) i)) =
      (∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i, count p) +
        ∑ p ∈ manuscriptWSeedPairPrimes N t q i \ manuscriptWSeedOrdinaryPairs N t q i, count p := by
  dsimp only
  unfold manuscriptWSeedOrdinaryPairs
  rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
  unfold manuscriptPair manuscriptWSeedPairPrimes
  simp only [Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_comm

/-- The finite wall is exactly the logarithmic D5 switching test. -/
theorem seed_pair_wall_iff {R : ℝ} {p : ℕ × ℕ}
    (hp₁ : 0 < p.1) (hp₂ : 0 < p.2) (hR : 1 < R) :
    let u := Real.log (p.1 : ℝ) / Real.log R
    let v := Real.log (p.2 : ℝ) / Real.log R
    (p.1 : ℝ) ^ 2 * p.2 < R ↔ v + 2 * u < 1 := by
  dsimp only
  have h₁ : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp₁
  have h₂ : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp₂
  have hl := Real.log_pos hR
  rw [← Real.log_lt_log_iff (mul_pos (sq_pos_of_pos h₁) h₂) (zero_lt_one.trans hR),
    Real.log_mul (pow_ne_zero _ h₁.ne') h₂.ne', Real.log_pow, ← mul_div_assoc, ← add_div,
    div_lt_iff₀ hl]
  norm_num [add_comm]

theorem manuscriptWSeed_pair_wall_iff {N : ℕ} {t : ℕ × ℕ} {q : ℕ} {p : ℕ × ℕ}
    (hp₁ : 0 < p.1) (hp₂ : 0 < p.2)
    (hR : 1 < manuscriptPrimeLevel N t / (t.1 * t.2 * q : ℕ)) :
    let R := manuscriptPrimeLevel N t / (t.1 * t.2 * q : ℕ)
    let u := Real.log (p.1 : ℝ) / Real.log R
    let v := Real.log (p.2 : ℝ) / Real.log R
    (p.1 : ℝ) ^ 2 * p.2 < R ↔ v + 2 * u < 1 :=
  seed_pair_wall_iff hp₁ hp₂ hR

/-- The inherited W2 parent ratio, in the physical residual coordinate
used by both the corner and the switched Buchstab masses. -/
theorem manuscriptWSeed_parent_rough_geometry {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t) :
    let b := t.1 * t.2 * q
    let U := manuscriptPrimeLevel N t / (b : ℝ)
    (N : ℝ) ^ a < U ∧ 2 ≤ Real.log ((N : ℝ) / (b : ℝ)) / Real.log U := by
  let b := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let U := Q / (b : ℝ)
  let x := currentChenUpsilon6LogCoordinates N t
  let T := x 1 + x 0 + physicalPrime N q
  let L := P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q [t.2, t.1, q]
  let alpha := Real.log ((N : ℝ) / (b : ℝ)) / Real.log U
  obtain ⟨hb, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted hN ht hq
  change 1 < U at hU
  have hU0 := zero_lt_one.trans hU
  have hlogU := Real.log_pos hU
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 := zero_lt_one.trans hN1
  have hlogN := Real.log_pos hN1
  have hq' := (manuscriptWSeed_prefix_prime_coprime hN ht hq 2).1
  have ht₁ := (manuscriptWSeed_prefix_prime_coprime hN ht hq 0).1
  have ht₂ := (manuscriptWSeed_prefix_prime_coprime hN ht hq 1).1
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq'.ne_zero
  have ht₁0 : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht₁.ne_zero
  have ht₂0 : (t.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht₂.ne_zero
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hbLog : Real.log (b : ℝ) = Real.log (t.1 : ℝ) + Real.log (t.2 : ℝ) + Real.log (q : ℝ) := by
    simp only [b, Nat.cast_mul, Real.log_mul (mul_ne_zero ht₁0 ht₂0) hq0, Real.log_mul ht₁0 ht₂0]
  have hT : T = Real.log (b : ℝ) / Real.log N := by
    rw [hbLog]
    simp only [T, x, currentChenUpsilon6LogCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one,
      physicalPrime, add_div]
    ring
  have hL : L = Real.log U / Real.log N := by
    have hprod : parentProduct [t.2, t.1, q] = b := by
      simp only [parentProduct, b, List.prod_cons, List.prod_nil, mul_one, Nat.mul_assoc, Nat.mul_left_comm]
    simp only [L, U, P2EnhancedLowerPrimeChildGeometry.physicalLevel, residualLevel, hprod]
  have hgeometry := manuscriptWSeed_feedback_level hN ht hq
  refine ⟨?_, ?_⟩
  · have hlarge : a < L := hgeometry.2.1
    rw [hL] at hlarge
    apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hN0 _) hU0).mp
    rw [Real.log_rpow hN0]
    exact (lt_div_iff₀ hlogN).mp hlarge
  · have ha : 2 ≤ (1 - T) / L := hgeometry.2.2.2
    change 2 ≤ alpha
    rw [hT, hL] at ha
    unfold alpha
    rw [Real.log_div hN0.ne' hb0]
    have heq : (1 - Real.log (b : ℝ) / Real.log N) / (Real.log U / Real.log N) =
        (Real.log N - Real.log (b : ℝ)) / Real.log U := by
      field_simp [hlogN.ne', hlogU.ne']
    exact heq ▸ ha

/-- At the original cutoff the rough argument in the fifth positive
product, including its D5- wall, uses the inherited parent ratio. -/
theorem manuscriptWSeed_fifth_roughArgument_lower {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    {p : ℕ × ℕ} (hp : p ∈ manuscriptWSeedPairPrimes N t q 0) :
    let b := t.1 * t.2 * q
    let m := b * p.1 * p.2
    let z := seedCutoff (manuscriptPrimeLevel N t) b (227 / 50)
    (4313 / 725 : ℝ) ≤ Real.log ((N : ℝ) / (m : ℝ)) / Real.log z := by
  let b := t.1 * t.2 * q
  let m := b * p.1 * p.2
  let Q := manuscriptPrimeLevel N t
  let U := Q / (b : ℝ)
  let z := seedCutoff Q b (227 / 50)
  let alpha := Real.log ((N : ℝ) / (b : ℝ)) / Real.log U
  have ha' : 2 ≤ alpha := (manuscriptWSeed_parent_rough_geometry hN ht hq).2
  obtain ⟨hb, hU, _, _, _, _⟩ := manuscriptWSeed_comparison_admitted hN ht hq
  change 1 < U at hU
  have hU0 := zero_lt_one.trans hU
  have hlogU := Real.log_pos hU
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 := zero_lt_one.trans hN1
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hp' := Finset.mem_filter.mp hp
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp'.1
  have hp₁prime := (mem_primeWindow.mp hp₁).1
  have hp₂prime := (mem_primeWindow.mp hp₂).1
  have hp₁0 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₁prime.ne_zero
  have hp₂0 : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂prime.ne_zero
  have hp₂top := (mem_primeWindow.mp hp₂).2.2.2.le
  change (p.2 : ℝ) ≤ U ^ (1 / (29 / 10 : ℝ)) at hp₂top
  have hp₁top : (p.1 : ℝ) ≤ U ^ (1 / (29 / 10 : ℝ)) :=
    (by exact_mod_cast hp'.2.1.le : (p.1 : ℝ) ≤ p.2).trans hp₂top
  have hle (r : ℕ) (hr : r.Prime) (htop : (r : ℝ) ≤ U ^ (1 / (29 / 10 : ℝ))) :
      Real.log (r : ℝ) / Real.log U ≤ P2SeedOmegaLiteralFibre.a2 := by
    have hh := Real.log_le_log (Nat.cast_pos.mpr hr.pos) htop
    rw [Real.log_rpow hU0] at hh
    exact (div_le_iff₀ hlogU).mpr (by norm_num [P2SeedOmegaLiteralFibre.a2] at hh ⊢; exact hh)
  have hzLog : Real.log z = (1 / (227 / 50 : ℝ)) * Real.log U := Real.log_rpow hU0 _
  have hmLog : Real.log (m : ℝ) = Real.log (b : ℝ) + Real.log (p.1 : ℝ) + Real.log (p.2 : ℝ) := by
    simp only [m, Nat.cast_mul, Real.log_mul (mul_ne_zero hb0 hp₁0) hp₂0, Real.log_mul hb0 hp₁0]
  have hm0 : (m : ℝ) ≠ 0 := by simpa only [m, Nat.cast_mul] using mul_ne_zero (mul_ne_zero hb0 hp₁0) hp₂0
  change (4313 / 725 : ℝ) ≤ Real.log ((N : ℝ) / (m : ℝ)) / Real.log z
  have h := P2SeedOmegaLiteralFibre.bad_argument_lower ha' (hle p.1 hp₁prime hp₁top) (hle p.2 hp₂prime hp₂top)
  refine h.trans_eq ?_
  change (227 / 50 : ℝ) * (Real.log ((N : ℝ) / (b : ℝ)) / Real.log U -
      Real.log (p.1 : ℝ) / Real.log U - Real.log (p.2 : ℝ) / Real.log U) = _
  rw [hzLog, Real.log_div hN0.ne' hb0, Real.log_div hN0.ne' hm0, hmLog]
  field_simp [hlogU.ne']
  ring

/-- The actual ordinary comparison uses the original cutoff or the smaller
cutoff with child argument two, at the same total Q. -/
def manuscriptWSeedPairUpperCutoff (N : ℕ) (t : ℕ × ℕ) (q : ℕ) (p : ℕ × ℕ) : ℝ :=
  let b := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  min (seedCutoff Q b (227 / 50)) ((Q / (b * p.1 * p.2 : ℕ)) ^ (1 / 2 : ℝ))

/-- Child geometry for the ordinary pair sieve at the same total level. -/
theorem seed_pair_geometry {N b : ℕ} {Q : ℝ} {p : ℕ × ℕ} (hN : 1 < N) (hb : 0 < b)
    (hU : 1 < Q / (b : ℝ)) (hQN : Q ≤ N)
    (hcut : (N : ℝ) ^ (a / (227 / 50)) ≤ seedCutoff Q b (227 / 50))
    (hp₁ : p.1.Prime) (hp₂ : p.2.Prime) (hp₁z : seedCutoff Q b (227 / 50) ≤ p.1)
    (horder : (p.1 : ℝ) ≤ p.2) (hp₂top : (p.2 : ℝ) ≤ (Q / (b : ℝ)) ^ (25 / 61 : ℝ)) :
    let m := b * p.1 * p.2
    let R := Q / (m : ℝ)
    let z := seedCutoff Q b (227 / 50)
    let y := min z (R ^ (1 / 2 : ℝ))
    0 < m ∧ m ≤ N ∧ 1 < R ∧ R ≤ N ∧ (N : ℝ) ^ (a / 20) ≤ y ∧ y ≤ z ∧
      y ≤ R ∧ 2 ≤ Real.log R / Real.log y ∧ Real.log R / Real.log y ≤ 3 := by
  let U := Q / (b : ℝ)
  let m := b * p.1 * p.2
  let R := Q / (m : ℝ)
  let z := seedCutoff Q b (227 / 50)
  let y := min z (R ^ (1 / 2 : ℝ))
  have hU0 := zero_lt_one.trans hU
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogN := Real.log_pos hNr
  have hlogU := Real.log_pos hU
  have hz : z = U ^ (50 / 227 : ℝ) := by
    change U ^ (1 / (227 / 50 : ℝ)) = _
    congr 1
    norm_num
  have hzlog : Real.log z = (50 / 227 : ℝ) * Real.log U := by rw [hz, Real.log_rpow hU0]
  have hzpos : 0 < z := by rw [hz]; exact Real.rpow_pos_of_pos hU0 _
  have hUfloor : a * Real.log N ≤ Real.log U := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _) hcut
    rw [Real.log_rpow (zero_lt_one.trans hNr), hzlog] at h
    linarith only [h]
  have hp₁pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp₁.pos
  have hp₂pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr hp₂.pos
  have hlogp₁ := Real.log_le_log hzpos hp₁z
  have hlogp₂ := Real.log_le_log hzpos (hp₁z.trans horder)
  have hp₁upper := Real.log_le_log hp₁pos (horder.trans hp₂top)
  have hp₂upper := Real.log_le_log hp₂pos hp₂top
  rw [Real.log_rpow hU0] at hp₁upper hp₂upper
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos hb hp₁.pos) hp₂.pos
  have hRm : R = U / (p.1 : ℝ) / (p.2 : ℝ) := by
    simp only [R, U, m, Nat.cast_mul, div_div, mul_assoc]
  have hR0 : 0 < R := by rw [hRm]; exact div_pos (div_pos hU0 hp₁pos) hp₂pos
  have hRlog : Real.log R = Real.log U - Real.log (p.1 : ℝ) - Real.log (p.2 : ℝ) := by
    rw [hRm, Real.log_div (div_pos hU0 hp₁pos).ne' hp₂pos.ne', Real.log_div hU0.ne' hp₁pos.ne']
  rw [hzlog] at hlogp₁ hlogp₂
  have hRlow : (11 / 61 : ℝ) * Real.log U ≤ Real.log R := by
    rw [hRlog]
    linarith only [hp₁upper, hp₂upper]
  have hRhigh : Real.log R ≤ (127 / 227 : ℝ) * Real.log U := by
    rw [hRlog]
    linarith only [hlogp₁, hlogp₂]
  have hR : 1 < R := (Real.log_pos_iff hR0.le).mp
    ((by positivity : 0 < (11 / 61 : ℝ) * Real.log U).trans_le hRlow)
  have hmN : m ≤ N := by
    have h := (lt_div_iff₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).mp hR
    exact_mod_cast ((by simpa only [one_mul] using h.le : (m : ℝ) ≤ Q).trans hQN)
  have hRN : R ≤ N := P2EnhancedCollisionThetaPayment.residual_level_le_N hm hQN
  have hymin : y = min z (R ^ (1 / 2 : ℝ)) := rfl
  have hyfloor : (N : ℝ) ^ (a / 20) ≤ y := by
    rw [hymin, le_min_iff]
    refine ⟨(Real.rpow_le_rpow_of_exponent_le hNr.le (by norm_num [a])).trans hcut, ?_⟩
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _)
      (Real.rpow_pos_of_pos hR0 _)).mp
    rw [Real.log_rpow (zero_lt_one.trans hNr), Real.log_rpow hR0]
    linarith only [hRlow, hUfloor, mul_pos (by norm_num [a] : 0 < a) hlogN]
  have hy1 : 1 < y := (Real.one_lt_rpow hNr (by norm_num [a])).trans_le hyfloor
  have hylog := Real.log_pos hy1
  have hyz : y ≤ z := min_le_left _ _
  have hyR : y ≤ R ^ (1 / 2 : ℝ) := min_le_right _ _
  refine ⟨hm, hmN, hR, hRN, hyfloor, hyz,
    hyR.trans (Real.rpow_le_self_of_one_le hR.le (by norm_num)), ?_, ?_⟩
  · apply (le_div_iff₀ hylog).mpr
    have h := Real.log_le_log (zero_lt_one.trans hy1) hyR
    rw [Real.log_rpow hR0] at h
    linarith only [h]
  · apply (div_le_iff₀ hylog).mpr
    rw [hymin, min_def]
    split
    · rw [hzlog]
      linarith only [hRhigh, hlogU]
    · rw [Real.log_rpow hR0]
      linarith only [Real.log_pos hR]

private theorem pair_primes_geometry {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : ℕ × ℕ} (ht : t ∈ manuscriptRows N E) {q : ℕ} (hq : q ∈ manuscriptWSeedPrimes N t)
    {i : Fin 2} {p : ℕ × ℕ} (hp : p ∈ manuscriptWSeedPairPrimes N t q i) :
    let b := t.1 * t.2 * q
    let Q := manuscriptPrimeLevel N t
    let m := b * p.1 * p.2
    let R := Q / (m : ℝ)
    let z := seedCutoff Q b (227 / 50)
    let y := manuscriptWSeedPairUpperCutoff N t q p
    0 < m ∧ m ≤ N ∧ 1 < R ∧ R ≤ N ∧ (N : ℝ) ^ (a / 20) ≤ y ∧ y ≤ z ∧
      y ≤ (Nat.ceil (cutoff N) : ℝ) ∧ y ≤ R ∧ 2 ≤ Real.log R / Real.log y ∧
      Real.log R / Real.log y ≤ 3 := by
  let b := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let U := Q / (b : ℝ)
  let z := seedCutoff Q b (227 / 50)
  obtain ⟨hb, hU, hQN, _, hcut, htop⟩ := manuscriptWSeed_comparison_admitted hN ht hq
  change 1 < U at hU
  change (N : ℝ) ^ (a / (227 / 50)) ≤ z at hcut
  change z ≤ cutoff N at htop
  have hp' := Finset.mem_filter.mp hp
  have hslots := Finset.mem_product.mp hp'.1
  have hp₁ := mem_primeWindow.mp hslots.1
  have hp₂ := mem_primeWindow.mp hslots.2
  have hp₂top : (p.2 : ℝ) ≤ U ^ (25 / 61 : ℝ) := by
    have h := hp₂.2.2.2.le
    fin_cases i
    · refine h.trans ?_
      change U ^ (1 / (29 / 10 : ℝ)) ≤ _
      exact Real.rpow_le_rpow_of_exponent_le hU.le (by norm_num)
    · change (p.2 : ℝ) ≤ U ^ (1 / (61 / 25 : ℝ)) at h
      simpa only [show (1 / (61 / 25 : ℝ)) = 25 / 61 by norm_num] using h
  have horder : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast hp'.2.1.le
  obtain ⟨hm, hmN, hR, hRN, hyfloor, hyz, hyR, hslo, hshi⟩ :=
    seed_pair_geometry (p := p) hN hb hU hQN hcut hp₁.1 hp₂.1 hp₁.2.2.1 horder hp₂top
  exact ⟨hm, hmN, hR, hRN, hyfloor, hyz, hyz.trans (htop.trans (Nat.le_ceil _)),
    hyR, hslo, hshi⟩

/-- The actual D5+ and D6 counts take the ordinary upper at their child
levels. The main term and signed AP remainder use the same native weight. -/
theorem eventually_manuscriptWSeedOrdinaryPair_upper (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (E : ℕ × ℕ → Prop), ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t, ∀ i : Fin 2,
      let b := t.1 * t.2 * q
      let Q := manuscriptPrimeLevel N t
      let m (p : ℕ × ℕ) := b * p.1 * p.2
      ∀ p ∈ manuscriptWSeedOrdinaryPairs N t q i,
      cleanCount N b (m p) (seedCutoff Q b (227 / 50)) ≤
        (1 + epsilon) * Theta N Q {m p} (fun _ => 1) + nativeUpperRemainder N (m p) (Nat.ceil (cutoff N))
          (manuscriptWSeedPairUpperCutoff N t q p) (Q / (m p : ℝ)) := by
  obtain ⟨T, _, hden⟩ := nativeUpperDensity_bound (eta := a / 20) (by norm_num [a]) heps
  filter_upwards [eventually_ge_atTop (max 4 T)] with N hN
  intro hEven E t ht q hq i
  dsimp only
  intro p hp
  have hN4 := (le_max_left 4 T).trans hN
  have hN1 : 1 < N := by omega
  have hlogN := Real.log_pos (by exact_mod_cast hN1 : (1 : ℝ) < N)
  have hli : 0 ≤ logarithmicIntegral N :=
    (div_nonneg (Nat.cast_nonneg N) (by positivity : 0 ≤ 2 * Real.log (N : ℝ))).trans (box_trueLi_lower hN4)
  let b := t.1 * t.2 * q
  let Q := manuscriptPrimeLevel N t
  let m := b * p.1 * p.2
  let R := Q / (m : ℝ)
  let z := seedCutoff Q b (227 / 50)
  let y := manuscriptWSeedPairUpperCutoff N t q p
  let cap := Nat.ceil (cutoff N)
  let s := Real.log R / Real.log y
  obtain ⟨hm, hmN, hR, hRN, hyfloor, hyz, hycap, hyR, hslo, hshi⟩ :=
    pair_primes_geometry hN1 ht hq (Finset.mem_filter.mp hp).1
  have hone : wuUpperCoefficient s = 1 := by
    have hs : 0 < s := zero_lt_two.trans_le hslo
    rw [wuUpperCoefficient, jr1965F_eq_of_le_three (show s ≤ 3 from hshi)]
    field_simp [hs.ne', (Real.exp_pos _).ne']
  have hupper := hden N m cap ((le_max_right 4 T).trans hN) hEven hm hmN y R s
    hyfloor hycap hR hRN rfl hslo (hshi.trans (by norm_num))
  rw [hone] at hupper
  change cleanCount N b m z ≤ (1 + epsilon) * Theta N Q {m} (fun _ => 1) +
    nativeUpperRemainder N m cap y R
  calc
    _ ≤ logarithmicIntegral N / (Nat.totient m : ℝ) *
        actualSmallRosserPlusDensity (m * N) cap y R + nativeUpperRemainder N m cap y R :=
      cleanCount_le_nativeUpper N b m cap hyz hycap hR hyR
    _ ≤ logarithmicIntegral N / (Nat.totient m : ℝ) *
        ((1 + epsilon) * (4 * wuSingularSeries (m * N) / Real.log R)) + nativeUpperRemainder N m cap y R :=
      add_le_add (mul_le_mul_of_nonneg_left hupper (div_nonneg hli (Nat.cast_nonneg _))) le_rfl
    _ = _ := by
      simp only [Theta, Finset.sum_singleton, one_mul, R, div_eq_mul_inv, mul_inv_rev]
      ring

theorem eventually_manuscriptWSeedOrdinaryPairs_upper (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (E : ℕ × ℕ → Prop), ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t, ∀ i : Fin 2,
      let b := t.1 * t.2 * q
      let Q := manuscriptPrimeLevel N t
      let m (p : ℕ × ℕ) := b * p.1 * p.2
      (∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i, cleanCount N b (m p) (seedCutoff Q b (227 / 50))) ≤
        (1 + epsilon) * (∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i, Theta N Q {m p} (fun _ => 1)) +
        ∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i, nativeUpperRemainder N (m p) (Nat.ceil (cutoff N))
          (manuscriptWSeedPairUpperCutoff N t q p) (Q / (m p : ℝ)) := by
  filter_upwards [eventually_manuscriptWSeedOrdinaryPair_upper epsilon heps] with N h
  intro he E t ht q hq i
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (h he E t ht q hq i)

def manuscriptWSeedPairTheta (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  ∑ i : Fin 2, ∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i,
    Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q * p.1 * p.2} (fun _ => 1)

def manuscriptWSeedPairRemainder (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  ∑ i : Fin 2, ∑ p ∈ manuscriptWSeedOrdinaryPairs N t q i,
    let m := t.1 * t.2 * q * p.1 * p.2
    nativeUpperRemainder N m (Nat.ceil (cutoff N)) (manuscriptWSeedPairUpperCutoff N t q p)
      (manuscriptPrimeLevel N t / (m : ℝ))

open P2EnhancedTwentyOneManuscriptWords (manuscriptSwitched) in
/-- The D5- corner and the positive switched counts after the ordinary estimates. -/
def manuscriptWSeedCornerAndSwitched (N : ℕ) (t : ℕ × ℕ) (q : ℕ) : ℝ :=
  let b := t.1 * t.2 * q
  let z := seedCutoff (manuscriptPrimeLevel N t) b
  (∑ p ∈ manuscriptWSeedPairPrimes N t q 0 \ manuscriptWSeedOrdinaryPairs N t q 0,
    cleanCount N b (b * p.1 * p.2) (z (227 / 50))) +
  manuscriptSwitched N b (z (227 / 50)) (z (353 / 100)) (z (29 / 10)) (z (61 / 25)) (z (11 / 5))

open P2EnhancedSingletonBaseIntegral (singletonBase) in
/-- The ordinary pair mean enters the actual sixth-count lower bound with
its own physical error, while the D5- corner keeps its full count. -/
theorem exists_manuscriptRows_lower_of_ordinary_seed_and_pair_means
    (epsilon delta betaMax : ℝ) (heps : 0 < epsilon) (hdelta : 0 < delta) (hMax : 0 < betaMax) :
    ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 8 ∧ beta < betaMax ∧ beta ^ 2 ≤ a / (227 / 50) ∧
    ∃ Dneg Dpos : ℝ, 0 < Dneg ∧ 0 < Dpos ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ E : ℕ × ℕ → Prop,
      let args : Fin 3 → ℝ := ![11 / 5, 29 / 10, 61 / 25]
      let base := 4 * wuUpperCoefficient (227 / 50) + wuUpperCoefficient (353 / 100) -
        (∑ i, singletonBase (227 / 50) (args i))
      (∑ t ∈ manuscriptRows N E,
        (sourceSieveCount N (t.1 * t.2) (t.1 * t.2 * N) (manuscriptSeedParentCutoff N t) : ℝ)) -
      ((base + epsilon) * (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          Theta N (manuscriptPrimeLevel N t) {t.1 * t.2 * q} (fun _ => 1)) +
        (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
          ((1 + epsilon) * manuscriptWSeedPairTheta N t q + manuscriptWSeedPairRemainder N t q +
            manuscriptWSeedCornerAndSwitched N t q + manuscriptWSeedBaseLong N Dpos t q -
            manuscriptWSeedSingletonLong N beta Dneg t q))) / 5 -
        delta * singularNormalization N ≤ currentChenUpsilon6 N E := by
  obtain ⟨beta, hb, hb8, hbMax, hbEta, Dneg, Dpos, hDneg, hDpos, hseed⟩ :=
    exists_manuscriptRows_lower_of_ordinary_seed_means epsilon delta betaMax heps hdelta hMax
  refine ⟨beta, hb, hb8, hbMax, hbEta, Dneg, Dpos, hDneg, hDpos, ?_⟩
  filter_upwards [hseed, eventually_manuscriptWSeedOrdinaryPairs_upper epsilon heps] with N hseedN hpairs
  intro he E
  have hpairSum : (∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        manuscriptWSeedPositiveNonbase N t q) ≤
      ∑ t ∈ manuscriptRows N E, ∑ q ∈ manuscriptWSeedPrimes N t,
        ((1 + epsilon) * manuscriptWSeedPairTheta N t q + manuscriptWSeedPairRemainder N t q +
          manuscriptWSeedCornerAndSwitched N t q) := by
    apply Finset.sum_le_sum
    intro t ht
    apply Finset.sum_le_sum
    intro q hq
    have h0 := manuscriptWSeed_pair_terms_split N t q 0
    have h1 := manuscriptWSeed_pair_terms_split N t q 1
    have hall := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2)))
      (fun i _ => hpairs he E t ht q hq i)
    have hsubset : manuscriptWSeedOrdinaryPairs N t q 1 = manuscriptWSeedPairPrimes N t q 1 := by
      unfold manuscriptWSeedOrdinaryPairs
      exact Finset.filter_true_of_mem (fun _ _ => Or.inl rfl)
    have hn : manuscriptWSeedPairPrimes N t q 1 \ manuscriptWSeedOrdinaryPairs N t q 1 = ∅ := by
      rw [hsubset, Finset.sdiff_self]
    simp only [hn, Finset.sum_empty, add_zero] at h1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hall
    simp only [manuscriptWSeedPositiveNonbase, manuscriptWSeedPairTheta, manuscriptWSeedPairRemainder,
      manuscriptWSeedCornerAndSwitched]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at h0 h1 hall ⊢
    linarith only [h0, h1, hall]
  have hh := hseedN he E
  dsimp only at hh ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hh hpairSum ⊢
  linarith only [hh, hpairSum]

end

end ImbalancedChen.P5U6CausalLevelGeometry
