import Mathlib

/-!
# Canonical smooth/rough factors of the actual medium moduli

The frozen manuscript uses primes at most `z` on the smooth side and
primes strictly greater than `z` on the rough side. Each filtered product
retains the full prime power from the original integer. Thus no
squarefreeness hypothesis enters either reconstruction or uniqueness.

These arithmetic facts supply the actual factors of `q2` and `q3` before
the smooth truncation and fixed block restrictions are imposed.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical
open scoped BigOperators

/-- Positive integers whose prime divisors are at most `z`. -/
def IsSmooth (z : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ z

/-- Positive integers whose prime divisors are strictly greater than `z`. -/
def IsRough (z : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → z < (p : ℝ)

/-- All powers of the primes at most `z` in the original integer. -/
def smoothPart (z : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z), p ^ n.factorization p

/-- The complementary full prime powers of the original integer. -/
def roughPart (z : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ z), p ^ n.factorization p

theorem smoothPart_pos (z : ℝ) (n : ℕ) : 0 < smoothPart z n := by
  apply Nat.pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

theorem roughPart_pos (z : ℝ) (n : ℕ) : 0 < roughPart z n := by
  apply Nat.pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

theorem smoothPart_mul_roughPart (z : ℝ) {n : ℕ} (hn : 0 < n) :
    smoothPart z n * roughPart z n = n := by
  rw [smoothPart, roughPart, Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hn)).symm

theorem prime_dvd_smoothPart_le {z : ℝ} {n p : ℕ} (hp : p.Prime)
    (hps : p ∣ smoothPart z n) : (p : ℝ) ≤ z := by
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hps
  obtain ⟨hqn, hqz⟩ := Finset.mem_filter.mp hq
  have heq : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hqn)).mp
      (hp.dvd_of_dvd_pow hpq)
  simpa only [heq] using hqz

theorem prime_dvd_roughPart_gt {z : ℝ} {n p : ℕ} (hp : p.Prime)
    (hpu : p ∣ roughPart z n) : z < (p : ℝ) := by
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpu
  obtain ⟨hqn, hqz⟩ := Finset.mem_filter.mp hq
  have heq : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hqn)).mp
      (hp.dvd_of_dvd_pow hpq)
  simpa only [heq] using lt_of_not_ge hqz

theorem smoothPart_isSmooth (z : ℝ) (n : ℕ) : IsSmooth z (smoothPart z n) :=
  ⟨smoothPart_pos z n, fun _ hp hd => prime_dvd_smoothPart_le hp hd⟩

theorem roughPart_isRough (z : ℝ) (n : ℕ) : IsRough z (roughPart z n) :=
  ⟨roughPart_pos z n, fun _ hp hd => prime_dvd_roughPart_gt hp hd⟩

theorem isSmooth_coprime_isRough {z : ℝ} {s u : ℕ}
    (hs : IsSmooth z s) (hu : IsRough z u) : s.Coprime u := by
  by_contra h
  obtain ⟨p, hp, hps, hpu⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (not_lt_of_ge (hs.2 p hp hps)) (hu.2 p hp hpu)

/-- Cutoff separation gives uniqueness even with repeated prime powers. -/
theorem smooth_rough_unique {z : ℝ} {s u t v : ℕ}
    (hs : IsSmooth z s) (hu : IsRough z u)
    (ht : IsSmooth z t) (hv : IsRough z v)
    (hprod : s * u = t * v) : s = t ∧ u = v := by
  have hsv : s.Coprime v := isSmooth_coprime_isRough hs hv
  have htu : t.Coprime u := isSmooth_coprime_isRough ht hu
  have hfirst : s = t := by
    apply Nat.dvd_antisymm
    · apply hsv.dvd_of_dvd_mul_right
      rw [← hprod]
      exact dvd_mul_right _ _
    · apply htu.dvd_of_dvd_mul_right
      rw [hprod]
      exact dvd_mul_right _ _
  refine ⟨hfirst, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hs.1
  simpa only [hfirst] using hprod

/-- Every occupied smooth/rough pair is the canonical pair of its product. -/
theorem canonical_split_eq {z : ℝ} {n s u : ℕ}
    (hs : IsSmooth z s) (hu : IsRough z u) (hprod : s * u = n) :
    (smoothPart z n, roughPart z n) = (s, u) := by
  have hn : 0 < n := by
    rw [← hprod]
    exact mul_pos hs.1 hu.1
  have h := smooth_rough_unique (smoothPart_isSmooth z n) (roughPart_isRough z n)
    hs hu ((smoothPart_mul_roughPart z hn).trans hprod.symm)
  exact Prod.ext h.1 h.2

theorem smoothPart_dvd (z : ℝ) {n : ℕ} (hn : 0 < n) : smoothPart z n ∣ n :=
  ⟨roughPart z n, (smoothPart_mul_roughPart z hn).symm⟩

theorem roughPart_dvd (z : ℝ) {n : ℕ} (hn : 0 < n) : roughPart z n ∣ n := by
  refine ⟨smoothPart z n, ?_⟩
  rw [Nat.mul_comm]
  exact (smoothPart_mul_roughPart z hn).symm

theorem smoothPart_le (z : ℝ) {n : ℕ} (hn : 0 < n) : smoothPart z n ≤ n :=
  Nat.le_of_dvd hn (smoothPart_dvd z hn)

theorem roughPart_le (z : ℝ) {n : ℕ} (hn : 0 < n) : roughPart z n ≤ n :=
  Nat.le_of_dvd hn (roughPart_dvd z hn)

/-- Existence and uniqueness use the actual prime powers of each positive input. -/
theorem existsUnique_smooth_rough_split (z : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃! p : ℕ × ℕ, p.1 * p.2 = n ∧ IsSmooth z p.1 ∧ IsRough z p.2 := by
  refine ⟨(smoothPart z n, roughPart z n),
    ⟨smoothPart_mul_roughPart z hn, smoothPart_isSmooth z n, roughPart_isRough z n⟩, ?_⟩
  intro p hp
  exact (canonical_split_eq hp.2.1 hp.2.2 hp.1).symm

end

end ImbalancedChen.Part3.M001
