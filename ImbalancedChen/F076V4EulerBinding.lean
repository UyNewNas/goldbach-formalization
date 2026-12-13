import ImbalancedChen.SingularSeries
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! F076.2: actual manuscript singular series on adjoining one
fresh odd prime to the marked product. This is not the uniform
small-prime sieve-product normalization. Collisions are excluded
only under the explicit freshness premise and remain separately paid. -/
namespace ImbalancedChen.F076V4EulerBinding
open scoped BigOperators
noncomputable section

theorem odd_divisors_append {n q : ℕ} (hn : n ≠ 0)
    (hq : Nat.Prime q) (hq2 : 2 < q) :
    oddPrimeDivisors (n*q) = insert q (oddPrimeDivisors n) := by
  classical
  ext p
  rw [mem_oddPrimeDivisors (Nat.mul_ne_zero hn hq.ne_zero),
    Finset.mem_insert,mem_oddPrimeDivisors hn]
  constructor
  · rintro ⟨hp,hp2,hd⟩
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact Or.inr ⟨hp,hp2,hd⟩
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  · rintro (rfl | ⟨hp,hp2,hd⟩)
    · exact ⟨hq,hq2,dvd_mul_left p n⟩
    · exact ⟨hp,hp2,dvd_mul_of_dvd_left hd q⟩

theorem series_append {n q : ℕ} (hn : n ≠ 0)
    (hq : Nat.Prime q) (hq2 : 2 < q) (hfresh : ¬ q ∣ n) :
    singularSeries (n*q) =
      singularSeries n * (((q:ℝ)-1)/((q:ℝ)-2)) := by
  classical
  have hm : q ∉ oddPrimeDivisors n := by
    intro h
    exact hfresh ((mem_oddPrimeDivisors hn).mp h).2.2
  unfold singularSeries
  rw [odd_divisors_append hn hq hq2,Finset.prod_insert hm]
  ring

/-- Exact fresh-prime marked mass multiplier, on the original
C(BN)/phi(B), with no asymptotic replacement. -/
theorem marked_append {B N q : ℕ} (hB : B ≠ 0) (hN : N ≠ 0)
    (hq : Nat.Prime q) (hq2 : 2 < q) (hfresh : ¬ q ∣ B*N)
    (hcop : Nat.Coprime B q) :
    singularSeries ((B*q)*N) / (Nat.totient (B*q):ℝ) =
      (singularSeries (B*N) / (Nat.totient B:ℝ)) / ((q:ℝ)-2) := by
  have hqR : (2:ℝ) < (q:ℝ) := by exact_mod_cast hq2
  have hphi : (Nat.totient B:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hB)).ne'
  have he : (B*q)*N=(B*N)*q := by ring
  rw [he,series_append (Nat.mul_ne_zero hB hN) hq hq2 hfresh,
    Nat.totient_mul hcop,Nat.totient_prime hq,Nat.cast_mul,
    Nat.cast_sub (show 1≤q by omega),Nat.cast_one]
  field_simp [hphi,show (q:ℝ)-1 ≠ 0 by linarith,
    show (q:ℝ)-2 ≠ 0 by linarith]


theorem series_append_collision {n q : ℕ} (hn : n ≠ 0)
    (hq : Nat.Prime q) (hq2 : 2 < q) (hqdiv : q ∣ n) :
    singularSeries (n*q) = singularSeries n := by
  classical
  have hm : q ∈ oddPrimeDivisors n :=
    (mem_oddPrimeDivisors hn).2 ⟨hq,hq2,hqdiv⟩
  unfold singularSeries
  rw [odd_divisors_append hn hq hq2]
  simp [hm]

/-- If q is already in the old modulus, the finite singular-series
correction is already present; only the new totient factor remains. -/
theorem marked_append_collision {B N q : ℕ} (hB : B ≠ 0) (hN : N ≠ 0)
    (hq : Nat.Prime q) (hq2 : 2 < q) (hqdiv : q ∣ B*N)
    (hcop : Nat.Coprime B q) :
    singularSeries ((B*q)*N) / (Nat.totient (B*q):ℝ) =
      (singularSeries (B*N) / (Nat.totient B:ℝ)) / ((q:ℝ)-1) := by
  have he : (B*q)*N=(B*N)*q := by ring
  have hphi : (Nat.totient B:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hB)).ne'
  have hq1 : (q:ℝ)-1 ≠ 0 := by
    have hq' : (1:ℝ)<(q:ℝ) := by exact_mod_cast (show 1<q by omega)
    linarith
  rw [he,series_append_collision (Nat.mul_ne_zero hB hN) hq hq2 hqdiv,
    Nat.totient_mul hcop,Nat.totient_prime hq,Nat.cast_mul,
    Nat.cast_sub (show 1≤q by omega),Nat.cast_one]
  field_simp [hphi,hq1]

/-- One exact case split covers both a genuinely fresh prime and a
prime already dividing the old modulus. The two Euler prices differ. -/
theorem marked_append_cases {B N q : ℕ} (hB : B ≠ 0) (hN : N ≠ 0)
    (hq : Nat.Prime q) (hq2 : 2 < q) (hcop : Nat.Coprime B q) :
    singularSeries ((B*q)*N) / (Nat.totient (B*q):ℝ) =
      if q ∣ B*N then
        (singularSeries (B*N) / (Nat.totient B:ℝ)) / ((q:ℝ)-1)
      else
        (singularSeries (B*N) / (Nat.totient B:ℝ)) / ((q:ℝ)-2) := by
  by_cases hqdiv : q ∣ B*N
  · rw [if_pos hqdiv]
    exact marked_append_collision hB hN hq hq2 hqdiv hcop
  · rw [if_neg hqdiv]
    exact marked_append hB hN hq hq2 hqdiv hcop

theorem base_mass (N : ℕ) :
    singularSeries (1*N)/(Nat.totient 1:ℝ)=singularSeries N := by simp

#print axioms odd_divisors_append
#print axioms series_append
#print axioms marked_append
#print axioms series_append_collision
#print axioms marked_append_collision
#print axioms marked_append_cases

/-- The exact per-prime correction relative to the manuscript's
C(N)/phi normalization: fresh primes cost 1/(p-2), primes already
dividing N cost 1/(p-1). -/
def markedPrimeFactor (N p : ℕ) : ℝ :=
  if p ∣ N then 1/((p:ℝ)-1) else 1/((p:ℝ)-2)

def primeProduct (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

theorem primeProduct_ne_zero (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) : primeProduct S ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [primeProduct]
  | @insert q S hqnot ih =>
    have htail : ∀ p ∈ S, Nat.Prime p := by
      intro p hp
      exact hprime p (Finset.mem_insert_of_mem hp)
    rw [primeProduct, Finset.prod_insert hqnot]
    exact mul_ne_zero (hprime q (by simp)).ne_zero (ih htail)

theorem primeProduct_coprime (S : Finset ℕ) (q : ℕ)
    (hq : Nat.Prime q) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hqnot : q ∉ S) : Nat.Coprime (primeProduct S) q := by
  classical
  unfold primeProduct
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply (Nat.coprime_primes (hprime p hp) hq).mpr
  intro heq
  exact hqnot (heq ▸ hp)

/-- Exact finite iteration of the original singular-series/totient
identity over a distinct prime set. This retains the collision
correction for primes already dividing N. -/
theorem marked_product_formula (S : Finset ℕ) (N : ℕ) (hN : N ≠ 0)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hodd : ∀ p ∈ S, 2 < p) :
    singularSeries (primeProduct S * N) /
        (Nat.totient (primeProduct S):ℝ) =
      singularSeries N * ∏ p ∈ S, markedPrimeFactor N p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp [primeProduct, markedPrimeFactor]
  | @insert q S hqnot ih =>
      have hq : Nat.Prime q := hprime q (by simp)
      have hq2 : 2 < q := hodd q (by simp)
      have hprimeTail : ∀ p ∈ S, Nat.Prime p := by
        intro p hp
        exact hprime p (Finset.mem_insert_of_mem hp)
      have hoddTail : ∀ p ∈ S, 2 < p := by
        intro p hp
        exact hodd p (Finset.mem_insert_of_mem hp)
      have hB : primeProduct S ≠ 0 := primeProduct_ne_zero S hprimeTail
      have hcop : Nat.Coprime (primeProduct S) q :=
        primeProduct_coprime S q hq hprimeTail hqnot
      have hqnotB : ¬ q ∣ primeProduct S :=
        hq.coprime_iff_not_dvd.mp hcop.symm
      have hqdiv : q ∣ primeProduct S * N ↔ q ∣ N := by
        rw [hq.dvd_mul]
        simp [hqnotB]
      have hstep := marked_append_cases hB hN hq hq2 hcop
      have hstep' :
          singularSeries ((primeProduct S * q)*N) /
              (Nat.totient (primeProduct S * q):ℝ) =
            (singularSeries (primeProduct S * N) /
              (Nat.totient (primeProduct S):ℝ)) * markedPrimeFactor N q := by
        rw [marked_append_cases hB hN hq hq2 hcop]
        by_cases hdiv : q ∣ N
        · simp [markedPrimeFactor, hdiv, hqdiv]
          ring
        · simp [markedPrimeFactor, hdiv, hqdiv]
          ring
      simp only [primeProduct, Finset.prod_insert hqnot, markedPrimeFactor]
      have hstep'' :
          singularSeries ((q * (∏ p ∈ S, p))*N) /
              (Nat.totient (q * (∏ p ∈ S, p)):ℝ) =
            (singularSeries (primeProduct S * N) /
              (Nat.totient (primeProduct S):ℝ)) * markedPrimeFactor N q := by
        simpa [primeProduct, mul_comm] using hstep'
      rw [hstep'']
      have ih' :
          singularSeries ((∏ p ∈ S, p)*N) /
              (Nat.totient (∏ p ∈ S, p):ℝ) =
            singularSeries N * ∏ p ∈ S, markedPrimeFactor N p := by
        simpa only [primeProduct] using ih hprimeTail hoddTail
      rw [ih']
      ring_nf [markedPrimeFactor]


#print axioms base_mass

/-- Separate the fresh-prime reciprocal from the exact collision loss. -/
def freshPrimeFactor (p : ℕ) : ℝ := 1/((p:ℝ)-2)
def collisionPrimeFactor (N p : ℕ) : ℝ :=
  if p ∣ N then ((p:ℝ)-2)/((p:ℝ)-1) else 1

theorem markedPrimeFactor_factorization {N p : ℕ} (hp : 2<p) :
    markedPrimeFactor N p = freshPrimeFactor p * collisionPrimeFactor N p := by
  by_cases hdiv : p ∣ N
  · have hp2 : (p:ℝ)-2 ≠ 0 := by
      have hpr : (2:ℝ)<(p:ℝ) := by exact_mod_cast hp
      linarith
    have hp1 : (p:ℝ)-1 ≠ 0 := by
      have hpr : (2:ℝ)<(p:ℝ) := by exact_mod_cast hp
      linarith
    simp [markedPrimeFactor,freshPrimeFactor,collisionPrimeFactor,hdiv]
    field_simp [hp1,hp2]
    <;> ring
  · simp [markedPrimeFactor,freshPrimeFactor,collisionPrimeFactor,hdiv]

theorem marked_product_factorization (S : Finset ℕ) (N : ℕ)
    (hodd : ∀ p ∈ S, 2<p) :
    (∏ p ∈ S, markedPrimeFactor N p) =
      (∏ p ∈ S, freshPrimeFactor p) *
        (∏ p ∈ S, collisionPrimeFactor N p) := by
  calc
    _ = ∏ p ∈ S, freshPrimeFactor p * collisionPrimeFactor N p := by
      apply Finset.prod_congr rfl
      intro p hp
      exact markedPrimeFactor_factorization (hodd p hp)
    _ = _ := Finset.prod_mul_distrib

#print axioms marked_product_formula
#print axioms marked_product_factorization
end
end ImbalancedChen.F076V4EulerBinding
