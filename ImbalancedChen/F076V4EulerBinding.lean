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
    · exact ⟨hq,hq2,dvd_mul_left q n⟩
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
    have hq' : (1:ℝ)<q := by exact_mod_cast hq2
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
#print axioms base_mass
end
end ImbalancedChen.F076V4EulerBinding
