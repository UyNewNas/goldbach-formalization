import ImbalancedChen.P2EnhancedSingletonBoundaryCount
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Int.CardIntervalMod

/-!
Local counts on the literal quotient in the F084 positive Rosser boundary
terms. One residue removes a prime divisor of the receiver. A second
residue removes a prime divisor of the quotient only on the original
small-prime mask.
-/

namespace ImbalancedChen.P2EnhancedSingletonSignedAP

noncomputable section

open Finset
open scoped Classical

/-- A residue is forbidden by the prime receiver or by the inherited
quotient mask. -/
def singletonForbidden (N M : ℕ) (P : Finset ℕ) (p : ℕ) (x : ZMod p) : Prop :=
  (M : ZMod p) * x = (N : ZMod p) ∨ (p ∈ P ∧ x = 0)

/-- Number of forbidden residue classes at an active prime. -/
def singletonRootCount (P : Finset ℕ) (p : ℕ) : ℕ := if p ∈ P then 2 else 1

private theorem local_root_count (N M : ℕ) (P : Finset ℕ) (p : ℕ)
    (hp : p.Prime) (hM : ¬p ∣ M) (hN : p ∈ P → ¬p ∣ N) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    Fintype.card {x : ZMod p // singletonForbidden N M P p x} = singletonRootCount P p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let a : ZMod p := ((M : ZMod p)⁻¹) * (N : ZMod p)
  have hm : (M : ZMod p) ≠ 0 := fun h => hM ((ZMod.natCast_eq_zero_iff M p).mp h)
  have haroot (x : ZMod p) : (M : ZMod p) * x = (N : ZMod p) ↔ x = a := by
    constructor
    · intro hx
      calc
        x = (M : ZMod p)⁻¹ * ((M : ZMod p) * x) := by rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]
        _ = a := by rw [hx]
    · rintro rfl
      change (M : ZMod p) * ((M : ZMod p)⁻¹ * N) = N
      rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  by_cases h : p ∈ P
  · have ha : a ≠ 0 := by
      intro ha0
      have hn := (haroot a).mpr rfl
      rw [ha0, mul_zero] at hn
      exact hN h ((ZMod.natCast_eq_zero_iff N p).mp hn.symm)
    have hset (x : ZMod p) : x ∈ ({a, 0} : Finset (ZMod p)) ↔ singletonForbidden N M P p x := by
      simp only [mem_insert, mem_singleton, singletonForbidden, haroot, h, true_and]
    calc
      _ = ({a, 0} : Finset (ZMod p)).card :=
        Fintype.card_of_subtype _ hset
      _ = singletonRootCount P p := by simp [ha, singletonRootCount, h]
  · have hset (x : ZMod p) : x ∈ ({a} : Finset (ZMod p)) ↔ singletonForbidden N M P p x := by
      simp only [mem_singleton, singletonForbidden, haroot, h, false_and, or_false]
    calc
      _ = ({a} : Finset (ZMod p)).card :=
        Fintype.card_of_subtype _ hset
      _ = singletonRootCount P p := by simp [singletonRootCount, h]

/-- The exact residue carrier modulo a squarefree divisor of the joint
sieve product. -/
def singletonBadResidues (N M : ℕ) (P : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (range d).filter fun a => ∀ p ∈ d.primeFactors, singletonForbidden N M P p (a : ZMod p)

private theorem root_card_as_type (N M : ℕ) (P : Finset ℕ) (d : ℕ) (hd : d ≠ 0) :
    let _ : NeZero d := ⟨hd⟩
    (singletonBadResidues N M P d).card =
      Fintype.card {x : ZMod d // ∀ p ∈ d.primeFactors, singletonForbidden N M P p (x.val : ZMod p)} := by
  let _ : NeZero d := ⟨hd⟩
  let S := (univ : Finset (ZMod d)).filter fun x =>
    ∀ p ∈ d.primeFactors, singletonForbidden N M P p (x.val : ZMod p)
  have hS : Fintype.card {x : ZMod d // ∀ p ∈ d.primeFactors,
      singletonForbidden N M P p (x.val : ZMod p)} = S.card := by
    exact Fintype.card_of_subtype S
      (fun x => by simp only [S, mem_filter, mem_univ, true_and])
  dsimp only
  rw [hS]
  refine card_bij' (fun a _ => (a : ZMod d)) (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha, h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp ha)]
      exact h⟩
  · intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt x), (mem_filter.mp hx).2⟩
  · intro a ha
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1)]
  · intro x _
    exact ZMod.natCast_zmod_val x

/-- CRT gives the exact number of forbidden classes on every squarefree
divisor, including the unit divisor. No proposition on distribution in a
residue class is supplied as an input. -/
theorem singletonBadResidues_card (N M : ℕ) (P : Finset ℕ) {d : ℕ} (hd : Squarefree d)
    (hM : ∀ p ∈ d.primeFactors, ¬p ∣ M)
    (hN : ∀ p ∈ d.primeFactors, p ∈ P → ¬p ∣ N) :
    (singletonBadResidues N M P d).card = ∏ p ∈ d.primeFactors, singletonRootCount P p := by
  let _ : NeZero d := ⟨hd.ne_zero⟩
  let a : d.primeFactors → ℕ := fun p => p.val
  let _ (p : d.primeFactors) : NeZero (a p) := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  have hprod : (∏ p, a p) = d := by
    calc
      _ = d.primeFactors.prod id := prod_coe_sort d.primeFactors id
      _ = _ := Nat.prod_primeFactors_of_squarefree hd
  have hpair : Pairwise (fun p q => (a p).Coprime (a q)) := by
    intro p q hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
      (Nat.prime_of_mem_primeFactors q.property)).mpr (fun h => hpq (Subtype.ext h))
  let crt := (ZMod.ringEquivCongr hprod.symm).trans (ZMod.prodEquivPi a hpair)
  have hcrt (x : ZMod d) (p : d.primeFactors) : crt x p = (x.val : ZMod (a p)) := by
    calc
      crt x p = crt (x.val : ZMod d) p := by rw [ZMod.natCast_zmod_val]
      _ = (x.val : ZMod (a p)) := by rw [map_natCast]; rfl
  let bad : (p : d.primeFactors) → ZMod (a p) → Prop :=
    fun p => singletonForbidden N M P (a p)
  have hequiv := crt.toEquiv.subtypeEquiv
    (p := fun x => ∀ p ∈ d.primeFactors, singletonForbidden N M P p (x.val : ZMod p))
    (q := fun f => ∀ p, bad p (f p)) (fun x => by
      change (∀ p ∈ d.primeFactors, singletonForbidden N M P p (x.val : ZMod p)) ↔
        ∀ p, bad p (crt x p)
      simp only [hcrt, bad, a]
      exact ⟨fun h p => h p p.property, fun h p hp => h ⟨p, hp⟩⟩)
  have hc := Fintype.card_congr (hequiv.trans Equiv.subtypePiEquivPi)
  rw [root_card_as_type N M P d hd.ne_zero, hc, Fintype.card_pi]
  rw [← prod_coe_sort d.primeFactors (singletonRootCount P)]
  exact prod_congr rfl (fun p _ =>
    local_root_count N M P (a p) (Nat.prime_of_mem_primeFactors p.property)
      (hM p p.property) (hN p p.property))

/-- On the actual quotient interval this predicate is precisely the
original pair of divisibility tests. The interval bound is what allows
the natural subtraction to be read in the residue field. -/
theorem singletonForbidden_natCast_iff (N M k p : ℕ) (P : Finset ℕ) (hk : M * k ≤ N) :
    singletonForbidden N M P p (k : ZMod p) ↔
      p ∣ N - M * k ∨ (p ∈ P ∧ p ∣ k) := by
  unfold singletonForbidden
  rw [← ZMod.natCast_eq_zero_iff (N - M * k) p, ← ZMod.natCast_eq_zero_iff k p,
    Nat.cast_sub hk, Nat.cast_mul, sub_eq_zero]
  exact or_congr eq_comm Iff.rfl

/-- Count of quotient integers in the literal half-open interval that
land in the forbidden classes of every prime in a divisor. -/
def singletonJointDivisorCount (N M : ℕ) (P : Finset ℕ) (X d : ℕ) : ℕ :=
  ((range X).filter (fun k => ∀ p ∈ d.primeFactors, singletonForbidden N M P p (k : ZMod p))).card

private theorem singleton_class_count_error (X d a : ℕ) (hd : 0 < d) (ha : a < d) :
    |(((range X).filter (fun k => k ≡ a [MOD d])).card : ℝ) - (X : ℝ) / d| ≤ 1 := by
  let x := ((X : ℚ) - (a : ℚ)) / (d : ℚ)
  have hc := Nat.count_modEq_card_eq_ceil X hd a
  rw [Nat.count_eq_card_filter_range, Nat.mod_eq_of_lt ha] at hc
  have hceil : (((range X).filter (fun k => k ≡ a [MOD d])).card : ℤ) = Int.ceil x := hc
  have hcQ : (((range X).filter (fun k => k ≡ a [MOD d])).card : ℚ) = (Int.ceil x : ℚ) := by
    exact_mod_cast hceil
  have hx : (X : ℚ) / d = x + (a : ℚ) / d := by dsimp [x]; rw [sub_div]; ring
  have h0 : (0 : ℚ) ≤ (a : ℚ) / d := by positivity
  have h1 : (a : ℚ) / d ≤ 1 := (div_le_one (by exact_mod_cast hd)).mpr (by exact_mod_cast ha.le)
  have h : |(((range X).filter (fun k => k ≡ a [MOD d])).card : ℚ) - (X : ℚ) / d| ≤ 1 := by
    rw [hcQ, hx, abs_le]
    constructor
    · linarith only [Int.le_ceil x, h1]
    · linarith only [(Int.ceil_lt_add_one x).le, h0]
  have hcast := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hcast
  exact hcast

/-- Every admissible divisor has an explicit remainder at most its
number of forbidden classes. Each class uses the exact integer interval,
so the remainder does not require any estimate for primes in APs. -/
theorem singletonJointDivisorCount_error (N M : ℕ) (P : Finset ℕ) (X : ℕ) {d : ℕ}
    (hd : Squarefree d) (hM : ∀ p ∈ d.primeFactors, ¬p ∣ M)
    (hN : ∀ p ∈ d.primeFactors, p ∈ P → ¬p ∣ N) :
    |(singletonJointDivisorCount N M P X d : ℝ) -
        ((∏ p ∈ d.primeFactors, singletonRootCount P p : ℕ) : ℝ) * (X : ℝ) / d| ≤
      ((∏ p ∈ d.primeFactors, singletonRootCount P p : ℕ) : ℝ) := by
  let T := (range X).filter (fun k => ∀ p ∈ d.primeFactors, singletonForbidden N M P p (k : ZMod p))
  let B := singletonBadResidues N M P d
  have hd0 := Nat.pos_of_ne_zero hd.ne_zero
  have hcast (k p : ℕ) (hp : p ∈ d.primeFactors) :
      ((k % d : ℕ) : ZMod p) = (k : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
      (Nat.mod_mod_of_dvd _ (Nat.dvd_of_mem_primeFactors hp))
  have hmaps (k : ℕ) (hk : k ∈ T) : k % d ∈ B := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ hd0), fun p hp => ?_⟩
    rw [hcast k p hp]
    exact (mem_filter.mp hk).2 p hp
  have hfib (a : ℕ) (ha : a ∈ B) :
      T.filter (fun k => k % d = a) = (range X).filter (fun k => k ≡ a [MOD d]) := by
    ext k
    have ha' : a < d := mem_range.mp (mem_filter.mp ha).1
    simp only [T, mem_filter, Nat.ModEq, Nat.mod_eq_of_lt ha']
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, fun p hp => by
        rw [← hcast k p hp, h.2]
        exact (mem_filter.mp ha).2 p hp⟩, h.2⟩⟩
  have hcount : (singletonJointDivisorCount N M P X d : ℝ) =
      ∑ a ∈ B, (((range X).filter (fun k => k ≡ a [MOD d])).card : ℝ) := by
    change (T.card : ℝ) = _
    exact_mod_cast (show T.card = ∑ a ∈ B, ((range X).filter (fun k => k ≡ a [MOD d])).card from
      (card_eq_sum_card_fiberwise hmaps).trans (sum_congr rfl (fun a ha => by rw [hfib a ha])))
  have hB : B.card = ∏ p ∈ d.primeFactors, singletonRootCount P p :=
    singletonBadResidues_card N M P hd hM hN
  rw [← hB, hcount]
  have hmain : (B.card : ℝ) * (X : ℝ) / d = ∑ _a ∈ B, (X : ℝ) / d := by
    rw [sum_const, nsmul_eq_mul, mul_div_assoc]
  rw [hmain, ← sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ B, |(((range X).filter (fun k => k ≡ a [MOD d])).card : ℝ) - (X : ℝ) / d| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ B, (1 : ℝ) :=
      sum_le_sum (fun a ha => singleton_class_count_error X d a hd0 (mem_range.mp (mem_filter.mp ha).1))
    _ = (B.card : ℝ) := by simp

end
end ImbalancedChen.P2EnhancedSingletonSignedAP
