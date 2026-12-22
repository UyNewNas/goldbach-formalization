import ImbalancedChen.S1ActualStartsWarm30
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Complex.Basic

/-!
Exact finite signed coefficient transfer for the actual F043 primitive
receiver. This file does not assume or prove a distribution estimate.
The literal medium per-atom formula is the existing five-axis signed
kernel, with its unmodified modulus product and mean.
-/

namespace ImbalancedChen.S1F043

open S1WarmStarts
open scoped Classical BigOperators

noncomputable section

abbrev PhysicalRow := ℕ × ℕ

def kernel (N : ℕ) (p : PhysicalRow) : ℂ :=
    (if Nat.ModEq p.2 p.1 N then (1 : ℂ) else 0) -
      (if Nat.Coprime p.1 p.2 then (1 : ℂ) else 0) / (Nat.totient p.2 : ℂ)

/-- This is the Int congruence and primitive mean used literally by
Part3.MediumAtom.discrepancy (at residue (N : ℤ)). -/
theorem kernel_mul_eq_medium (N n m q : ℕ) :
    kernel N (n * m, q) =
      ((if (((n * m : ℕ) : ℤ) % (q : ℤ) = (N : ℤ) % (q : ℤ))
          then (1 : ℂ) else 0) -
        (if Nat.Coprime (n * m) q then (1 : ℂ) else 0) / (Nat.totient q : ℂ)) := by
  have hmod :
      (((n * m : ℕ) : ℤ) % (q : ℤ) = (N : ℤ) % (q : ℤ)) ↔
        Nat.ModEq q (n * m) N :=
    Int.natCast_modEq_iff
  simp only [kernel, hmod]

def fibre {ι : Type*} (S : Finset ι) (key : ι → PhysicalRow) (w : ι → ℂ)
    (p : PhysicalRow) : ℂ :=
  ∑ i ∈ S.filter (fun i => key i = p), w i

/-- Exact pushforward with no loss of signed word multiplicities.
The geometry must prove only a pointwise row-coefficient identity; it
cannot posit equality of already summed PP errors. -/
theorem sum_fibre_mul_kernel {ι : Type*}
    (S : Finset ι) (R : Finset PhysicalRow) (key : ι → PhysicalRow)
    (w : ι → ℂ) (N : ℕ) (hR : ∀ i ∈ S, key i ∈ R) :
    (∑ p ∈ R, fibre S key w p * kernel N p) =
      ∑ i ∈ S, w i * kernel N (key i) := by
  classical
  calc
    _ = ∑ p ∈ R, ∑ i ∈ S.filter (fun i => key i = p), w i * kernel N (key i) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [fibre, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to hR _

abbrev TensorRow := (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)

def tensorKey (x : TensorRow) : PhysicalRow :=
  (x.2.1 * x.2.2, x.1.1 * x.1.2.1 * x.1.2.2)

def tensorRowWeight (α β γ₁ γ₂ γ₃ : ℕ → ℂ) (x : TensorRow) : ℂ :=
  γ₁ x.1.1 * γ₂ x.1.2.1 * γ₃ x.1.2.2 * (α x.2.1 * β x.2.2)

/-- The exact Part3.MediumAtom.signedError formula, with the historical
alphaCarrier, betaCarrier and three factorCarrier sets substituted.
Works for either coefficient sign and all repeated factor tuples. -/
theorem signed_tensor_sum_eq_fibre
    (N : ℕ) (A B D E G : Finset ℕ) (α β γ₁ γ₂ γ₃ : ℕ → ℂ)
    (R : Finset PhysicalRow)
    (hR : ∀ x ∈ (D.product (E.product G)).product (A.product B), tensorKey x ∈ R) :
    (∑ q₁ ∈ D, ∑ q₂ ∈ E, ∑ q₃ ∈ G,
      γ₁ q₁ * γ₂ q₂ * γ₃ q₃ *
      (∑ n ∈ A, ∑ m ∈ B, α n * β m * kernel N (n * m, q₁ * q₂ * q₃))) =
      ∑ p ∈ R, fibre ((D.product (E.product G)).product (A.product B))
        tensorKey (tensorRowWeight α β γ₁ γ₂ γ₃) p * kernel N p := by
  rw [sum_fibre_mul_kernel _ _ _ _ _ hR]
  let f : TensorRow → ℂ := fun x => tensorRowWeight α β γ₁ γ₂ γ₃ x * kernel N (tensorKey x)
  symm
  calc
    (∑ x ∈ (D.product (E.product G)).product (A.product B), f x) =
        ∑ u ∈ D.product (E.product G), ∑ v ∈ A.product B, f (u, v) :=
      Finset.sum_product (D.product (E.product G)) (A.product B) f
    _ = ∑ u ∈ D.product (E.product G), ∑ n ∈ A, ∑ m ∈ B, f (u, (n, m)) := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_product A B (fun v => f (u, v))
    _ = ∑ q₁ ∈ D, ∑ u ∈ E.product G, ∑ n ∈ A, ∑ m ∈ B, f ((q₁, u), (n, m)) :=
      Finset.sum_product D (E.product G)
        (fun u => ∑ n ∈ A, ∑ m ∈ B, f (u, (n, m)))
    _ = ∑ q₁ ∈ D, ∑ q₂ ∈ E, ∑ q₃ ∈ G, ∑ n ∈ A, ∑ m ∈ B,
          f ((q₁, (q₂, q₃)), (n, m)) := by
      apply Finset.sum_congr rfl
      intro q₁ _
      exact Finset.sum_product E G
        (fun u => ∑ n ∈ A, ∑ m ∈ B, f ((q₁, u), (n, m)))
    _ = _ := by
      simp only [Finset.mul_sum, f, tensorRowWeight, tensorKey, mul_assoc]

/-- The actual receiver-side row coefficient (sharp singleton, no mark,
active original rho) vanishes off the literal prime/modulus product. -/
def originalRowWeight (W : PhysicalWeight) (N : ℕ) (p : PhysicalRow) : ℂ :=
  if p ∈ (chenPrimePrefix N).product W.active then (W.rho p.2 : ℂ) else 0

theorem physicalPP_eq_rows (W : PhysicalWeight) (N : ℕ) (R : Finset PhysicalRow)
    (hR : (chenPrimePrefix N).product W.active ⊆ R) :
    (W.pp N : ℂ) = ∑ p ∈ R, originalRowWeight W N p * kernel N p := by
  classical
  have hzero : ∀ p ∈ R, p ∉ (chenPrimePrefix N).product W.active →
      originalRowWeight W N p * kernel N p = 0 := by
    intro p _ hp
    rw [originalRowWeight, if_neg hp, zero_mul]
  rw [← Finset.sum_subset hR hzero]
  calc
    _ = ∑ q ∈ W.active, ∑ n ∈ chenPrimePrefix N, (W.rho q : ℂ) * kernel N (n, q) := by
      unfold PhysicalWeight.pp
      change Complex.ofRealHom (∑ q ∈ W.active, _) = _
      simp only [map_sum, map_mul, finitePrimitiveDiscrepancy_eq_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro n _
      have castIte (P : Prop) [Decidable P] :
          (((if P then (1 : ℝ) else 0) : ℝ) : ℂ) =
            (if P then (1 : ℂ) else 0) := by
        by_cases h : P
        · simp only [if_pos h, Complex.ofReal_one]
        · simp only [if_neg h, Complex.ofReal_zero]
      change (W.rho q : ℂ) *
          ((((if Nat.ModEq q n N then (1 : ℝ) else 0) -
            (if Nat.Coprime n q then (1 : ℝ) else 0) / (Nat.totient q : ℝ)) : ℝ) : ℂ) =
        (W.rho q : ℂ) * kernel N (n, q)
      simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
        castIte, kernel]
    _ = ∑ n ∈ chenPrimePrefix N, ∑ q ∈ W.active, (W.rho q : ℂ) * kernel N (n, q) :=
      Finset.sum_comm
    _ = ∑ n ∈ chenPrimePrefix N, ∑ q ∈ W.active,
          originalRowWeight W N (n, q) * kernel N (n, q) := by
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro q hq
      have hp : (n, q) ∈ (chenPrimePrefix N).product W.active := Finset.mk_mem_product hn hq
      rw [originalRowWeight, if_pos hp]
    _ = _ := (Finset.sum_product (chenPrimePrefix N) W.active
      (fun p => originalRowWeight W N p * kernel N p)).symm

/-- Oriented exact finite assembly. The hypothesis is an equality of
literal coefficients on each integer row, not of AP errors. Remainder
rows are visible, so a prime-power, exact-centre, strip or rough modulus
collision cannot disappear into an assumed bound. -/
theorem physicalPP_eq_modes_add_remainder {ι : Type*}
    (W : PhysicalWeight) (N : ℕ) (R : Finset PhysicalRow) (J : Finset ι)
    (mode : ι → PhysicalRow → ℂ) (rem : PhysicalRow → ℂ)
    (hR : (chenPrimePrefix N).product W.active ⊆ R)
    (hCoeff : ∀ p ∈ R, originalRowWeight W N p = (∑ j ∈ J, mode j p) + rem p) :
    (W.pp N : ℂ) =
      (∑ j ∈ J, ∑ p ∈ R, mode j p * kernel N p) +
        ∑ p ∈ R, rem p * kernel N p := by
  rw [physicalPP_eq_rows W N R hR]
  calc
    _ = ∑ p ∈ R, (((∑ j ∈ J, mode j p * kernel N p)) + rem p * kernel N p) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hCoeff p hp, add_mul, Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm

end

end ImbalancedChen.S1F043
