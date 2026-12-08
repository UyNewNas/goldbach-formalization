import ImbalancedChen.Part3ActualHolomorphicOldspacePacket
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace ImbalancedChen.Part3.ActualHolomorphicPacket20261209

noncomputable section
open Finset
open scoped BigOperators
open OriginalHolomorphicPeterssonSpace20261112 (Forms formsBasis)
open scoped OriginalHolomorphicPeterssonSpace20261112

/-- The same finite linear functional has the same squared energy in any two
orthonormal bases of the actual, unscaled Petersson space. -/
private theorem forms_linearMap_basis_energy_eq
    (N r : ℕ) [NeZero N]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι ℂ (Forms N r))
    (e' : OrthonormalBasis κ ℂ (Forms N r))
    (L : Forms N r →ₗ[ℂ] ℂ) :
    (∑ i, ‖L (e i)‖ ^ 2) = ∑ k, ‖L (e' k)‖ ^ 2 := by
  let z : Forms N r :=
    (InnerProductSpace.toDual ℂ (Forms N r)).symm L.toContinuousLinearMap
  have heval (x : Forms N r) : inner ℂ z x = L x := by
    simp only [z, InnerProductSpace.toDual_symm_apply]
    rfl
  calc
    (∑ i, ‖L (e i)‖ ^ 2) = ‖z‖ ^ 2 := by
      simpa only [heval] using e.sum_sq_norm_inner_left z
    _ = ∑ k, ‖L (e' k)‖ ^ 2 := by
      symm
      simpa only [heval] using e'.sum_sq_norm_inner_left z

/-- Exact change of basis for the original printed packet. The supplied
concatenated oldspace vectors are orthonormal and span the same actual Forms
space. These are geometric decomposition inputs, not packet energy bounds. -/
theorem formsBasis_packet_eq_sum_oldspaces
    (N j : ℕ) [NeZero N]
    {ν : Type*} [Fintype ν] {ι : ν → Type*} [∀ a, Fintype (ι a)]
    (S : ν → Submodule ℂ (Forms N (j + 1)))
    (e : ∀ a, OrthonormalBasis (ι a) ℂ (S a))
    (hOrth : Orthonormal ℂ
      (fun p : Σ a, ι a => (e p.1 p.2 : Forms N (j + 1))))
    (hSpan : Submodule.span ℂ
      (Set.range (fun p : Σ a, ι a => (e p.1 p.2 : Forms N (j + 1)))) = ⊤)
    (A : ℕ) (J : Finset ℕ) (b : ℕ → ℂ) :
    (∑ k, ‖packetMap N j A J b (formsBasis N (j + 1) k)‖ ^ 2) =
      ∑ a, ∑ i, ‖packetMap N j A J b (e a i : Forms N (j + 1))‖ ^ 2 := by
  classical
  let B : OrthonormalBasis (Σ a, ι a) ℂ (Forms N (j + 1)) :=
    OrthonormalBasis.mk hOrth hSpan.ge
  have hB (p : Σ a, ι a) : B p = (e p.1 p.2 : Forms N (j + 1)) :=
    congrFun (OrthonormalBasis.coe_mk hOrth hSpan.ge) p
  calc
    (∑ k, ‖packetMap N j A J b (formsBasis N (j + 1) k)‖ ^ 2) =
        ∑ p : Σ a, ι a, ‖packetMap N j A J b (B p)‖ ^ 2 :=
      forms_linearMap_basis_energy_eq N (j + 1) (formsBasis N (j + 1)) B
        (packetMap N j A J b)
    _ = ∑ a, ∑ i, ‖packetMap N j A J b (e a i : Forms N (j + 1))‖ ^ 2 := by
      simp only [hB, Fintype.sum_sigma]

open OriginalHolomorphicCuspFrames20261110 (sieveCoeff)
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)

/-- The original finite coefficient and divisor counts give the same loss
on each oldspace. No count of oldspace blocks occurs in this bound. -/
private theorem oldspace_divisor_loss
    (Xi : ℝ) (hXi : 0 ≤ Xi) (N A : ℕ)
    {ι τ : Type*} [Fintype ι] [Fintype τ]
    (ξ : ι → τ → ℂ) (hCoeff : ∀ i d, ‖ξ i d‖ ≤ Xi)
    (hCardBasis : Fintype.card ι ≤ N.divisors.card)
    (hCardDilations : Fintype.card τ ≤ N.divisors.card) :
    (Fintype.card τ : ℝ) * (∑ i, ∑ d, ‖ξ i d‖ ^ 2) *
        (A.divisors.card : ℝ) ^ 2 ≤
      Xi ^ 2 * (N.divisors.card : ℝ) ^ 3 * (A.divisors.card : ℝ) ^ 2 := by
  have hSum : (∑ i, ∑ d, ‖ξ i d‖ ^ 2) ≤
      (Fintype.card ι : ℝ) * (Fintype.card τ : ℝ) * Xi ^ 2 := by
    calc
      (∑ i, ∑ d, ‖ξ i d‖ ^ 2) ≤ ∑ _i : ι, ∑ _d : τ, Xi ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum (fun d _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hCoeff i d) 2)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hi : (Fintype.card ι : ℝ) ≤ N.divisors.card := by exact_mod_cast hCardBasis
  have ht : (Fintype.card τ : ℝ) ≤ N.divisors.card := by exact_mod_cast hCardDilations
  have hCount : (Fintype.card τ : ℝ) * (Fintype.card ι : ℝ) *
      (Fintype.card τ : ℝ) ≤ (N.divisors.card : ℝ) ^ 3 := by
    calc
      _ ≤ (N.divisors.card : ℝ) * N.divisors.card * N.divisors.card :=
        mul_le_mul (mul_le_mul ht hi (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ht
          (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ (Fintype.card τ : ℝ) *
        ((Fintype.card ι : ℝ) * (Fintype.card τ : ℝ) * Xi ^ 2) *
        (A.divisors.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSum (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = ((Fintype.card τ : ℝ) * (Fintype.card ι : ℝ) *
        (Fintype.card τ : ℝ)) * Xi ^ 2 * (A.divisors.card : ℝ) ^ 2 := by ring
    _ ≤ (N.divisors.card : ℝ) ^ 3 * Xi ^ 2 * (A.divisors.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCount (pow_nonneg hXi 2)) (sq_nonneg _)
    _ = _ := by ring

/-- The original positive holomorphic packet comparison on the complete
existing Petersson basis at a fixed weight. The registered oldspace geometry,
expansion and raw ABL coefficient facts remain explicit. All Fourier energy
identities and the relative bound are deduced, with no block-count loss. -/
theorem holomorphic_formsBasis_packet_le
    (Xi : ℝ) (hXi : 0 ≤ Xi) (N j : ℕ) [NeZero N]
    {ν : Type*} [Fintype ν] {ι τ : ν → Type*}
    [∀ a, Fintype (ι a)] [∀ a, Fintype (τ a)]
    (S : ν → Submodule ℂ (Forms N (j + 1)))
    (e : ∀ a, OrthonormalBasis (ι a) ℂ (S a))
    (hOrth : Orthonormal ℂ
      (fun p : Σ a, ι a => (e p.1 p.2 : Forms N (j + 1))))
    (hSpan : Submodule.span ℂ
      (Set.range (fun p : Σ a, ι a => (e p.1 p.2 : Forms N (j + 1)))) = ⊤)
    (f : ∀ a, τ a → S a) (hf : ∀ a d, ‖f a d‖ = 1)
    (ξ : ∀ a, ι a → τ a → ℂ)
    (hExpand : ∀ a i, e a i = ∑ d, ξ a i d • f a d)
    (hCoeff : ∀ a i d, ‖ξ a i d‖ ≤ Xi)
    (hCardBasis : ∀ a, Fintype.card (ι a) ≤ N.divisors.card)
    (hCardDilations : ∀ a, Fintype.card (τ a) ≤ N.divisors.card)
    (A : ℕ) (hA : 0 < A) (hAN : A.Coprime N)
    (lam : ∀ a, τ a → ℂ)
    (hLam : ∀ a d, ‖lam a d‖ ≤ (A.divisors.card : ℝ))
    (hABL : ∀ a d (n : ℕ), 0 < n → n.Coprime A →
      sieveCoeff N (NeZero.pos N) (j + 1) (f a d : Forms N (j + 1))
          cuspOneMatrix (A * n) =
        lam a d * P3Period64NativeReconstructionSourceOnly.e
          (((A : ℝ) - 1) * n / N) *
          sieveCoeff N (NeZero.pos N) (j + 1) (f a d : Forms N (j + 1))
            cuspOneMatrix n)
    (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A) :
    (∑ i, ‖packetMap N j A J b (formsBasis N (j + 1) i)‖ ^ 2) ≤
      (Xi ^ 2 * (N.divisors.card : ℝ) ^ 3 * (A.divisors.card : ℝ) ^ 2) *
        ∑ i, ‖packetMap N j 1 J b (formsBasis N (j + 1) i)‖ ^ 2 := by
  rw [formsBasis_packet_eq_sum_oldspaces N j S e hOrth hSpan A J b,
    formsBasis_packet_eq_sum_oldspaces N j S e hOrth hSpan 1 J b, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have h := holomorphic_oldspace_packet_le N j (S a) (e a) (f a) (hf a)
    (ξ a) (hExpand a) A hA hAN (lam a) (A.divisors.card : ℝ) (hLam a)
    (hABL a) J b hJ
  exact h.trans (mul_le_mul_of_nonneg_right
    (oldspace_divisor_loss Xi hXi N A (ξ a) (hCoeff a) (hCardBasis a) (hCardDilations a))
    (Finset.sum_nonneg (fun i _ => sq_nonneg _)))


end
end ImbalancedChen.Part3.ActualHolomorphicPacket20261209
