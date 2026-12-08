import ImbalancedChen.Part3ActualHolomorphicPacketAssembly

/-! The original fixed-weight positive holomorphic contribution, on the full
existing Petersson basis. Geometric decomposition and raw ABL facts stay
explicit; this check does not assert the complete H measure or F041 root. -/
namespace ImbalancedChen.Part3.ActualHolomorphicPacket20261209
noncomputable section
open Finset
open scoped BigOperators
open OriginalHolomorphicPeterssonSpace20261112 (Forms formsBasis)
open scoped OriginalHolomorphicPeterssonSpace20261112
open OriginalHolomorphicCuspFrames20261110 (sieveCoeff)
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)
local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

private theorem checked_original_holomorphic_formsBasis_cut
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
    (hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A) (V : ℝ) :
    (if |(2 * (j : ℝ) + 2) - 1| ≤ V then
      (1 / (2 * Real.pi)) *
        (∑ i, ‖∑ n ∈ J,
          b n * phase (-((1 * (A : ℤ) * (n : ℤ) : ℤ) : ℝ) / N) *
            ((Real.sqrt (((2 * j + 1).factorial : ℝ) /
              (4 * Real.pi) ^ (2 * j + 1)) : ℂ) *
              sieveCoeff N (NeZero.pos N) (j + 1) (formsBasis N (j + 1) i)
                cuspOneMatrix (A * n))‖ ^ 2)
      else 0) ≤
      (Xi ^ 2 * (N.divisors.card : ℝ) ^ 3 * (A.divisors.card : ℝ) ^ 2) *
        (if |(2 * (j : ℝ) + 2) - 1| ≤ V then
          (1 / (2 * Real.pi)) *
            (∑ i, ‖∑ n ∈ J,
              b n * phase (-((1 * (1 : ℤ) * (n : ℤ) : ℤ) : ℝ) / N) *
                ((Real.sqrt (((2 * j + 1).factorial : ℝ) /
                  (4 * Real.pi) ^ (2 * j + 1)) : ℂ) *
                  sieveCoeff N (NeZero.pos N) (j + 1) (formsBasis N (j + 1) i)
                    cuspOneMatrix n)‖ ^ 2)
          else 0) := by
  have h := holomorphic_formsBasis_packet_le Xi hXi N j S e hOrth hSpan f hf ξ
    hExpand hCoeff hCardBasis hCardDilations A hA hAN lam hLam hABL J b hJ
  have hw : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  by_cases hc : |(2 * (j : ℝ) + 2) - 1| ≤ V
  · simp only [hc, if_true]
    have H := mul_le_mul_of_nonneg_left h hw
    have H' := H.trans_eq (mul_left_comm (1 / (2 * Real.pi))
      (Xi ^ 2 * (N.divisors.card : ℝ) ^ 3 * (A.divisors.card : ℝ) ^ 2)
      (∑ i, ‖packetMap N j 1 J b (formsBasis N (j + 1) i)‖ ^ 2))
    simpa only [packetMap_apply, Nat.cast_one, one_mul] using H'
  · simp only [hc, if_false, mul_zero, le_refl]

end
end ImbalancedChen.Part3.ActualHolomorphicPacket20261209
