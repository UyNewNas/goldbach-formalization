import ImbalancedChen.Part3ActualHolomorphicOldspacePacket

/-! Actual positive holomorphic oldspace contribution to the original S03
quadratic form. The weight is 1/(2*pi), and the cutoff is the original k-1
height at k=2*j+2. This is one fixed actual oldspace, not a replacement for
the full M/H spectrum or an application asserting the complete F041 root. -/
namespace ImbalancedChen.Part3.ActualHolomorphicPacket20261209
noncomputable section
open Finset
open scoped BigOperators MatrixGroups
open OriginalHolomorphicPeterssonSpace20261112 (Forms)
open scoped OriginalHolomorphicPeterssonSpace20261112
open OriginalHolomorphicCuspFrames20261110 (sieveCoeff)
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)
local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

private theorem checked_original_holomorphic_oldspace_cut
    (N j : ℕ) [NeZero N]
    {ι τ : Type*} [Fintype ι] [Fintype τ]
    (S : Submodule ℂ (Forms N (j + 1)))
    (e : OrthonormalBasis ι ℂ S) (f : τ → S)
    (hf : ∀ d, ‖f d‖ = 1) (ξ : ι → τ → ℂ)
    (hExpand : ∀ i, e i = ∑ d, ξ i d • f d)
    (A : ℕ) (hA : 0 < A) (hAN : A.Coprime N)
    (lam : τ → ℂ) (Λ : ℝ) (hlam : ∀ d, ‖lam d‖ ≤ Λ)
    (hABL : ∀ d (n : ℕ), 0 < n → n.Coprime A →
      sieveCoeff N (NeZero.pos N) (j + 1) (f d : Forms N (j + 1))
          cuspOneMatrix (A * n) =
        lam d * phase (((A : ℝ) - 1) * n / N) *
          sieveCoeff N (NeZero.pos N) (j + 1) (f d : Forms N (j + 1))
            cuspOneMatrix n)
    (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A) (V : ℝ) :
    (if |(2 * (j : ℝ) + 2) - 1| ≤ V then
      (1 / (2 * Real.pi)) *
        (∑ i, ‖∑ n ∈ J,
          b n * phase (-((1 * (A : ℤ) * (n : ℤ) : ℤ) : ℝ) / N) *
            ((Real.sqrt (((2 * j + 1).factorial : ℝ) /
              (4 * Real.pi) ^ (2 * j + 1)) : ℂ) *
              sieveCoeff N (NeZero.pos N) (j + 1) (e i : Forms N (j + 1))
                cuspOneMatrix (A * n))‖ ^ 2)
      else 0) ≤
      ((Fintype.card τ : ℝ) * (∑ i, ∑ d, ‖ξ i d‖ ^ 2) * Λ ^ 2) *
        (if |(2 * (j : ℝ) + 2) - 1| ≤ V then
          (1 / (2 * Real.pi)) *
            (∑ i, ‖∑ n ∈ J,
              b n * phase (-((1 * (1 : ℤ) * (n : ℤ) : ℤ) : ℝ) / N) *
                ((Real.sqrt (((2 * j + 1).factorial : ℝ) /
                  (4 * Real.pi) ^ (2 * j + 1)) : ℂ) *
                  sieveCoeff N (NeZero.pos N) (j + 1) (e i : Forms N (j + 1))
                    cuspOneMatrix n)‖ ^ 2)
          else 0) := by
  have h := holomorphic_oldspace_packet_le N j S e f hf ξ hExpand
    A hA hAN lam Λ hlam hABL J b hJ
  have hw : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  by_cases hc : |(2 * (j : ℝ) + 2) - 1| ≤ V
  · simp only [hc, if_true]
    have H := mul_le_mul_of_nonneg_left h hw
    have H' := H.trans_eq (mul_left_comm (1 / (2 * Real.pi))
      ((Fintype.card τ : ℝ) * (∑ i, ∑ d, ‖ξ i d‖ ^ 2) * Λ ^ 2)
      (∑ i, ‖packetMap N j 1 J b (e i : Forms N (j + 1))‖ ^ 2))
    simpa only [packetMap_apply, Nat.cast_one, one_mul] using H'
  · simp only [hc, if_false, mul_zero, le_refl]

end
end ImbalancedChen.Part3.ActualHolomorphicPacket20261209
