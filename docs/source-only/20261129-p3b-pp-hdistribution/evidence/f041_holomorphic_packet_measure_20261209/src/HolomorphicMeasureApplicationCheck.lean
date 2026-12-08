import ImbalancedChen.Part3ActualHolomorphicPacketMeasure

/-! The original H summand, original signedRow, original height cutoff,
and the same finite packet on both sides. The same canonical family is
kept at the two cusps. This check does not assert M or the complete root. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Complex Set Finset MeasureTheory
open scoped BigOperators ENNReal NNReal MatrixGroups
open OriginalHolomorphicPeterssonSpace20261112 (Forms BasisIndex formsBasis)
open scoped OriginalHolomorphicPeterssonSpace20261112
open OriginalHolomorphicCuspFrames20261110 (sieveCoeff)
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)
open RegularPositiveMeasureExhaustion20261102
open private regularHeight signedRow dephase
  from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
attribute [local instance] cuspMeasurable cuspSingleton sumSingleton
  holomorphicMeasurable holomorphicSingleton

private theorem checked_original_holomorphic_measure_packet
    (Xi : ℝ) (hXi : 0 ≤ Xi) (N : ℕ) [NeZero N]
    {ν : ℕ → Type*} [∀ j, Fintype (ν j)]
    {ι τ : ∀ j, ν j → Type*}
    [∀ j a, Fintype (ι j a)] [∀ j a, Fintype (τ j a)]
    (S : ∀ j, ν j → Submodule ℂ (Forms N (j + 1)))
    (e : ∀ j a, OrthonormalBasis (ι j a) ℂ (S j a))
    (hOrth : ∀ j, Orthonormal ℂ
      (fun p : Σ a, ι j a => (e j p.1 p.2 : Forms N (j + 1))))
    (hSpan : ∀ j, Submodule.span ℂ
      (Set.range (fun p : Σ a, ι j a => (e j p.1 p.2 : Forms N (j + 1)))) = ⊤)
    (f : ∀ j a, τ j a → S j a) (hf : ∀ j a d, ‖f j a d‖ = 1)
    (ξ : ∀ j a, ι j a → τ j a → ℂ)
    (hExpand : ∀ j a i, e j a i = ∑ d, ξ j a i d • f j a d)
    (hCoeff : ∀ j a i d, ‖ξ j a i d‖ ≤ Xi)
    (hCardBasis : ∀ j a, Fintype.card (ι j a) ≤ N.divisors.card)
    (hCardDilations : ∀ j a, Fintype.card (τ j a) ≤ N.divisors.card)
    (A : ℕ) (hA : 0 < A) (hAN : A.Coprime N)
    (lam : ∀ j a, τ j a → ℂ)
    (hLam : ∀ j a d, ‖lam j a d‖ ≤ (A.divisors.card : ℝ))
    (hABL : ∀ j a d (n : ℕ), 0 < n → n.Coprime A →
      sieveCoeff N (NeZero.pos N) (j + 1) (f j a d : Forms N (j + 1))
          cuspOneMatrix (A * n) =
        lam j a d * P3Period64NativeReconstructionSourceOnly.e
          (((A : ℝ) - 1) * n / N) *
          sieveCoeff N (NeZero.pos N) (j + 1) (f j a d : Forms N (j + 1))
            cuspOneMatrix n)
    (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A)
    {M : Type} [Countable M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (t : M → ℝ) (RM : Bool → M → ℤ → ℂ)
    (V : ℝ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    :
    (∫ (v : Index N M (HolomorphicIndex N)) in spectralCut (regularHeight t (holomorphicWeight N)) V,
      ‖∑ n ∈ J, b n * dephase s A N n *
        signedRow ⟨N, NeZero.pos N⟩ RM (holomorphicRow N) true v (s * (A : ℤ) * (n : ℤ))‖ ^ 2
      ∂(Measure.sum fun h : HolomorphicIndex N =>
        ENNReal.ofReal (1 / (2 * Real.pi)) • Measure.dirac (.inr (.inl h)))) ≤
      (Xi ^ 2 * (N.divisors.card : ℝ) ^ 3 * (A.divisors.card : ℝ) ^ 2) *
        (∫ (v : Index N M (HolomorphicIndex N)) in spectralCut (regularHeight t (holomorphicWeight N)) V,
          ‖∑ n ∈ J, b n * dephase s 1 N n *
            signedRow ⟨N, NeZero.pos N⟩ RM (holomorphicRow N) true v (s * (n : ℤ))‖ ^ 2
          ∂(Measure.sum fun h : HolomorphicIndex N =>
        ENNReal.ofReal (1 / (2 * Real.pi)) • Measure.dirac (.inr (.inl h)))) := by
  have h := holomorphic_packet_integral_le Xi hXi N S e hOrth hSpan f hf ξ hExpand
    hCoeff hCardBasis hCardDilations A hA hAN lam hLam hABL J b hJ t RM V s hs
  simpa only [signedRow, PNat.val, holomorphicMeasure, Nat.cast_one, mul_one] using h

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
